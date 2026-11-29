// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WASI Preview 1 (wasi_snapshot_preview1) sandboxed host implementation.
// Enforces fail-closed fd validation, overflow-free u64 bounds, OS CSPRNG, and real args/env serialization.
namespace gosling;

import std;
import core;
import .types;
import .memory;

// WASI errno codes (WASI Preview 1 specification)
const WASI_ERRNO_SUCCESS:    i32 = 0;
const WASI_ERRNO_ACCES:      i32 = 2;
const WASI_ERRNO_BADF:       i32 = 8;
const WASI_ERRNO_EXIST:      i32 = 20;
const WASI_ERRNO_FAULT:      i32 = 21;
const WASI_ERRNO_FBIG:       i32 = 22;
const WASI_ERRNO_INVAL:      i32 = 28;
const WASI_ERRNO_IO:         i32 = 29;
const WASI_ERRNO_ISDIR:      i32 = 31;
const WASI_ERRNO_NOENT:      i32 = 44;
const WASI_ERRNO_NOSPC:      i32 = 51;
const WASI_ERRNO_NOSYS:      i32 = 52;
const WASI_ERRNO_NOTDIR:     i32 = 54;
const WASI_ERRNO_PERM:       i32 = 63;
const WASI_ERRNO_ROFS:       i32 = 69;
const WASI_ERRNO_SPIPE:      i32 = 70;
const WASI_ERRNO_NOTCAPABLE: i32 = 76;

const WASI_FILETYPE_UNKNOWN:          u8 = 0;
const WASI_FILETYPE_CHARACTER_DEVICE: u8 = 2;
const WASI_FILETYPE_DIRECTORY:        u8 = 3;
const WASI_FILETYPE_REGULAR_FILE:     u8 = 4;

const WASI_RIGHT_FD_READ:           u64 = 0x00000002;
const WASI_RIGHT_FD_SEEK:           u64 = 0x00000004;
const WASI_RIGHT_FD_TELL:           u64 = 0x00000020;
const WASI_RIGHT_FD_WRITE:          u64 = 0x00000040;
const WASI_RIGHT_PATH_CREATE_FILE:  u64 = 0x00000400;
const WASI_RIGHT_PATH_OPEN:         u64 = 0x00002000;
const WASI_RIGHT_FD_READDIR:        u64 = 0x00004000;
const WASI_RIGHT_PATH_FILESTAT_GET: u64 = 0x00040000;
const WASI_RIGHT_FD_FILESTAT_GET:   u64 = 0x00200000;

const WASI_OFLAG_CREAT:     u32 = 0x01;
const WASI_OFLAG_DIRECTORY: u32 = 0x02;
const WASI_OFLAG_EXCL:      u32 = 0x04;
const WASI_OFLAG_TRUNC:     u32 = 0x08;
const WASI_FDFLAG_APPEND:   u32 = 0x01;

const WASI_WHENCE_SET: i32 = 0;
const WASI_WHENCE_CUR: i32 = 1;
const WASI_WHENCE_END: i32 = 2;

const WASI_PREOPENTYPE_DIR: u8  = 0;
const WASI_VFS_FIRST_FD:    i32 = 3;
const WASI_VFS_MAX_BYTES:   i64 = 1048576;

struct VfsPreopen {
    guest_path: u8[..64] = [],
    fd:         i32      = 0,
    active:     bool     = false,
}

struct VfsFile {
    inode:     u64      = 0,
    rel_path:  u8[..96] = [],
    dir_fd:    i32      = 0,
    data_off:  u32      = 0,
    data_len:  u32      = 0,
    data_cap:  u32      = 0,
    read_only: bool     = true,
    active:    bool     = false,
}

struct VfsOpenFd {
    cursor:   u64  = 0,
    fd:       i32  = 0,
    file_idx: i32  = -1,
    dir_fd:   i32  = -1,
    is_dir:   bool = false,
    readable: bool = true,
    writable: bool = false,
    append:   bool = false,
    active:   bool = false,
}

// Sandboxed in-memory WASI virtual filesystem owned explicitly by `Instance`.
// Zero OS filesystem calls; bounded by `max_bytes` and fixed descriptor tables.
struct WasiVfs {
    max_bytes:  i64             = WASI_VFS_MAX_BYTES,
    next_inode: u64             = 1,
    preopens:   VfsPreopen[..8] = [],
    files:      VfsFile[..32]   = [],
    open_fds:   VfsOpenFd[..32] = [],
    next_fd:    i32             = WASI_VFS_FIRST_FD,
    data:       u8[>..]         = [],
}

struct WasiContext {
    exit_code:         i32          = 0,
    has_exited:        bool         = false,
    capture_output:    bool         = true,
    captured_stdout:   u8[..8192]   = [],
    captured_stderr:   u8[..4096]   = [],
    stdin_buf:         u8[..8192]   = [],
    stdin_cursor:      u32          = 0,
    args_buf:          u8[..4096]   = [],
    args_count:        u32          = 0,
    env_buf:           u8[..4096]   = [],
    env_count:         u32          = 0,
    deterministic_rng: bool         = false,
    rng:               core::WyRand = core::WyRand { .. },
}

fn new_wasi_context(capture_output: bool = true) -> WasiContext {
    return WasiContext { capture_output: capture_output, .. };
}

fn wasi_set_stdin(ctx: WasiContext&, data: const u8[:]) -> bool {
    guard data.len <= ctx.stdin_buf.cap else { return false; }
    ctx.stdin_buf.clear();
    ctx.stdin_buf.append(data);
    ctx.stdin_cursor = 0;
    return true;
}

fn wasi_add_arg(ctx: WasiContext&, arg: const u8[:]) -> bool {
    guard arg.len + 1 <= ctx.args_buf.cap - ctx.args_buf.len else { return false; }
    for b in arg {
        guard b != 0 else { return false; }
    }
    ctx.args_buf.append(arg);
    ctx.args_buf.push(0);
    ctx.args_count += 1;
    return true;
}

fn wasi_add_env(ctx: WasiContext&, entry: const u8[:]) -> bool {
    guard entry.len + 1 <= ctx.env_buf.cap - ctx.env_buf.len else { return false; }
    for b in entry {
        guard b != 0 else { return false; }
    }
    ctx.env_buf.append(entry);
    ctx.env_buf.push(0);
    ctx.env_count += 1;
    return true;
}

fn wasi_set_deterministic_rng(ctx: WasiContext&, seed: u64) {
    ctx.deterministic_rng = true;
    ctx.rng = core::new_wyrand(seed);
}

// fd_fdstat_get(fd: i32, stat_ptr: i32) -> i32
// Writes 24-byte __wasi_fdstat_t: filetype (+0), pad (+1), fs_flags (+2), rights_base (+8), rights_inh (+16).
fn wasi_fd_fdstat_get(mem: Memory&, fd: i32, stat_ptr: i32) -> i32 {
    guard fd >= 0 && fd <= 2 else { return WASI_ERRNO_BADF; }
    let p = (stat_ptr as! u32) as u64;
    guard check_bounds(mem, p, 24) else { return WASI_ERRNO_FAULT; }

    let base = p as i64;
    let end = base + 24;
    guard base >= 0 && base <= end && end <= mem.bytes.len else { return WASI_ERRNO_FAULT; }
    let dst = mem.bytes[base..end];
    guard dst.len == 24 else { return WASI_ERRNO_FAULT; }
    for &b in dst {
        b = 0;
    }

    let rights_base = if fd == 0 { WASI_RIGHT_FD_READ } else { WASI_RIGHT_FD_WRITE };
    dst[0] = WASI_FILETYPE_CHARACTER_DEVICE;
    let _ = store_u16_le(mem, p + 2, 0);
    let _ = store_u64_le(mem, p + 8, rights_base);
    let _ = store_u64_le(mem, p + 16, 0);
    return WASI_ERRNO_SUCCESS;
}

// fd_read(fd: i32, iovs_ptr: i32, iovs_len: i32, nread_ptr: i32) -> i32
fn wasi_fd_read(
    ctx:       WasiContext&,
    mem:       Memory&,
    fd:        i32,
    iovs_ptr:  i32,
    iovs_len:  i32,
    nread_ptr: i32,
) -> i32 {
    guard fd == 0 else { return WASI_ERRNO_BADF; }
    guard iovs_len >= 0 else { return WASI_ERRNO_INVAL; }
    let nread_addr = (nread_ptr as! u32) as u64;
    guard check_bounds(mem, nread_addr, 4) else { return WASI_ERRNO_FAULT; }

    let iov_base = (iovs_ptr as! u32) as u64;
    let iov_bytes = (iovs_len as u64) * 8;
    guard check_bounds(mem, iov_base, iov_bytes) else { return WASI_ERRNO_FAULT; }

    // Pre-validate every iovec destination buffer before mutating guest memory or stdin_cursor.
    var chk_iov: i64 = iov_base as i64;
    for _ in iovs_len as i64 {
        let base_ptr, err_b = load_u32_le(mem, chk_iov as u64);
        guard err_b == TrapCode.None else { return WASI_ERRNO_FAULT; }
        let len_bytes, err_l = load_u32_le(mem, (chk_iov + 4) as u64);
        guard err_l == TrapCode.None else { return WASI_ERRNO_FAULT; }
        guard check_bounds(mem, base_ptr, len_bytes) else { return WASI_ERRNO_FAULT; }
        chk_iov += 8;
    }

    let saved_cursor = ctx.stdin_cursor;
    var committed = false;
    defer if !committed { ctx.stdin_cursor = saved_cursor; };

    var total_read: u32 = 0;
    var cur_iov:    i64 = iov_base as i64;
    for _ in iovs_len as i64 {
        let base_ptr, err_b = load_u32_le(mem, cur_iov as u64);
        guard err_b == TrapCode.None else { return WASI_ERRNO_FAULT; }
        let len_bytes, err_l = load_u32_le(mem, (cur_iov + 4) as u64);
        guard err_l == TrapCode.None else { return WASI_ERRNO_FAULT; }
        cur_iov += 8;

        let dst_addr = base_ptr as u64;
        guard check_bounds(mem, dst_addr, len_bytes) else { return WASI_ERRNO_FAULT; }

        let buf_len = ctx.stdin_buf.len as! u32;
        let avail = if buf_len > ctx.stdin_cursor { buf_len - ctx.stdin_cursor } else { 0 };
        let to_read = min(len_bytes, avail);
        if to_read > 0 {
            let src_start = ctx.stdin_cursor as i64;
            let src_end = src_start + to_read;
            let dst_start = dst_addr as i64;
            let dst_end = dst_start + to_read;
            guard src_start >= 0 && src_start <= src_end && src_end <= ctx.stdin_buf.len
                && dst_start >= 0 && dst_start <= dst_end && dst_end <= mem.bytes.len else {
                return WASI_ERRNO_FAULT;
            }
            mem.bytes[dst_start..dst_end].move_from(ctx.stdin_buf[src_start..src_end]);
            ctx.stdin_cursor += to_read;
            total_read += to_read;
        }
    }

    let err_w = store_u32_le(mem, nread_addr, total_read);
    guard err_w == TrapCode.None else { return WASI_ERRNO_FAULT; }
    committed = true;
    return WASI_ERRNO_SUCCESS;
}

// fd_write(fd: i32, iovs_ptr: i32, iovs_len: i32, nwritten_ptr: i32) -> i32
fn wasi_fd_write(
    ctx:          WasiContext&,
    mem:          Memory&,
    fd:           i32,
    iovs_ptr:     i32,
    iovs_len:     i32,
    nwritten_ptr: i32,
) -> i32 {
    guard fd == 1 || fd == 2 else { return WASI_ERRNO_BADF; }
    guard iovs_len >= 0 else { return WASI_ERRNO_INVAL; }
    let nwritten_addr = (nwritten_ptr as! u32) as u64;
    guard check_bounds(mem, nwritten_addr, 4) else { return WASI_ERRNO_FAULT; }

    let iov_base = (iovs_ptr as! u32) as u64;
    let iov_bytes = (iovs_len as u64) * 8;
    guard check_bounds(mem, iov_base, iov_bytes) else { return WASI_ERRNO_FAULT; }

    let init_stdout_len = ctx.captured_stdout.len;
    let init_stderr_len = ctx.captured_stderr.len;
    var committed = false;
    defer if !committed {
        ctx.captured_stdout.resize(init_stdout_len);
        ctx.captured_stderr.resize(init_stderr_len);
    };

    var total_written: u64 = 0;
    var cur_iov:       i64 = iov_base as i64;
    for _ in iovs_len as i64 {
        let base_ptr, err_b = load_u32_le(mem, cur_iov as u64);
        guard err_b == TrapCode.None else { return WASI_ERRNO_FAULT; }
        let len_bytes, err_l = load_u32_le(mem, (cur_iov + 4) as u64);
        guard err_l == TrapCode.None else { return WASI_ERRNO_FAULT; }
        cur_iov += 8;

        let src_addr = base_ptr as u64;
        let cnt = len_bytes as u64;
        guard check_bounds(mem, src_addr, cnt) else { return WASI_ERRNO_FAULT; }
        guard cnt <= 0xFFFFFFFF - total_written else { return WASI_ERRNO_FBIG; }

        let src_i = src_addr as i64;
        let cnt_i = cnt as i64;
        let src_e = src_i + cnt_i;
        guard src_i >= 0 && cnt_i >= 0 && src_i <= src_e && src_e <= mem.bytes.len else { return WASI_ERRNO_FAULT; }
        let slice = mem.bytes[src_i..src_e];
        if ctx.capture_output {
            if fd == 1 {
                let space = ctx.captured_stdout.cap - ctx.captured_stdout.len;
                let n_copy = min(slice.len, space);
                if n_copy > 0 && n_copy <= slice.len { ctx.captured_stdout.append(slice[0..n_copy]); }
            } else {
                let space = ctx.captured_stderr.cap - ctx.captured_stderr.len;
                let n_copy = min(slice.len, space);
                if n_copy > 0 && n_copy <= slice.len { ctx.captured_stderr.append(slice[0..n_copy]); }
            }
        } else {
            print(slice);
        }
        total_written += cnt;
    }

    let err_w = store_u32_le(mem, nwritten_addr, total_written as! u32);
    guard err_w == TrapCode.None else { return WASI_ERRNO_FAULT; }
    committed = true;
    return WASI_ERRNO_SUCCESS;
}

// fd_close(fd: i32) -> i32
fn wasi_fd_close(fd: i32) -> i32 {
    guard fd >= 0 && fd <= 2 else { return WASI_ERRNO_BADF; }
    return WASI_ERRNO_SUCCESS;
}

// fd_seek(fd: i32, offset: i64, whence: i32, newoffset_ptr: i32) -> i32
// Stdio streams are non-seekable character devices (SPIPE); unknown fds fail with BADF.
fn wasi_fd_seek(fd: i32, offset: i64, whence: i32, newoffset_ptr: i32) -> i32 {
    let _ = offset;
    let _ = whence;
    let _ = newoffset_ptr;
    guard fd >= 0 && fd <= 2 else { return WASI_ERRNO_BADF; }
    return WASI_ERRNO_SPIPE;
}

// proc_exit(exit_code: i32)
fn wasi_proc_exit(ctx: WasiContext&, code: i32) {
    ctx.exit_code = code;
    ctx.has_exited = true;
}

// clock_time_get(id: i32, precision: i64, time_ptr: i32) -> i32
fn wasi_clock_time_get(mem: Memory&, clock_id: i32, precision: i64, time_ptr: i32) -> i32 {
    let _ = precision;
    var now_nanos: u64 = 0;
    if clock_id == 0 {
        now_nanos = core::wall_now_ns();
    } else if clock_id == 1 {
        now_nanos = core::monotonic_now().nanos;
    } else {
        return WASI_ERRNO_INVAL;
    }
    let err_s = store_u64_le(mem, time_ptr as! u32, now_nanos);
    guard err_s == TrapCode.None else { return WASI_ERRNO_FAULT; }
    return WASI_ERRNO_SUCCESS;
}

// random_get(buf_ptr: i32, buf_len: i32) -> i32
// Uses host OS CSPRNG by default; switches to stateful WyRand when `deterministic_rng` is enabled.
fn wasi_random_get(ctx: WasiContext&, mem: Memory&, buf_ptr: i32, buf_len: i32) -> i32 {
    guard buf_len >= 0 else { return WASI_ERRNO_INVAL; }
    let addr = (buf_ptr as! u32) as u64;
    let count = (buf_len as! u32) as u64;
    guard check_bounds(mem, addr, count) else { return WASI_ERRNO_FAULT; }
    guard count > 0 else { return WASI_ERRNO_SUCCESS; }

    let base = addr as i64;
    let n = count as i64;
    let end = base + n;
    guard base >= 0 && base <= end && end <= mem.bytes.len else { return WASI_ERRNO_FAULT; }
    if ctx.deterministic_rng {
        for &b in mem.bytes[base..end] {
            b = (core::next_u32(ctx.rng) & 0xFF) as! u8;
        }
        return WASI_ERRNO_SUCCESS;
    }

    let rc = native_os_random(mem.bytes[base..end]);
    guard rc == 0 else { return WASI_ERRNO_IO; }
    return WASI_ERRNO_SUCCESS;
}

fn wasi_write_str_table(
    buf:       const u8[:],
    count:     u32,
    mem:       Memory&,
    ptrs_addr: u64,
    data_addr: u64,
) -> i32 {
    let ptrs_bytes = (count as u64) * 4;
    guard check_bounds(mem, ptrs_addr, ptrs_bytes) else { return WASI_ERRNO_FAULT; }
    guard check_bounds(mem, data_addr, buf.len as u64) else { return WASI_ERRNO_FAULT; }

    let dst_base = data_addr as i64;
    let dst_end = dst_base + buf.len;
    guard dst_base >= 0 && dst_base <= dst_end && dst_end <= mem.bytes.len else { return WASI_ERRNO_FAULT; }
    if buf.len > 0 {
        mem.bytes[dst_base..dst_end].move_from(buf);
    }

    var written: u32 = 0;
    var start:   i64 = 0;
    for i in buf.len {
        if buf[i] == 0 {
            if written < count {
                let ptr_val = (data_addr + (start as u64)) as! u32;
                let err = store_u32_le(mem, ptrs_addr + ((written as u64) * 4), ptr_val);
                guard err == TrapCode.None else { return WASI_ERRNO_FAULT; }
                written += 1;
            }
            start = i + 1;
        }
    }
    return WASI_ERRNO_SUCCESS;
}

// environ_sizes_get(environ_count_ptr: i32, environ_buf_size_ptr: i32) -> i32
fn wasi_environ_sizes_get(
    ctx:                  const WasiContext&,
    mem:                  Memory&,
    environ_count_ptr:    i32,
    environ_buf_size_ptr: i32,
) -> i32 {
    let p_cnt = (environ_count_ptr as! u32) as u64;
    let p_sz = (environ_buf_size_ptr as! u32) as u64;
    guard check_bounds(mem, p_cnt, 4) && check_bounds(mem, p_sz, 4) else { return WASI_ERRNO_FAULT; }
    let _ = store_u32_le(mem, p_cnt, ctx.env_count);
    let _ = store_u32_le(mem, p_sz, ctx.env_buf.len as! u32);
    return WASI_ERRNO_SUCCESS;
}

// environ_get(environ_ptrs: i32, environ_buf: i32) -> i32
fn wasi_environ_get(ctx: const WasiContext&, mem: Memory&, environ_ptrs: i32, environ_buf: i32) -> i32 {
    return wasi_write_str_table(
        ctx.env_buf[..],
        ctx.env_count,
        mem,
        environ_ptrs as! u32,
        environ_buf as! u32,
    );
}

// args_sizes_get(argc_ptr: i32, argv_buf_size_ptr: i32) -> i32
fn wasi_args_sizes_get(
    ctx:               const WasiContext&,
    mem:               Memory&,
    argc_ptr:          i32,
    argv_buf_size_ptr: i32,
) -> i32 {
    let p_cnt = (argc_ptr as! u32) as u64;
    let p_sz = (argv_buf_size_ptr as! u32) as u64;
    guard check_bounds(mem, p_cnt, 4) && check_bounds(mem, p_sz, 4) else { return WASI_ERRNO_FAULT; }
    let _ = store_u32_le(mem, p_cnt, ctx.args_count);
    let _ = store_u32_le(mem, p_sz, ctx.args_buf.len as! u32);
    return WASI_ERRNO_SUCCESS;
}

// args_get(argv_ptrs: i32, argv_buf: i32) -> i32
fn wasi_args_get(ctx: const WasiContext&, mem: Memory&, argv_ptrs: i32, argv_buf: i32) -> i32 {
    return wasi_write_str_table(
        ctx.args_buf[..],
        ctx.args_count,
        mem,
        argv_ptrs as! u32,
        argv_buf as! u32,
    );
}

// Unimplemented network/event WASI syscalls fail closed with NOSYS (sandbox has no ambient socket access).
fn wasi_poll_oneoff(in_ptr: i32, out_ptr: i32, nsubscriptions: i32, nevents_ptr: i32) -> i32 {
    let _ = in_ptr;
    let _ = out_ptr;
    let _ = nsubscriptions;
    let _ = nevents_ptr;
    return WASI_ERRNO_NOSYS;
}

fn wasi_sock_recv(
    fd:             i32,
    ri_data_ptr:    i32,
    ri_data_len:    i32,
    ri_flags:       i32,
    ro_datalen_ptr: i32,
    ro_flags_ptr:   i32,
) -> i32 {
    let _ = fd;
    let _ = ri_data_ptr;
    let _ = ri_data_len;
    let _ = ri_flags;
    let _ = ro_datalen_ptr;
    let _ = ro_flags_ptr;
    return WASI_ERRNO_NOSYS;
}

fn wasi_sock_send(
    fd:             i32,
    si_data_ptr:    i32,
    si_data_len:    i32,
    si_flags:       i32,
    so_datalen_ptr: i32,
) -> i32 {
    let _ = fd;
    let _ = si_data_ptr;
    let _ = si_data_len;
    let _ = si_flags;
    let _ = so_datalen_ptr;
    return WASI_ERRNO_NOSYS;
}

fn wasi_sock_shutdown(fd: i32, how: i32) -> i32 {
    let _ = fd;
    let _ = how;
    return WASI_ERRNO_NOSYS;
}
