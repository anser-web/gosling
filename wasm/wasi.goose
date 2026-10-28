// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WASI Preview 1 (wasi_snapshot_preview1) system call host implementation.
// Provides zero-allocation host bindings for I/O, sockets, poll, clocks, random seeds, and exit codes.
namespace gosling;

import std;
import core from "..";
import wasm.types;
import wasm.memory;

// WASI errno codes
const WASI_ERRNO_SUCCESS: i32 = 0;
const WASI_ERRNO_BADF: i32 = 8;
const WASI_ERRNO_FAULT: i32 = 21;
const WASI_ERRNO_INVAL: i32 = 28;
const WASI_ERRNO_NOSYS: i32 = 52;

struct WasiSocketSlot {
    active: bool = false,
    is_listener: bool = false,
    port: i32 = 0,
    peer_fd: i32 = -1,
    pending_fd: i32 = -1,
    rx_buf: u8[..4096] = [],
    rx_cursor: i64 = 0,
}

// WASI host context
struct WasiContext {
    exit_code: i32 = 0,
    has_exited: bool = false,
    captured_stdout: u8[..4096] = [],
    captured_stderr: u8[..1024] = [],
    capture_output: bool = false,
    stdin_buf: u8[..4096] = [],
    stdin_cursor: u32 = 0,
    sockets: WasiSocketSlot[8] = [WasiSocketSlot { .. }; 8],
}

fn new_wasi_context(capture_output: bool = false) -> WasiContext {
    return WasiContext {
        exit_code: 0,
        has_exited: false,
        captured_stdout: [],
        captured_stderr: [],
        capture_output: capture_output,
        stdin_buf: [],
        stdin_cursor: 0,
        sockets: [WasiSocketSlot { .. }; 8],
    };
}

fn wasi_set_stdin(ctx: WasiContext&, data: const u8[:]) {
    ctx.stdin_buf.clear();
    for b in data {
        if ctx.stdin_buf.len < ctx.stdin_buf.cap {
            ctx.stdin_buf.push(b);
        }
    }
    ctx.stdin_cursor = 0;
}

// fd_fdstat_get(fd: i32, stat_ptr: i32) -> i32
// Conforms to W3C WASI Preview 1 specification for __wasi_fdstat_t (24 bytes).
fn wasi_fd_fdstat_get(mem: Memory&, fd: i32, stat_ptr: i32) -> i32 {
    let p = stat_ptr as! u32;
    guard check_bounds(mem, p, 24) else { return WASI_ERRNO_FAULT; }

    var filetype: u8 = 2; // character_device
    var flags: u16 = 0;
    var rights_base: u64 = 0x1FFFFFFF; // general read/write rights
    var rights_inheriting: u64 = 0x1FFFFFFF;

    if fd == 0 {
        filetype = 2; // stdin
    } else if fd == 1 || fd == 2 {
        filetype = 2; // stdout, stderr
    } else if fd >= 3 {
        filetype = 6; // socket_stream
    }

    let b = p as! i64;
    for i in 24 { mem.bytes[b + i] = 0; }

    mem.bytes[b] = filetype;
    store_u16_le(mem, p + 1, flags);
    store_u64_le(mem, p + 8, rights_base);
    store_u64_le(mem, p + 16, rights_inheriting);

    return WASI_ERRNO_SUCCESS;
}

// fd_read(fd: i32, iovs_ptr: i32, iovs_len: i32, nread_ptr: i32) -> i32
fn wasi_fd_read(ctx: WasiContext&, mem: Memory&, fd: i32, iovs_ptr: i32, iovs_len: i32, nread_ptr: i32) -> i32 {
    guard iovs_len >= 0 else { return WASI_ERRNO_INVAL; }
    var total_read: u32 = 0;
    var cur_iov = iovs_ptr as! u32;

    for _ in iovs_len {
        let base_ptr, err_b = load_u32_le(mem, cur_iov);
        guard err_b == TrapCode.None else { return WASI_ERRNO_FAULT; }
        let len_bytes, err_l = load_u32_le(mem, cur_iov + 4);
        guard err_l == TrapCode.None else { return WASI_ERRNO_FAULT; }
        cur_iov += 8;

        guard check_bounds(mem, base_ptr, len_bytes) else { return WASI_ERRNO_FAULT; }

        let avail = if (ctx.stdin_buf.len as! u32) > ctx.stdin_cursor {
            (ctx.stdin_buf.len as! u32) - ctx.stdin_cursor
        } else {
            0
        };
        let to_read = if len_bytes < avail { len_bytes } else { avail };

        if to_read > 0 {
            let src_start = ctx.stdin_cursor as! i64;
            let dst_start = base_ptr as! i64;
            for i in to_read as! i64 {
                mem.bytes[dst_start + i] = ctx.stdin_buf[src_start + i];
            }
            ctx.stdin_cursor += to_read;
            total_read += to_read;
        }
    }

    let err_w = store_u32_le(mem, nread_ptr as! u32, total_read);
    guard err_w == TrapCode.None else { return WASI_ERRNO_FAULT; }
    return WASI_ERRNO_SUCCESS;
}

// fd_write(fd: i32, iovs_ptr: i32, iovs_len: i32, nwritten_ptr: i32) -> i32
fn wasi_fd_write(ctx: WasiContext&, mem: Memory&, fd: i32, iovs_ptr: i32, iovs_len: i32, nwritten_ptr: i32) -> i32 {
    guard fd == 1 || fd == 2 else { return WASI_ERRNO_BADF; }
    guard iovs_len >= 0 else { return WASI_ERRNO_INVAL; }

    let init_stdout_len = ctx.captured_stdout.len;
    let init_stderr_len = ctx.captured_stderr.len;
    var succeeded = false;

    defer if !succeeded {
        ctx.captured_stdout.resize(init_stdout_len);
        ctx.captured_stderr.resize(init_stderr_len);
    }

    var total_written: u32 = 0;
    var cur_iov = iovs_ptr as! u32;

    for _ in iovs_len {
        let base_ptr, err_b = load_u32_le(mem, cur_iov);
        guard err_b == TrapCode.None else { return WASI_ERRNO_FAULT; }
        let len_bytes, err_l = load_u32_le(mem, cur_iov + 4);
        guard err_l == TrapCode.None else { return WASI_ERRNO_FAULT; }
        cur_iov += 8;

        guard check_bounds(mem, base_ptr, len_bytes) else { return WASI_ERRNO_FAULT; }

        let slice = mem.bytes[(base_ptr as! i64)..((base_ptr + len_bytes) as! i64)];
        if ctx.capture_output {
            if fd == 1 || fd >= 3 {
                for b in slice {
                    if ctx.captured_stdout.len < ctx.captured_stdout.cap {
                        ctx.captured_stdout.push(b);
                    }
                }
            } else {
                for b in slice {
                    if ctx.captured_stderr.len < ctx.captured_stderr.cap {
                        ctx.captured_stderr.push(b);
                    }
                }
            }
        } else {
            print(slice);
        }

        total_written += len_bytes;
    }

    let err_w = store_u32_le(mem, nwritten_ptr as! u32, total_written);
    guard err_w == TrapCode.None else { return WASI_ERRNO_FAULT; }

    succeeded = true;
    return WASI_ERRNO_SUCCESS;
}

// fd_close(fd: i32) -> i32
fn wasi_fd_close(fd: i32) -> i32 {
    return WASI_ERRNO_SUCCESS;
}

// fd_seek(fd: i32, offset: i64, whence: i32, newoffset_ptr: i32) -> i32
fn wasi_fd_seek(mem: Memory&, fd: i32, offset: i64, whence: i32, newoffset_ptr: i32) -> i32 {
    let err_w = store_u64_le(mem, newoffset_ptr as! u32, (if offset < 0 { 0 } else { offset }) as! u64);
    guard err_w == TrapCode.None else { return WASI_ERRNO_FAULT; }
    return WASI_ERRNO_SUCCESS;
}

// poll_oneoff(in_ptr: i32, out_ptr: i32, nsubscriptions: i32, nevents_ptr: i32) -> i32
fn wasi_poll_oneoff(mem: Memory&, in_ptr: i32, out_ptr: i32, nsubscriptions: i32, nevents_ptr: i32) -> i32 {
    guard nsubscriptions >= 0 else { return WASI_ERRNO_INVAL; }
    var cur_in = in_ptr as! u32;
    var cur_out = out_ptr as! u32;

    for _ in nsubscriptions {
        guard check_bounds(mem, cur_in, 48) else { return WASI_ERRNO_FAULT; }
        guard check_bounds(mem, cur_out, 32) else { return WASI_ERRNO_FAULT; }

        let userdata, err_u = load_u64_le(mem, cur_in);
        guard err_u == TrapCode.None else { return WASI_ERRNO_FAULT; }
        let event_type = mem.bytes[(cur_in + 8) as! i64];

        let out_b = cur_out as! i64;
        for i in 32 { mem.bytes[out_b + i] = 0; }

        store_u64_le(mem, cur_out, userdata);
        store_u16_le(mem, cur_out + 8, 0); // errno 0
        mem.bytes[(cur_out + 10) as! i64] = event_type;
        store_u64_le(mem, cur_out + 16, 1024); // 1024 bytes ready

        cur_in += 48;
        cur_out += 32;
    }

    let err_n = store_u32_le(mem, nevents_ptr as! u32, nsubscriptions as! u32);
    guard err_n == TrapCode.None else { return WASI_ERRNO_FAULT; }
    return WASI_ERRNO_SUCCESS;
}

// proc_exit(exit_code: i32)
fn wasi_proc_exit(ctx: WasiContext&, code: i32) {
    ctx.exit_code = code;
    ctx.has_exited = true;
}

// clock_time_get(id: i32, precision: i64, time_ptr: i32) -> i32
fn wasi_clock_time_get(mem: Memory&, clock_id: i32, precision: i64, time_ptr: i32) -> i32 {
    let now_nanos = (core::now().unix_nano()) as! u64;
    let err_s = store_u64_le(mem, time_ptr as! u32, now_nanos);
    guard err_s == TrapCode.None else { return WASI_ERRNO_FAULT; }
    return WASI_ERRNO_SUCCESS;
}

// random_get(buf_ptr: i32, buf_len: i32) -> i32
fn wasi_random_get(mem: Memory&, buf_ptr: i32, buf_len: i32) -> i32 {
    guard buf_len >= 0 else { return WASI_ERRNO_INVAL; }
    guard check_bounds(mem, buf_ptr as! u32, buf_len as! u32) else { return WASI_ERRNO_FAULT; }

    var rng = core::new_wyrand(12345);
    let base = buf_ptr as! i64;
    for i in buf_len as! i64 {
        mem.bytes[base + i] = (core::next_u32(rng) & 0xFF) as u8;
    }
    return WASI_ERRNO_SUCCESS;
}

// environ_sizes_get(environ_count_ptr: i32, environ_buf_size_ptr: i32) -> i32
fn wasi_environ_sizes_get(mem: Memory&, environ_count_ptr: i32, environ_buf_size_ptr: i32) -> i32 {
    let err1 = store_u32_le(mem, environ_count_ptr as! u32, 0);
    guard err1 == TrapCode.None else { return WASI_ERRNO_FAULT; }
    let err2 = store_u32_le(mem, environ_buf_size_ptr as! u32, 0);
    guard err2 == TrapCode.None else { return WASI_ERRNO_FAULT; }
    return WASI_ERRNO_SUCCESS;
}

// environ_get(environ_ptrs: i32, environ_buf: i32) -> i32
fn wasi_environ_get(mem: Memory&, environ_ptrs: i32, environ_buf: i32) -> i32 {
    return WASI_ERRNO_SUCCESS;
}

// args_sizes_get(argc_ptr: i32, argv_buf_size_ptr: i32) -> i32
fn wasi_args_sizes_get(mem: Memory&, argc_ptr: i32, argv_buf_size_ptr: i32) -> i32 {
    let err1 = store_u32_le(mem, argc_ptr as! u32, 0);
    guard err1 == TrapCode.None else { return WASI_ERRNO_FAULT; }
    let err2 = store_u32_le(mem, argv_buf_size_ptr as! u32, 0);
    guard err2 == TrapCode.None else { return WASI_ERRNO_FAULT; }
    return WASI_ERRNO_SUCCESS;
}

// args_get(argv_ptrs: i32, argv_buf: i32) -> i32
fn wasi_args_get(mem: Memory&, argv_ptrs: i32, argv_buf: i32) -> i32 {
    return WASI_ERRNO_SUCCESS;
}

// Sockets
fn wasi_sock_recv(ctx: WasiContext&, mem: Memory&, fd: i32, ri_data_ptr: i32, ri_data_len: i32, ri_flags: i32, ro_datalen_ptr: i32, ro_flags_ptr: i32) -> i32 {
    let ret = wasi_fd_read(ctx, mem, fd, ri_data_ptr, ri_data_len, ro_datalen_ptr);
    if ret == WASI_ERRNO_SUCCESS {
        store_u16_le(mem, ro_flags_ptr as! u32, 0);
    }
    return ret;
}

fn wasi_sock_send(ctx: WasiContext&, mem: Memory&, fd: i32, si_data_ptr: i32, si_data_len: i32, si_flags: i32, so_datalen_ptr: i32) -> i32 {
    return wasi_fd_write(ctx, mem, 1, si_data_ptr, si_data_len, so_datalen_ptr);
}

fn wasi_sock_shutdown(fd: i32, how: i32) -> i32 {
    return WASI_ERRNO_SUCCESS;
}

// Host Socket Bridge for env.wing_tcp_* imports
fn host_tcp_listen(ctx: WasiContext&, port: i32) -> i64 {
    for i: i64 in 1..8 {
        if !ctx.sockets[i].active {
            ctx.sockets[i].active = true;
            ctx.sockets[i].is_listener = true;
            ctx.sockets[i].port = port;
            ctx.sockets[i].peer_fd = -1;
            ctx.sockets[i].pending_fd = -1;
            ctx.sockets[i].rx_buf.clear();
            ctx.sockets[i].rx_cursor = 0;
            return i;
        }
    }
    return -1;
}

fn host_tcp_connect(ctx: WasiContext&, port: i32) -> i64 {
    var lis_idx: i64 = -1;
    for i: i64 in 1..8 {
        if ctx.sockets[i].active && ctx.sockets[i].is_listener && ctx.sockets[i].port == port {
            lis_idx = i;
            break;
        }
    }
    guard lis_idx > 0 else { return -1; }

    var cli_idx: i64 = -1;
    var srv_idx: i64 = -1;
    for i: i64 in 1..8 {
        if !ctx.sockets[i].active {
            if cli_idx < 0 {
                cli_idx = i;
            } else if srv_idx < 0 {
                srv_idx = i;
                break;
            }
        }
    }
    guard cli_idx > 0 && srv_idx > 0 else { return -1; }

    ctx.sockets[cli_idx].active = true;
    ctx.sockets[cli_idx].is_listener = false;
    ctx.sockets[cli_idx].port = port;
    ctx.sockets[cli_idx].peer_fd = srv_idx as! i32;
    ctx.sockets[cli_idx].rx_buf.clear();
    ctx.sockets[cli_idx].rx_cursor = 0;

    ctx.sockets[srv_idx].active = true;
    ctx.sockets[srv_idx].is_listener = false;
    ctx.sockets[srv_idx].port = port;
    ctx.sockets[srv_idx].peer_fd = cli_idx as! i32;
    ctx.sockets[srv_idx].rx_buf.clear();
    ctx.sockets[srv_idx].rx_cursor = 0;

    ctx.sockets[lis_idx].pending_fd = srv_idx as! i32;
    return cli_idx;
}

fn host_tcp_accept(ctx: WasiContext&, listener_fd: i64) -> i64 {
    guard listener_fd > 0 && listener_fd < 8 && ctx.sockets[listener_fd].active && ctx.sockets[listener_fd].is_listener else {
        return -1;
    }
    let pend = ctx.sockets[listener_fd].pending_fd;
    if pend > 0 {
        ctx.sockets[listener_fd].pending_fd = -1;
        return pend;
    }
    return 0;
}

fn host_tcp_send(ctx: WasiContext&, mem: Memory&, sock_fd: i64, ptr: i32, len: i32) -> i32 {
    guard sock_fd > 0 && sock_fd < 8 && ctx.sockets[sock_fd].active && len >= 0 else { return -1; }
    guard check_bounds(mem, ptr as! u32, len as! u32) else { return -1; }
    let peer = ctx.sockets[sock_fd].peer_fd as i64;
    guard peer > 0 && peer < 8 && ctx.sockets[peer].active else { return -1; }

    var written: i32 = 0;
    let base = ptr as! i64;
    for i in len as! i64 {
        if ctx.sockets[peer].rx_buf.len < ctx.sockets[peer].rx_buf.cap {
            ctx.sockets[peer].rx_buf.push(mem.bytes[base + i]);
            written += 1;
        }
    }
    return written;
}

fn host_tcp_recv(ctx: WasiContext&, mem: Memory&, sock_fd: i64, ptr: i32, len: i32) -> i32 {
    guard sock_fd > 0 && sock_fd < 8 && ctx.sockets[sock_fd].active && len >= 0 else { return -1; }
    guard check_bounds(mem, ptr as! u32, len as! u32) else { return -1; }

    let avail = ctx.sockets[sock_fd].rx_buf.len - ctx.sockets[sock_fd].rx_cursor;
    guard avail > 0 else { return 0; }
    let to_read = if len < avail { len as i64 } else { avail };
    let base = ptr as! i64;
    let cur = ctx.sockets[sock_fd].rx_cursor;
    for i in to_read {
        mem.bytes[base + i] = ctx.sockets[sock_fd].rx_buf[cur + i];
    }
    ctx.sockets[sock_fd].rx_cursor += to_read;
    return to_read as! i32;
}

fn host_tcp_close(ctx: WasiContext&, sock_fd: i64) {
    if sock_fd > 0 && sock_fd < 8 && ctx.sockets[sock_fd].active {
        let peer = ctx.sockets[sock_fd].peer_fd as i64;
        if peer > 0 && peer < 8 {
            ctx.sockets[peer].peer_fd = -1;
        }
        ctx.sockets[sock_fd].active = false;
        ctx.sockets[sock_fd].rx_buf.clear();
        ctx.sockets[sock_fd].rx_cursor = 0;
    }
}
