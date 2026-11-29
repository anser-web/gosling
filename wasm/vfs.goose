// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// In-memory Sans-IO WASI Preview 1 Virtual Filesystem (VFS).
// Zero host-disk access, strict path-traversal rejection, bounded guest byte cap,
// and fail-closed errno semantics for preopens, open descriptors, and directory iteration.
namespace gosling;

import std;
import core;
import .types;
import .memory;
import .wasi;
import .state;

const WASI_VFS_DIR_RIGHTS: u64 = WASI_RIGHT_PATH_OPEN | WASI_RIGHT_PATH_CREATE_FILE
    | WASI_RIGHT_FD_READDIR | WASI_RIGHT_PATH_FILESTAT_GET | WASI_RIGHT_FD_FILESTAT_GET;

const WASI_VFS_FILE_RO_RIGHTS: u64 =
    WASI_RIGHT_FD_READ | WASI_RIGHT_FD_SEEK | WASI_RIGHT_FD_TELL | WASI_RIGHT_FD_FILESTAT_GET;

const WASI_VFS_FILE_RW_RIGHTS: u64 = WASI_VFS_FILE_RO_RIGHTS | WASI_RIGHT_FD_WRITE;

// Resets all VFS preopens, files, open descriptors, and reuses the backing byte arena.
fn vfs_reset(vfs: WasiVfs&) {
    vfs.next_inode = 1;
    vfs.next_fd = WASI_VFS_FIRST_FD;
    vfs.preopens.clear();
    vfs.files.clear();
    vfs.open_fds.clear();
    if vfs.data.len > 0 { vfs.data.clear(); }
}

// Validates a guest relative path against traversal (`..`), absolute prefixes, backslashes, and NUL.
//
// Example:
//   "dir/file.txt" -> true
//   "../secret"    -> false
//   "/etc/passwd"  -> false
fn vfs_validate_rel_path(path: const u8[:]) -> bool {
    guard path.len > 0 && path.len <= 96 else { return false; }
    guard path[0] != '/' && path[0] != '\\' else { return false; }
    guard core::validate_utf8(path) else { return false; }

    var seg_start: i64 = 0;
    for i in path.len {
        let b = path[i];
        guard b != 0 && b != '\\' else { return false; }
        if b == '/' {
            guard seg_start >= 0 && seg_start <= i else { return false; }
            let seg = path[seg_start..i];
            guard seg.len > 0 && seg != "." && seg != ".." else { return false; }
            seg_start = i + 1;
        }
    }
    guard seg_start >= 0 && seg_start <= path.len else { return false; }
    let tail = path[seg_start..];
    return tail.len > 0 && tail != "." && tail != "..";
}

fn vfs_find_preopen(vfs: const WasiVfs&, fd: i32) -> i64 {
    for &p, i in vfs.preopens {
        if p.active && p.fd == fd { return i; }
    }
    return -1;
}

fn vfs_find_file(vfs: const WasiVfs&, dir_fd: i32, rel_path: const u8[:]) -> i64 {
    for &f, i in vfs.files {
        if f.active && f.dir_fd == dir_fd && f.rel_path[..] == rel_path { return i; }
    }
    return -1;
}

fn vfs_find_open_fd(vfs: const WasiVfs&, fd: i32) -> i64 {
    for &of, i in vfs.open_fds {
        if of.active && of.fd == fd { return i; }
    }
    return -1;
}

fn vfs_alloc_region(vfs: WasiVfs&, need_cap: i64) -> u32, bool {
    guard need_cap >= 0 else { return 0, false; }
    let cur = vfs.data.len;
    guard need_cap <= vfs.max_bytes - cur else { return 0, false; }
    let off = cur as! u32;
    if need_cap > 0 { vfs.data.resize(cur + need_cap, 0); }
    return off, true;
}

// Registers a preopened virtual directory on `inst.vfs` and returns its assigned fd (>= 3).
fn vfs_add_preopen_dir(inst: Instance&, guest_path: const u8[:]) -> i32, bool {
    guard guest_path.len > 0 && guest_path.len <= 64 else { return -1, false; }
    guard core::validate_utf8(guest_path) else { return -1, false; }
    for b in guest_path {
        guard b != 0 else { return -1, false; }
    }
    guard inst.vfs.preopens.len < inst.vfs.preopens.cap && inst.vfs.next_fd < 0x7FFFFFFF else { return -1, false; }

    var entry = VfsPreopen { fd: inst.vfs.next_fd, active: true, .. };
    entry.guest_path.append(guest_path);
    inst.vfs.preopens.push(entry);
    inst.vfs.next_fd += 1;
    return entry.fd, true;
}

// Adds or replaces an in-memory file under preopen `dir_fd`. Rejects traversal paths and cap overflow.
fn vfs_add_file(inst: Instance&, dir_fd: i32, rel_path: const u8[:], content: const u8[:], read_only: bool = true) -> bool {
    guard vfs_find_preopen(inst.vfs, dir_fd) >= 0 && vfs_validate_rel_path(rel_path) else { return false; }
    guard content.len >= 0 && content.len <= inst.vfs.max_bytes else { return false; }

    let existing = vfs_find_file(inst.vfs, dir_fd, rel_path);
    guard existing >= 0 || inst.vfs.files.len < inst.vfs.files.cap else { return false; }
    let init_cap = if read_only { content.len } else { max(content.len, 64) };
    let off, ok_alloc = vfs_alloc_region(inst.vfs, init_cap);
    guard ok_alloc else { return false; }
    if content.len > 0 {
        let start: i64 = off;
        let end = start + content.len;
        guard start >= 0 && start <= end && end <= inst.vfs.data.len else { return false; }
        inst.vfs.data[start..end].move_from(content);
    }

    if existing >= 0 && existing < inst.vfs.files.len {
        let f .= inst.vfs.files[existing];
        f.data_off = off;
        f.data_len = content.len as! u32;
        f.data_cap = init_cap as! u32;
        f.read_only = read_only;
        return true;
    }

    guard inst.vfs.files.len < inst.vfs.files.cap else { return false; }
    var file = VfsFile {
        inode:    inst.vfs.next_inode, dir_fd: dir_fd, data_off: off,
        data_len: content.len as! u32, data_cap: init_cap as! u32, read_only: read_only, active: true, ..
    };
    file.rel_path.append(rel_path);
    inst.vfs.next_inode += 1;
    inst.vfs.files.push(file);
    return true;
}

// Returns a read-only view of an in-memory VFS file's current bytes.
fn vfs_read_file(inst: const Instance&, dir_fd: i32, rel_path: const u8[:]) -> const u8[:], bool {
    let fidx = vfs_find_file(inst.vfs, dir_fd, rel_path);
    guard fidx >= 0 && fidx < inst.vfs.files.len else { return "", false; }
    let f .= inst.vfs.files[fidx];
    let start: i64 = f.data_off;
    let end = start + f.data_len;
    guard start >= 0 && start <= end && end <= inst.vfs.data.len else { return "", false; }
    return inst.vfs.data[start..end], true;
}

fn vfs_resolve_open_file(vfs: const WasiVfs&, fd: i32) -> i64, i64, i32 {
    if vfs_find_preopen(vfs, fd) >= 0 { return -1, -1, WASI_ERRNO_ISDIR; }
    let oidx = vfs_find_open_fd(vfs, fd);
    guard oidx >= 0 && oidx < vfs.open_fds.len else { return -1, -1, WASI_ERRNO_BADF; }
    guard !vfs.open_fds[oidx].is_dir else { return -1, -1, WASI_ERRNO_ISDIR; }
    let fidx = vfs.open_fds[oidx].file_idx as i64;
    guard fidx >= 0 && fidx < vfs.files.len && vfs.files[fidx].active else { return -1, -1, WASI_ERRNO_BADF; }
    return oidx, fidx, WASI_ERRNO_SUCCESS;
}

fn vfs_check_iovs(mem: const Memory&, iovs_ptr: i32, iovs_len: i32, out_ptr: i32) -> i64, i64, u64, i32 {
    guard iovs_len >= 0 else { return 0, 0, 0, WASI_ERRNO_INVAL; }
    let out_addr = (out_ptr as! u32) as u64;
    guard check_bounds(mem, out_addr, 4) else { return 0, 0, 0, WASI_ERRNO_FAULT; }
    let iov_base = (iovs_ptr as! u32) as u64;
    guard check_bounds(mem, iov_base, (iovs_len as u64) * 8) else { return 0, 0, 0, WASI_ERRNO_FAULT; }
    let iov_start = iov_base as i64;
    let iov_cnt = iovs_len as i64;
    let iov_end = iov_start + iov_cnt * 8;
    guard iov_start >= 0 && iov_start <= iov_end && iov_end <= mem.bytes.len else {
        return 0, 0, 0, WASI_ERRNO_FAULT;
    }
    return iov_start, iov_cnt, out_addr, WASI_ERRNO_SUCCESS;
}

fn vfs_read_guest_path(mem: const Memory&, path_ptr: i32, path_len: i32) -> const u8[:], i32 {
    guard path_len >= 0 else { return "", WASI_ERRNO_INVAL; }
    let p_addr = (path_ptr as! u32) as u64;
    let p_len = path_len as u64;
    guard check_bounds(mem, p_addr, p_len) else { return "", WASI_ERRNO_FAULT; }
    let p_start = p_addr as i64;
    let p_end = p_start + (p_len as i64);
    guard p_start >= 0 && p_start <= p_end && p_end <= mem.bytes.len else { return "", WASI_ERRNO_FAULT; }
    let raw = mem.bytes[p_start..p_end];
    guard vfs_validate_rel_path(raw) else { return "", WASI_ERRNO_PERM; }
    return raw, WASI_ERRNO_SUCCESS;
}

// Writes 64-byte WASI Preview 1 `__wasi_filestat_t` at `buf_addr`.
fn vfs_write_filestat(mem: Memory&, buf_addr: u64, ino: u64, ftype: u8, size: u64) -> i32 {
    guard check_bounds(mem, buf_addr, 64) else { return WASI_ERRNO_FAULT; }
    let base = buf_addr as i64;
    let ftype_off = base + 16;
    guard base >= 0 && ftype_off >= 0 && ftype_off < mem.bytes.len && base <= mem.bytes.len - 64 else {
        return WASI_ERRNO_FAULT;
    }
    gosling_mem_fill(mem.bytes[..], base, 0, 64);
    let _ = store_u64_le(mem, buf_addr + 8, ino);
    if ftype_off < mem.bytes.len { mem.bytes[ftype_off] = ftype; }
    let _ = store_u64_le(mem, buf_addr + 24, 1);
    let _ = store_u64_le(mem, buf_addr + 32, size);
    return WASI_ERRNO_SUCCESS;
}

fn vfs_format_dirent(next_idx: i64, ino: u64, name_len: i64) -> u8[24] {
    var hdr = default<u8[24]>();
    core::write_le_u64_at(hdr[..], 0, (next_idx + 1) as u64);
    core::write_le_u64_at(hdr[..], 8, ino);
    core::write_le_u32_at(hdr[..], 16, name_len as! u32);
    hdr[20] = WASI_FILETYPE_REGULAR_FILE;
    return hdr;
}

// fd_prestat_get(fd: i32, buf_ptr: i32) -> i32
fn wasi_fd_prestat_get(vfs: const WasiVfs&, mem: Memory&, fd: i32, buf_ptr: i32) -> i32 {
    let pidx = vfs_find_preopen(vfs, fd);
    guard pidx >= 0 && pidx < vfs.preopens.len else { return WASI_ERRNO_BADF; }
    let p = (buf_ptr as! u32) as u64;
    guard check_bounds(mem, p, 8) else { return WASI_ERRNO_FAULT; }
    let base = p as i64;
    guard base >= 0 && base <= mem.bytes.len - 8 else { return WASI_ERRNO_FAULT; }
    gosling_mem_fill(mem.bytes[..], base, 0, 8);
    if base < mem.bytes.len { mem.bytes[base] = WASI_PREOPENTYPE_DIR; }
    let _ = store_u32_le(mem, p + 4, vfs.preopens[pidx].guest_path.len as! u32);
    return WASI_ERRNO_SUCCESS;
}

// fd_prestat_dir_name(fd: i32, path_ptr: i32, path_len: i32) -> i32
fn wasi_fd_prestat_dir_name(vfs: const WasiVfs&, mem: Memory&, fd: i32, path_ptr: i32, path_len: i32) -> i32 {
    let pidx = vfs_find_preopen(vfs, fd);
    guard pidx >= 0 && pidx < vfs.preopens.len else { return WASI_ERRNO_BADF; }
    guard path_len >= 0 else { return WASI_ERRNO_INVAL; }
    let dst = (path_ptr as! u32) as u64;
    let req_len = path_len as u64;
    guard check_bounds(mem, dst, req_len) else { return WASI_ERRNO_FAULT; }
    let pre .= vfs.preopens[pidx];
    let glen = pre.guest_path.len;
    guard glen >= 0 && glen <= pre.guest_path.len else { return WASI_ERRNO_INVAL; }
    let gpath = pre.guest_path[0..glen];
    guard (req_len as i64) >= gpath.len else { return WASI_ERRNO_INVAL; }
    let start = dst as i64;
    let end = start + gpath.len;
    guard start >= 0 && start <= end && end <= mem.bytes.len else { return WASI_ERRNO_FAULT; }
    if gpath.len > 0 { mem.bytes[start..end].move_from(gpath); }
    return WASI_ERRNO_SUCCESS;
}

fn vfs_has_free_open_slot(vfs: const WasiVfs&) -> bool {
    for &of in vfs.open_fds {
        if !of.active { return true; }
    }
    return vfs.open_fds.len < vfs.open_fds.cap;
}

fn vfs_alloc_open_slot(vfs: WasiVfs&, entry: VfsOpenFd) -> i32, bool {
    for &of in vfs.open_fds {
        if !of.active {
            of = entry;
            return of.fd, true;
        }
    }
    guard vfs.open_fds.len < vfs.open_fds.cap else { return -1, false; }
    vfs.open_fds.push(entry);
    return entry.fd, true;
}

// path_open(dirfd, dirflags, path_ptr, path_len, oflags, rights_base, rights_inh, fdflags, opened_fd_ptr) -> i32
fn wasi_path_open(
    vfs:            WasiVfs&,
    mem:            Memory&,
    dirfd:          i32,
    dirflags:       i32,
    path_ptr:       i32,
    path_len:       i32,
    oflags:         i32,
    fs_rights_base: u64,
    fs_rights_inh:  u64,
    fdflags:        i32,
    opened_fd_ptr:  i32,
) -> i32 {
    let _ = dirflags;
    let _ = fs_rights_inh;
    guard vfs_find_preopen(vfs, dirfd) >= 0 else { return WASI_ERRNO_BADF; }
    let out_addr = (opened_fd_ptr as! u32) as u64;
    guard check_bounds(mem, out_addr, 4) else { return WASI_ERRNO_FAULT; }

    let raw_path, err_p = vfs_read_guest_path(mem, path_ptr, path_len);
    guard err_p == WASI_ERRNO_SUCCESS else { return err_p; }

    let of_u = oflags as! u32;
    guard (of_u & WASI_OFLAG_DIRECTORY) == 0 else { return WASI_ERRNO_NOTDIR; }
    let wants_write = (fs_rights_base & WASI_RIGHT_FD_WRITE) != 0 || (of_u & WASI_OFLAG_TRUNC) != 0;

    var fidx = vfs_find_file(vfs, dirfd, raw_path);
    if fidx >= 0 {
        guard fidx < vfs.files.len else { return WASI_ERRNO_BADF; }
        guard (of_u & WASI_OFLAG_CREAT) == 0 || (of_u & WASI_OFLAG_EXCL) == 0 else { return WASI_ERRNO_EXIST; }
        if wants_write && vfs.files[fidx].read_only { return WASI_ERRNO_ROFS; }
        guard vfs.next_fd < 0x7FFFFFFF && vfs_has_free_open_slot(vfs) else { return WASI_ERRNO_NOSPC; }
        if (of_u & WASI_OFLAG_TRUNC) != 0 { vfs.files[fidx].data_len = 0; }
    } else {
        guard (of_u & WASI_OFLAG_CREAT) != 0 else { return WASI_ERRNO_NOENT; }
        guard vfs.next_fd < 0x7FFFFFFF && vfs_has_free_open_slot(vfs) else { return WASI_ERRNO_NOSPC; }
        guard vfs.files.len < vfs.files.cap else { return WASI_ERRNO_NOSPC; }
        let off, ok_a = vfs_alloc_region(vfs, 64);
        guard ok_a else { return WASI_ERRNO_NOSPC; }
        var nf = VfsFile {
            inode: vfs.next_inode, dir_fd: dirfd, data_off: off, data_cap: 64, read_only: false, active: true, ..
        };
        nf.rel_path.append(raw_path);
        vfs.next_inode += 1;
        fidx = vfs.files.len;
        vfs.files.push(nf);
    }

    guard fidx >= 0 && fidx < vfs.files.len else { return WASI_ERRNO_BADF; }
    let new_fd = vfs.next_fd;
    let readable = (fs_rights_base & WASI_RIGHT_FD_READ) != 0;
    let writable = !vfs.files[fidx].read_only && (fs_rights_base & WASI_RIGHT_FD_WRITE) != 0;
    let append = ((fdflags as! u32) & WASI_FDFLAG_APPEND) != 0;
    let assigned, ok_s = vfs_alloc_open_slot(vfs, VfsOpenFd {
        cursor:   0, fd: new_fd, file_idx: fidx as! i32, dir_fd: dirfd, is_dir: false,
        readable: readable, writable: writable, append: append, active: true,
    });
    guard ok_s else { return WASI_ERRNO_NOSPC; }
    vfs.next_fd += 1;
    let _ = store_u32_le(mem, out_addr, assigned as! u32);
    return WASI_ERRNO_SUCCESS;
}

// fd_fdstat_get for VFS descriptors (fd >= 3).
fn wasi_vfs_fd_fdstat_get(vfs: const WasiVfs&, mem: Memory&, fd: i32, stat_ptr: i32) -> i32 {
    let p = (stat_ptr as! u32) as u64;
    guard check_bounds(mem, p, 24) else { return WASI_ERRNO_FAULT; }

    var ftype:    u8  = WASI_FILETYPE_UNKNOWN;
    var fs_flags: u16 = 0;
    var rights:   u64 = 0;
    if vfs_find_preopen(vfs, fd) >= 0 {
        ftype = WASI_FILETYPE_DIRECTORY;
        rights = WASI_VFS_DIR_RIGHTS;
    } else {
        let oidx = vfs_find_open_fd(vfs, fd);
        guard oidx >= 0 && oidx < vfs.open_fds.len else { return WASI_ERRNO_BADF; }
        let of = vfs.open_fds[oidx];
        ftype = if of.is_dir { WASI_FILETYPE_DIRECTORY } else { WASI_FILETYPE_REGULAR_FILE };
        if of.append { fs_flags = WASI_FDFLAG_APPEND as! u16; }
        if of.is_dir {
            rights = WASI_VFS_DIR_RIGHTS;
        } else {
            rights = WASI_RIGHT_FD_SEEK | WASI_RIGHT_FD_TELL | WASI_RIGHT_FD_FILESTAT_GET;
            if of.readable { rights |= WASI_RIGHT_FD_READ; }
            if of.writable { rights |= WASI_RIGHT_FD_WRITE; }
        }
    }

    let base = p as i64;
    guard base >= 0 && base <= mem.bytes.len - 24 else { return WASI_ERRNO_FAULT; }
    gosling_mem_fill(mem.bytes[..], base, 0, 24);
    if base < mem.bytes.len { mem.bytes[base] = ftype; }
    let _ = store_u16_le(mem, p + 2, fs_flags);
    let _ = store_u64_le(mem, p + 8, rights);
    let _ = store_u64_le(mem, p + 16, if ftype == WASI_FILETYPE_DIRECTORY { WASI_VFS_FILE_RW_RIGHTS } else { 0 });
    return WASI_ERRNO_SUCCESS;
}

// fd_read for open VFS files (fd >= 3). Cursor advances atomically only after all iovecs succeed.
fn wasi_vfs_fd_read(vfs: WasiVfs&, mem: Memory&, fd: i32, iovs_ptr: i32, iovs_len: i32, nread_ptr: i32) -> i32 {
    let oidx, fidx, err_f = vfs_resolve_open_file(vfs, fd);
    guard err_f == WASI_ERRNO_SUCCESS else { return err_f; }
    guard oidx >= 0 && oidx < vfs.open_fds.len && fidx >= 0 && fidx < vfs.files.len else { return WASI_ERRNO_BADF; }
    guard vfs.open_fds[oidx].readable else { return WASI_ERRNO_ACCES; }
    let iov_start, iov_cnt, nread_addr, err_i = vfs_check_iovs(mem, iovs_ptr, iovs_len, nread_ptr);
    guard err_i == WASI_ERRNO_SUCCESS else { return err_i; }

    // Pre-validate every iovec destination buffer before mutating guest memory.
    for idx in iov_cnt {
        let iov_off = iov_start + idx * 8;
        let iov_len_off = iov_off + 4;
        guard iov_off >= 0 && iov_off <= mem.bytes.len - 8 && iov_len_off >= 0 && iov_len_off <= mem.bytes.len - 4 else {
            return WASI_ERRNO_FAULT;
        }
        let dst_s: i64 = core::read_le_u32(mem.bytes[..], iov_off);
        let req_n: i64 = core::read_le_u32(mem.bytes[..], iov_len_off);
        guard dst_s >= 0 && req_n >= 0 && dst_s <= mem.bytes.len - req_n else { return WASI_ERRNO_FAULT; }
    }

    let f_off = vfs.files[fidx].data_off as i64;
    let f_len = vfs.files[fidx].data_len as i64;
    var cur_pos = vfs.open_fds[oidx].cursor as i64;
    var total_read: i64 = 0;

    for idx in iov_cnt {
        let iov_off = iov_start + idx * 8;
        let iov_len_off = iov_off + 4;
        guard iov_off >= 0 && iov_off <= mem.bytes.len - 8 && iov_len_off >= 0 && iov_len_off <= mem.bytes.len - 4 else {
            return WASI_ERRNO_FAULT;
        }
        let dst_s: i64 = core::read_le_u32(mem.bytes[..], iov_off);
        let req_n: i64 = core::read_le_u32(mem.bytes[..], iov_len_off);
        guard dst_s >= 0 && req_n >= 0 && dst_s <= mem.bytes.len - req_n else { return WASI_ERRNO_FAULT; }

        let avail = if f_len > cur_pos { f_len - cur_pos } else { 0 };
        let n = min(req_n, avail);
        if n > 0 {
            let src_s = f_off + cur_pos;
            let dst_e = dst_s + n;
            let src_e = src_s + n;
            guard dst_s <= dst_e && dst_e <= mem.bytes.len
                && src_s >= 0 && src_s <= src_e && src_e <= vfs.data.len else { return WASI_ERRNO_FAULT; }
            mem.bytes[dst_s..dst_e].move_from(vfs.data[src_s..src_e]);
            cur_pos += n;
            total_read += n;
        }
    }

    guard oidx < vfs.open_fds.len else { return WASI_ERRNO_BADF; }
    vfs.open_fds[oidx].cursor = cur_pos as u64;
    let _ = store_u32_le(mem, nread_addr, total_read as! u32);
    return WASI_ERRNO_SUCCESS;
}

fn vfs_ensure_file_cap(vfs: WasiVfs&, fidx: i64, need_len: i64) -> bool {
    guard fidx >= 0 && fidx < vfs.files.len else { return false; }
    let old_cap = vfs.files[fidx].data_cap as i64;
    if need_len <= old_cap { return true; }
    let old_s = vfs.files[fidx].data_off as i64;
    let old_n = vfs.files[fidx].data_len as i64;
    var new_cap = max(need_len, old_cap * 2);
    if new_cap > vfs.max_bytes - vfs.data.len { new_cap = need_len; }
    let new_off, ok = vfs_alloc_region(vfs, new_cap);
    guard ok else { return false; }
    let new_s = new_off as i64;
    if old_n > 0 {
        let new_e = new_s + old_n;
        let old_e = old_s + old_n;
        guard new_s >= 0 && new_s <= new_e && new_e <= vfs.data.len
            && old_s >= 0 && old_s <= old_e && old_e <= vfs.data.len else { return false; }
        vfs.data[new_s..new_e].move_from(vfs.data[old_s..old_e]);
    }
    guard fidx < vfs.files.len else { return false; }
    vfs.files[fidx].data_off = new_off;
    vfs.files[fidx].data_cap = new_cap as! u32;
    return true;
}

// fd_write for open writable VFS files (fd >= 3). Pre-validates all iovecs before mutating VFS.
fn wasi_vfs_fd_write(vfs: WasiVfs&, mem: Memory&, fd: i32, iovs_ptr: i32, iovs_len: i32, nwritten_ptr: i32) -> i32 {
    let oidx, fidx, err_f = vfs_resolve_open_file(vfs, fd);
    guard err_f == WASI_ERRNO_SUCCESS else { return err_f; }
    guard oidx >= 0 && oidx < vfs.open_fds.len && fidx >= 0 && fidx < vfs.files.len else { return WASI_ERRNO_BADF; }
    guard !vfs.files[fidx].read_only else { return WASI_ERRNO_ROFS; }
    guard vfs.open_fds[oidx].writable else { return WASI_ERRNO_ACCES; }
    let iov_start, iov_cnt, nw_addr, err_i = vfs_check_iovs(mem, iovs_ptr, iovs_len, nwritten_ptr);
    guard err_i == WASI_ERRNO_SUCCESS else { return err_i; }

    var total_n: i64 = 0;
    for idx in iov_cnt {
        let iov_off = iov_start + idx * 8;
        let iov_len_off = iov_off + 4;
        guard iov_off >= 0 && iov_off <= mem.bytes.len - 8 && iov_len_off >= 0 && iov_len_off <= mem.bytes.len - 4 else {
            return WASI_ERRNO_FAULT;
        }
        let src_s: i64 = core::read_le_u32(mem.bytes[..], iov_off);
        let req_n: i64 = core::read_le_u32(mem.bytes[..], iov_len_off);
        guard src_s >= 0 && req_n >= 0 && src_s <= mem.bytes.len - req_n else { return WASI_ERRNO_FAULT; }
        guard req_n <= vfs.max_bytes - total_n else { return WASI_ERRNO_FBIG; }
        total_n += req_n;
    }

    if total_n == 0 {
        let _ = store_u32_le(mem, nw_addr, 0);
        return WASI_ERRNO_SUCCESS;
    }

    let cur = if vfs.open_fds[oidx].append { vfs.files[fidx].data_len as u64 } else { vfs.open_fds[oidx].cursor };
    guard cur <= (vfs.max_bytes as u64) && (total_n as u64) <= (vfs.max_bytes as u64) - cur else {
        return WASI_ERRNO_FBIG;
    }
    let cur_i = cur as i64;
    guard vfs_ensure_file_cap(vfs, fidx, cur_i + total_n) else { return WASI_ERRNO_FBIG; }
    guard oidx < vfs.open_fds.len && fidx < vfs.files.len else { return WASI_ERRNO_BADF; }

    let f_off = vfs.files[fidx].data_off as i64;
    let old_len = vfs.files[fidx].data_len as i64;
    if cur_i > old_len { gosling_mem_fill(vfs.data[..], f_off + old_len, 0, cur_i - old_len); }

    var write_pos = cur_i;
    for idx in iov_cnt {
        let iov_off = iov_start + idx * 8;
        let iov_len_off = iov_off + 4;
        guard iov_off >= 0 && iov_off <= mem.bytes.len - 8 && iov_len_off >= 0 && iov_len_off <= mem.bytes.len - 4 else {
            return WASI_ERRNO_FAULT;
        }
        let src_s: i64 = core::read_le_u32(mem.bytes[..], iov_off);
        let n:     i64 = core::read_le_u32(mem.bytes[..], iov_len_off);
        if n > 0 {
            let dst_s = f_off + write_pos;
            let dst_e = dst_s + n;
            let src_e = src_s + n;
            guard dst_s >= 0 && dst_s <= dst_e && dst_e <= vfs.data.len
                && src_s >= 0 && src_s <= src_e && src_e <= mem.bytes.len else { return WASI_ERRNO_FAULT; }
            vfs.data[dst_s..dst_e].move_from(mem.bytes[src_s..src_e]);
            write_pos += n;
        }
    }

    guard oidx < vfs.open_fds.len && fidx < vfs.files.len else { return WASI_ERRNO_BADF; }
    vfs.open_fds[oidx].cursor = write_pos as u64;
    if write_pos > old_len { vfs.files[fidx].data_len = write_pos as! u32; }
    let _ = store_u32_le(mem, nw_addr, total_n as! u32);
    return WASI_ERRNO_SUCCESS;
}

// fd_seek for open VFS files (fd >= 3).
fn wasi_vfs_fd_seek(vfs: WasiVfs&, mem: Memory&, fd: i32, offset: i64, whence: i32, newoffset_ptr: i32) -> i32 {
    let oidx, fidx, err_f = vfs_resolve_open_file(vfs, fd);
    guard err_f == WASI_ERRNO_SUCCESS else { return err_f; }
    guard oidx >= 0 && oidx < vfs.open_fds.len && fidx >= 0 && fidx < vfs.files.len else { return WASI_ERRNO_BADF; }
    let out_addr = (newoffset_ptr as! u32) as u64;
    guard check_bounds(mem, out_addr, 8) else { return WASI_ERRNO_FAULT; }

    let base_u: u64 = match whence {
        WASI_WHENCE_SET => 0,
        WASI_WHENCE_CUR => vfs.open_fds[oidx].cursor,
        WASI_WHENCE_END => vfs.files[fidx].data_len,
        _ => { return WASI_ERRNO_INVAL; },
    };

    var new_pos: u64 = 0;
    if offset >= 0 {
        let delta = offset as u64;
        guard delta <= (0x7FFFFFFFFFFFFFFF - base_u) else { return WASI_ERRNO_INVAL; }
        new_pos = base_u + delta;
    } else {
        let neg_mag = 0 - (offset as! u64);
        guard neg_mag <= base_u else { return WASI_ERRNO_INVAL; }
        new_pos = base_u - neg_mag;
    }

    vfs.open_fds[oidx].cursor = new_pos;
    let _ = store_u64_le(mem, out_addr, new_pos);
    return WASI_ERRNO_SUCCESS;
}

// fd_close for VFS descriptors (fd >= 3).
fn wasi_vfs_fd_close(vfs: WasiVfs&, fd: i32) -> i32 {
    let oidx = vfs_find_open_fd(vfs, fd);
    if oidx >= 0 && oidx < vfs.open_fds.len {
        vfs.open_fds[oidx].active = false;
        return WASI_ERRNO_SUCCESS;
    }
    let pidx = vfs_find_preopen(vfs, fd);
    if pidx >= 0 && pidx < vfs.preopens.len {
        vfs.preopens[pidx].active = false;
        return WASI_ERRNO_SUCCESS;
    }
    return WASI_ERRNO_BADF;
}

// fd_filestat_get(fd: i32, buf_ptr: i32) -> i32
fn wasi_fd_filestat_get(vfs: const WasiVfs&, mem: Memory&, fd: i32, buf_ptr: i32) -> i32 {
    let addr = (buf_ptr as! u32) as u64;
    if fd >= 0 && fd <= 2 {
        return vfs_write_filestat(mem, addr, fd as u64, WASI_FILETYPE_CHARACTER_DEVICE, 0);
    }
    if vfs_find_preopen(vfs, fd) >= 0 {
        return vfs_write_filestat(mem, addr, fd as u64, WASI_FILETYPE_DIRECTORY, 0);
    }
    let oidx = vfs_find_open_fd(vfs, fd);
    guard oidx >= 0 && oidx < vfs.open_fds.len else { return WASI_ERRNO_BADF; }
    let fidx = vfs.open_fds[oidx].file_idx as i64;
    guard fidx >= 0 && fidx < vfs.files.len && vfs.files[fidx].active else { return WASI_ERRNO_BADF; }
    let f .= vfs.files[fidx];
    return vfs_write_filestat(mem, addr, f.inode, WASI_FILETYPE_REGULAR_FILE, f.data_len);
}

// path_filestat_get(dirfd: i32, flags: i32, path_ptr: i32, path_len: i32, buf_ptr: i32) -> i32
fn wasi_path_filestat_get(vfs: const WasiVfs&, mem: Memory&, dirfd: i32, flags: i32, path_ptr: i32, path_len: i32, buf_ptr: i32) -> i32 {
    let _ = flags;
    guard vfs_find_preopen(vfs, dirfd) >= 0 else { return WASI_ERRNO_BADF; }
    let out_addr = (buf_ptr as! u32) as u64;
    guard check_bounds(mem, out_addr, 64) else { return WASI_ERRNO_FAULT; }
    let raw_path, err_p = vfs_read_guest_path(mem, path_ptr, path_len);
    guard err_p == WASI_ERRNO_SUCCESS else { return err_p; }
    let fidx = vfs_find_file(vfs, dirfd, raw_path);
    guard fidx >= 0 && fidx < vfs.files.len else { return WASI_ERRNO_NOENT; }
    let f .= vfs.files[fidx];
    return vfs_write_filestat(mem, out_addr, f.inode, WASI_FILETYPE_REGULAR_FILE, f.data_len);
}

// fd_readdir(fd: i32, buf_ptr: i32, buf_len: i32, cookie: u64, bufused_ptr: i32) -> i32
fn wasi_fd_readdir(vfs: const WasiVfs&, mem: Memory&, fd: i32, buf_ptr: i32, buf_len: i32, cookie: u64, bufused_ptr: i32) -> i32 {
    if vfs_find_preopen(vfs, fd) < 0 {
        return if vfs_find_open_fd(vfs, fd) >= 0 { WASI_ERRNO_NOTDIR } else { WASI_ERRNO_BADF };
    }
    guard buf_len >= 0 else { return WASI_ERRNO_INVAL; }
    let out_addr = (buf_ptr as! u32) as u64;
    let cap = buf_len as u64;
    let used_addr = (bufused_ptr as! u32) as u64;
    guard check_bounds(mem, out_addr, cap) && check_bounds(mem, used_addr, 4) else { return WASI_ERRNO_FAULT; }
    if cookie >= (vfs.files.len as u64) {
        let _ = store_u32_le(mem, used_addr, 0);
        return WASI_ERRNO_SUCCESS;
    }
    let cookie_i = cookie as i64;
    let cap_i = cap as i64;
    let dst_base = out_addr as i64;
    var used:      i64 = 0;
    var entry_idx: i64 = 0;

    for &f in vfs.files {
        if !f.active || f.dir_fd != fd { continue; }
        let cur_idx = entry_idx;
        entry_idx += 1;
        if cur_idx < cookie_i { continue; }
        if used >= cap_i { break; }

        let hdr = vfs_format_dirent(cur_idx, f.inode, f.rel_path.len);
        let hdr_copy = min(24, cap_i - used);
        let hd_s = dst_base + used;
        let hd_e = hd_s + hdr_copy;
        guard hdr_copy >= 0 && hdr_copy <= hdr.len && hd_s >= 0 && hd_s <= hd_e && hd_e <= mem.bytes.len else {
            return WASI_ERRNO_FAULT;
        }
        mem.bytes[hd_s..hd_e].move_from(hdr[0..hdr_copy]);
        used += hdr_copy;
        if used >= cap_i { break; }

        let name = f.rel_path[..];
        let name_copy = min(name.len, cap_i - used);
        if name_copy > 0 {
            let nd_s = dst_base + used;
            let nd_e = nd_s + name_copy;
            guard name_copy <= name.len && nd_s >= 0 && nd_s <= nd_e && nd_e <= mem.bytes.len else {
                return WASI_ERRNO_FAULT;
            }
            mem.bytes[nd_s..nd_e].move_from(name[0..name_copy]);
            used += name_copy;
        }
    }
    let _ = store_u32_le(mem, used_addr, used as! u32);
    return WASI_ERRNO_SUCCESS;
}
