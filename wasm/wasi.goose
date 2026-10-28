// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WASI Preview 1 (wasi_snapshot_preview1) system call host implementation.
// Provides zero-allocation host bindings for I/O, clocks, random seeds, and exit codes.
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

// WASI host context
struct WasiContext {
    exit_code: i32 = 0,
    has_exited: bool = false,
    captured_stdout: u8[..4096] = [],
    captured_stderr: u8[..1024] = [],
    capture_output: bool = false,
}

fn new_wasi_context(capture_output: bool = false) -> WasiContext {
    return WasiContext {
        exit_code: 0,
        has_exited: false,
        captured_stdout: [],
        captured_stderr: [],
        capture_output: capture_output,
    };
}

// fd_write(fd: i32, iovs_ptr: i32, iovs_len: i32, nwritten_ptr: i32) -> i32
fn wasi_fd_write(ctx: WasiContext&, mem: Memory&, fd: i32, iovs_ptr: i32, iovs_len: i32, nwritten_ptr: i32) -> i32 {
    guard fd == 1 || fd == 2 else { return WASI_ERRNO_BADF; }
    guard iovs_len >= 0 else { return WASI_ERRNO_INVAL; }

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
            if fd == 1 {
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

// args_sizes_get(argc_ptr: i32, argv_buf_size_ptr: i32) -> i32
fn wasi_args_sizes_get(mem: Memory&, argc_ptr: i32, argv_buf_size_ptr: i32) -> i32 {
    let err1 = store_u32_le(mem, argc_ptr as! u32, 0);
    guard err1 == TrapCode.None else { return WASI_ERRNO_FAULT; }
    let err2 = store_u32_le(mem, argv_buf_size_ptr as! u32, 0);
    guard err2 == TrapCode.None else { return WASI_ERRNO_FAULT; }
    return WASI_ERRNO_SUCCESS;
}
