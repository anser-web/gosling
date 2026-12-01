// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Verification suite for WASI (WebAssembly System Interface) Preview 1 Subsystem (wasm/wasi.goose).
//
// RUN: goose build -o %t.exe %s
// RUN: %t.exe
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn test_wasi_fd_write_iovecs(t: lit::T&) {
    t.run("Write to Captured Stdout via Single iovec") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");

        let msg = "Hello, WASI!";
        for i in msg.len {
            let _ = gosling::store_u8(mem, (100 + i) as u64, msg[i]);
        }

        let _ = gosling::store_u32_le(mem, 200, 100);
        let _ = gosling::store_u32_le(mem, 204, msg.len as! u32);

        let errno = gosling::wasi_fd_write(ctx, mem, 1, 200, 1, 208);
        sub.assert_eq(errno, gosling::WASI_ERRNO_SUCCESS, "fd_write returns success");

        let nwritten, _ = gosling::load_u32_le(mem, 208);
        sub.assert_eq(nwritten, msg.len as! u32, "nwritten matches message length");
        sub.assert_eq(ctx.captured_stdout[..], "Hello, WASI!", "captured stdout matches buffer");
    };

    t.run("Scattered iovecs Write to Stderr") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");

        let part1 = "Error: ";
        for i in part1.len {
            let _ = gosling::store_u8(mem, (100 + i) as u64, part1[i]);
        }
        let part2 = "Fatal failure!";
        for i in part2.len {
            let _ = gosling::store_u8(mem, (150 + i) as u64, part2[i]);
        }

        let _ = gosling::store_u32_le(mem, 300, 100);
        let _ = gosling::store_u32_le(mem, 304, part1.len as! u32);
        let _ = gosling::store_u32_le(mem, 308, 150);
        let _ = gosling::store_u32_le(mem, 312, part2.len as! u32);

        let errno = gosling::wasi_fd_write(ctx, mem, 2, 300, 2, 320);
        sub.assert_eq(errno, gosling::WASI_ERRNO_SUCCESS, "fd_write to stderr succeeds");

        let total_len = (part1.len + part2.len) as! u32;
        let nwritten, _ = gosling::load_u32_le(mem, 320);
        sub.assert_eq(nwritten, total_len, "nwritten equals combined parts");
        sub.assert_eq(ctx.captured_stderr[..], "Error: Fatal failure!", "captured stderr assembled scattered parts");
    };

    t.run("Invalid File Descriptor and Fault Handling") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");

        let err_badf = gosling::wasi_fd_write(ctx, mem, 3, 100, 1, 200);
        sub.assert_eq(err_badf, gosling::WASI_ERRNO_BADF, "invalid fd returns WASI_ERRNO_BADF");

        let err_fault = gosling::wasi_fd_write(ctx, mem, 1, 65536, 1, 200);
        sub.assert_eq(err_fault, gosling::WASI_ERRNO_FAULT, "out of bounds iovs_ptr returns WASI_ERRNO_FAULT");
    };

    t.run("Atomic Rollback of Captured Buffer on Fault via Defer") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");

        let msg = "Initial";
        for i in msg.len {
            let _ = gosling::store_u8(mem, (100 + i) as u64, msg[i]);
        }
        let _ = gosling::store_u32_le(mem, 200, 100);
        let _ = gosling::store_u32_le(mem, 204, msg.len as! u32);
        let err1 = gosling::wasi_fd_write(ctx, mem, 1, 200, 1, 208);
        sub.assert_eq(err1, gosling::WASI_ERRNO_SUCCESS, "initial write succeeds");
        sub.assert_eq(ctx.captured_stdout[..], "Initial", "initial stdout matches");

        let part = "APPEND";
        for i in part.len {
            let _ = gosling::store_u8(mem, (300 + i) as u64, part[i]);
        }
        let _ = gosling::store_u32_le(mem, 400, 300);
        let _ = gosling::store_u32_le(mem, 404, part.len as! u32);
        let _ = gosling::store_u32_le(mem, 408, 999999);
        let _ = gosling::store_u32_le(mem, 412, 10);

        let err2 = gosling::wasi_fd_write(ctx, mem, 1, 400, 2, 208);
        sub.assert_eq(err2, gosling::WASI_ERRNO_FAULT, "faulty write returns WASI_ERRNO_FAULT");
        sub.assert_eq(ctx.captured_stdout[..], "Initial", "defer atomically rolled back partial write");

        let err3 = gosling::wasi_fd_write(ctx, mem, 1, 200, 1, 65536);
        sub.assert_eq(err3, gosling::WASI_ERRNO_FAULT, "out of bounds nwritten_ptr returns FAULT");
        sub.assert_eq(ctx.captured_stdout[..], "Initial", "defer rolled back write when nwritten_ptr faulted");
    };
}

fn test_wasi_system_services(t: lit::T&) {
    t.run("Process Exit Context") { sub =>
        var ctx = gosling::new_wasi_context(false);
        sub.assert_false(ctx.has_exited, "initially not exited");
        sub.assert_eq(ctx.exit_code, 0, "initial exit code 0");

        gosling::wasi_proc_exit(ctx, 42);
        sub.assert_true(ctx.has_exited, "has_exited marked true");
        sub.assert_eq(ctx.exit_code, 42, "exit code updated to 42");
    };

    t.run("Clock Time Retrieval") { sub =>
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");
        let errno = gosling::wasi_clock_time_get(mem, 0, 0, 100);
        sub.assert_eq(errno, gosling::WASI_ERRNO_SUCCESS, "clock_time_get realtime succeeds");

        let nanos, _ = gosling::load_u64_le(mem, 100);
        sub.assert_true(nanos > 0, "timestamp > 0");

        let errno_m = gosling::wasi_clock_time_get(mem, 1, 0, 108);
        sub.assert_eq(errno_m, gosling::WASI_ERRNO_SUCCESS, "clock_time_get monotonic succeeds");
        let errno_bad = gosling::wasi_clock_time_get(mem, 99, 0, 108);
        sub.assert_eq(errno_bad, gosling::WASI_ERRNO_INVAL, "unknown clock id rejected");
    };

    t.run("Random Byte Generation (OS CSPRNG)") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");
        let errno = gosling::wasi_random_get(ctx, mem, 200, 16);
        sub.assert_eq(errno, gosling::WASI_ERRNO_SUCCESS, "random_get succeeds");

        var has_non_zero = false;
        for i in 16 {
            let b, _ = gosling::load_u8(mem, (200 + i) as u64);
            if b != 0 { has_non_zero = true; }
        }
        sub.assert_true(has_non_zero, "random bytes written to memory");
    };

    t.run("Environment and Argument Sizes") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");
        let err_env = gosling::wasi_environ_sizes_get(ctx, mem, 50, 54);
        sub.assert_eq(err_env, gosling::WASI_ERRNO_SUCCESS, "environ_sizes_get succeeds");
        let env_cnt, _ = gosling::load_u32_le(mem, 50);
        sub.assert_eq(env_cnt, 0 as u32, "default environment count 0");

        let err_args = gosling::wasi_args_sizes_get(ctx, mem, 60, 64);
        sub.assert_eq(err_args, gosling::WASI_ERRNO_SUCCESS, "args_sizes_get succeeds");
        let arg_cnt, _ = gosling::load_u32_le(mem, 60);
        sub.assert_eq(arg_cnt, 0 as u32, "default args count 0");
    };
}

fn test_wasi_fd_and_fail_closed_syscalls(t: lit::T&) {
    t.run("fd_fdstat_get Layout and Fail-Closed FD Checks") { sub =>
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");

        let err1 = gosling::wasi_fd_fdstat_get(mem, 1, 100);
        sub.assert_eq(err1, gosling::WASI_ERRNO_SUCCESS, "fdstat_get for stdout succeeds");
        let ft1, _ = gosling::load_u8(mem, 100);
        let pad1, _ = gosling::load_u8(mem, 101);
        let flags1, _ = gosling::load_u16_le(mem, 102);
        let rights1, _ = gosling::load_u64_le(mem, 108);
        sub.assert_eq(ft1, 2 as u8, "stdout is character device (2)");
        sub.assert_eq(pad1, 0 as u8, "padding byte +1 is zero");
        sub.assert_eq(flags1, 0 as u16, "fs_flags at +2 is zero");
        sub.assert_eq(rights1, gosling::WASI_RIGHT_FD_WRITE, "stdout rights_base is FD_WRITE");

        let err2 = gosling::wasi_fd_fdstat_get(mem, 3, 200);
        sub.assert_eq(err2, gosling::WASI_ERRNO_BADF, "unknown fd 3 fails closed with BADF");
    };

    t.run("fd_read and stdin Streaming Invariants") { sub =>
        var ctx = gosling::new_wasi_context(true);
        sub.assert_true(gosling::wasi_set_stdin(ctx, "GET / HTTP/1.1\r\n\r\n"), "set stdin");

        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");
        let _ = gosling::store_u32_le(mem, 100, 200);
        let _ = gosling::store_u32_le(mem, 104, 32);

        let err_badf = gosling::wasi_fd_read(ctx, mem, 99, 100, 1, 108);
        sub.assert_eq(err_badf, gosling::WASI_ERRNO_BADF, "fd_read rejects non-stdin fd");

        let err = gosling::wasi_fd_read(ctx, mem, 0, 100, 1, 108);
        sub.assert_eq(err, gosling::WASI_ERRNO_SUCCESS, "fd_read succeeds");

        let nread, _ = gosling::load_u32_le(mem, 108);
        sub.assert_eq(nread, 18 as u32, "read 18 bytes from stdin buffer");

        var read_bytes: u8[..32] = [];
        for i in 18 {
            let b, _ = gosling::load_u8(mem, (200 + i) as u64);
            read_bytes.push(b);
        }
        sub.assert_eq(read_bytes[..], "GET / HTTP/1.1\r\n\r\n", "payload accurately received");
    };

    t.run("poll_oneoff, fd_seek, and Sockets Fail Closed") { sub =>
        sub.assert_eq(gosling::wasi_fd_seek(1, 0, 0, 100), gosling::WASI_ERRNO_SPIPE, "stdio seek returns SPIPE");
        sub.assert_eq(gosling::wasi_fd_seek(9, 0, 0, 100), gosling::WASI_ERRNO_BADF, "unknown fd seek returns BADF");
        sub.assert_eq(gosling::wasi_poll_oneoff(100, 200, 1, 250), gosling::WASI_ERRNO_NOSYS, "poll_oneoff returns NOSYS");
        sub.assert_eq(gosling::wasi_sock_recv(3, 0, 0, 0, 0, 0), gosling::WASI_ERRNO_NOSYS, "sock_recv returns NOSYS");
        sub.assert_eq(gosling::wasi_sock_send(3, 0, 0, 0, 0), gosling::WASI_ERRNO_NOSYS, "sock_send returns NOSYS");
        sub.assert_eq(gosling::wasi_sock_shutdown(3, 2), gosling::WASI_ERRNO_NOSYS, "sock_shutdown returns NOSYS");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling WASI Preview 1 Subsystem Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. WASI fd_write & Scattered I/O", test_wasi_fd_write_iovecs);
    lit::run_case(runner, "2. WASI Clocks, Process Exit & System Services", test_wasi_system_services);
    lit::run_case(runner, "3. WASI FD Validation & Fail-Closed Syscalls", test_wasi_fd_and_fail_closed_syscalls);
    let ok = lit::finish(runner);
    assert(ok);
}
