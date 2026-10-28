// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Verification suite for WASI (WebAssembly System Interface) Preview 1 Subsystem (wasm/wasi.goose).
import std;
import core from "..";
import gosling from "..";

fn test_wasi_fd_write_iovecs(t: core::T&) {
    t.run("Write to Captured Stdout via Single iovec") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::new_memory(1, 1, true);

        // Put text "Hello, WASI!" at memory address 100
        let msg = "Hello, WASI!";
        for i in msg.len {
            gosling::store_u8(mem, 100 + (i as u32), msg[i]);
        }

        // Put iovec struct at memory address 200: { base: 100, len: msg.len }
        gosling::store_u32_le(mem, 200, 100 as u32);
        gosling::store_u32_le(mem, 204, msg.len as u32);

        // Call wasi_fd_write(fd=1 (stdout), iovs_ptr=200, iovs_len=1, nwritten_ptr=208)
        let errno = gosling::wasi_fd_write(ctx, mem, 1, 200, 1, 208);
        sub.assert_eq(errno, gosling::WASI_ERRNO_SUCCESS, "fd_write returns success");

        let nwritten, _ = gosling::load_u32_le(mem, 208);
        sub.assert_eq(nwritten, msg.len as u32, "nwritten matches message length");
        sub.assert_eq(ctx.captured_stdout[..], "Hello, WASI!", "captured stdout matches buffer");
    };

    t.run("Scattered iovecs Write to Stderr") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::new_memory(1, 1, true);

        // iovec 0: "Error: " at 100
        let part1 = "Error: ";
        for i in part1.len {
            gosling::store_u8(mem, 100 + (i as u32), part1[i]);
        }
        // iovec 1: "Fatal failure!" at 150
        let part2 = "Fatal failure!";
        for i in part2.len {
            gosling::store_u8(mem, 150 + (i as u32), part2[i]);
        }

        // iovecs array at 300: 2 iovecs
        gosling::store_u32_le(mem, 300, 100 as u32);
        gosling::store_u32_le(mem, 304, part1.len as u32);
        gosling::store_u32_le(mem, 308, 150 as u32);
        gosling::store_u32_le(mem, 312, part2.len as u32);

        // Call wasi_fd_write(fd=2 (stderr), iovs_ptr=300, iovs_len=2, nwritten_ptr=320)
        let errno = gosling::wasi_fd_write(ctx, mem, 2, 300, 2, 320);
        sub.assert_eq(errno, gosling::WASI_ERRNO_SUCCESS, "fd_write to stderr succeeds");

        let total_len = (part1.len + part2.len) as u32;
        let nwritten, _ = gosling::load_u32_le(mem, 320);
        sub.assert_eq(nwritten, total_len, "nwritten equals combined parts");
        sub.assert_eq(ctx.captured_stderr[..], "Error: Fatal failure!", "captured stderr assembled scattered parts");
    };

    t.run("Invalid File Descriptor and Fault Handling") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::new_memory(1, 1, true);

        // fd 3 is invalid
        let err_badf = gosling::wasi_fd_write(ctx, mem, 3, 100, 1, 200);
        sub.assert_eq(err_badf, gosling::WASI_ERRNO_BADF, "invalid fd returns WASI_ERRNO_BADF");

        // iovs_ptr out of bounds
        let err_fault = gosling::wasi_fd_write(ctx, mem, 1, 65536, 1, 200);
        sub.assert_eq(err_fault, gosling::WASI_ERRNO_FAULT, "out of bounds iovs_ptr returns WASI_ERRNO_FAULT");
    };

    t.run("Atomic Rollback of Captured Buffer on Fault via Defer") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::new_memory(1, 1, true);

        // Initial valid write
        let msg = "Initial";
        for i in msg.len {
            gosling::store_u8(mem, 100 + (i as u32), msg[i]);
        }
        gosling::store_u32_le(mem, 200, 100 as u32);
        gosling::store_u32_le(mem, 204, msg.len as u32);
        let err1 = gosling::wasi_fd_write(ctx, mem, 1, 200, 1, 208);
        sub.assert_eq(err1, gosling::WASI_ERRNO_SUCCESS, "initial write succeeds");
        sub.assert_eq(ctx.captured_stdout[..], "Initial", "initial stdout matches");

        // Attempt scattered write with valid first iovec ("APPEND") but second iovec out of bounds
        let part = "APPEND";
        for i in part.len {
            gosling::store_u8(mem, 300 + (i as u32), part[i]);
        }
        gosling::store_u32_le(mem, 400, 300 as u32);
        gosling::store_u32_le(mem, 404, part.len as u32);
        // Faulty iovec: base address 999999 exceeds 1 page (65536)
        gosling::store_u32_le(mem, 408, 999999 as u32);
        gosling::store_u32_le(mem, 412, 10 as u32);

        let err2 = gosling::wasi_fd_write(ctx, mem, 1, 400, 2, 208);
        sub.assert_eq(err2, gosling::WASI_ERRNO_FAULT, "faulty write returns WASI_ERRNO_FAULT");
        sub.assert_eq(ctx.captured_stdout[..], "Initial", "defer atomically rolled back partial write");

        // Attempt write where data is valid but nwritten_ptr faults
        let err3 = gosling::wasi_fd_write(ctx, mem, 1, 200, 1, 65536);
        sub.assert_eq(err3, gosling::WASI_ERRNO_FAULT, "out of bounds nwritten_ptr returns FAULT");
        sub.assert_eq(ctx.captured_stdout[..], "Initial", "defer rolled back write when nwritten_ptr faulted");
    };
}

fn test_wasi_system_services(t: core::T&) {
    t.run("Process Exit Context") { sub =>
        var ctx = gosling::new_wasi_context(false);
        sub.assert_false(ctx.has_exited, "initially not exited");
        sub.assert_eq(ctx.exit_code, 0, "initial exit code 0");

        gosling::wasi_proc_exit(ctx, 42);
        sub.assert_true(ctx.has_exited, "has_exited marked true");
        sub.assert_eq(ctx.exit_code, 42, "exit code updated to 42");
    };

    t.run("Clock Time Retrieval") { sub =>
        var mem = gosling::new_memory(1, 1, true);
        let errno = gosling::wasi_clock_time_get(mem, 0, 0, 100);
        sub.assert_eq(errno, gosling::WASI_ERRNO_SUCCESS, "clock_time_get succeeds");

        let nanos, _ = gosling::load_u64_le(mem, 100);
        sub.assert_true(nanos > 0, "timestamp > 0");
    };

    t.run("Random Byte Generation") { sub =>
        var mem = gosling::new_memory(1, 1, true);
        let errno = gosling::wasi_random_get(mem, 200, 16);
        sub.assert_eq(errno, gosling::WASI_ERRNO_SUCCESS, "random_get succeeds");

        var has_non_zero = false;
        for i in 16 {
            let b, _ = gosling::load_u8(mem, 200 + (i as u32));
            if b != 0 { has_non_zero = true; }
        }
        sub.assert_true(has_non_zero, "random bytes written to memory");
    };

    t.run("Environment and Argument Sizes") { sub =>
        var mem = gosling::new_memory(1, 1, true);
        let err_env = gosling::wasi_environ_sizes_get(mem, 50, 54);
        sub.assert_eq(err_env, gosling::WASI_ERRNO_SUCCESS, "environ_sizes_get succeeds");
        let env_cnt, _ = gosling::load_u32_le(mem, 50);
        sub.assert_eq(env_cnt, 0 as u32, "default environment count 0");

        let err_args = gosling::wasi_args_sizes_get(mem, 60, 64);
        sub.assert_eq(err_args, gosling::WASI_ERRNO_SUCCESS, "args_sizes_get succeeds");
        let arg_cnt, _ = gosling::load_u32_le(mem, 60);
        sub.assert_eq(arg_cnt, 0 as u32, "default args count 0");
    };
}

fn test_wasi_sockets_and_polling(t: core::T&) {
    t.run("fd_fdstat_get Filetype and Rights Invariants") { sub =>
        var mem = gosling::new_memory(1, 1, true);

        // Check stdout (fd 1) -> character device (2)
        let err1 = gosling::wasi_fd_fdstat_get(mem, 1, 100);
        sub.assert_eq(err1, gosling::WASI_ERRNO_SUCCESS, "fdstat_get for stdout succeeds");
        let ft1, _ = gosling::load_u8(mem, 100);
        sub.assert_eq(ft1, 2, "stdout is character device (2)");

        // Check socket (fd 3) -> socket_stream (6)
        let err2 = gosling::wasi_fd_fdstat_get(mem, 3, 200);
        sub.assert_eq(err2, gosling::WASI_ERRNO_SUCCESS, "fdstat_get for socket succeeds");
        let ft2, _ = gosling::load_u8(mem, 200);
        sub.assert_eq(ft2, 6, "fd 3 is socket_stream (6)");
    };

    t.run("fd_read and stdin Streaming Invariants") { sub =>
        var ctx = gosling::new_wasi_context(true);
        gosling::wasi_set_stdin(ctx, "GET / HTTP/1.1\r\n\r\n");

        var mem = gosling::new_memory(1, 1, true);
        // Setup iovec at 100 pointing to buffer at 200 (length 32)
        gosling::store_u32_le(mem, 100, 200);
        gosling::store_u32_le(mem, 104, 32);

        let err = gosling::wasi_fd_read(ctx, mem, 0, 100, 1, 108);
        sub.assert_eq(err, gosling::WASI_ERRNO_SUCCESS, "fd_read succeeds");

        let nread, _ = gosling::load_u32_le(mem, 108);
        sub.assert_eq(nread, 18, "read 18 bytes from stdin buffer");

        var read_bytes: u8[..32] = [];
        for i in 18 {
            let b, _ = gosling::load_u8(mem, 200 + (i as u32));
            read_bytes.push(b);
        }
        sub.assert_eq(read_bytes[..], "GET / HTTP/1.1\r\n\r\n", "payload accurately received");
    };

    t.run("poll_oneoff Multiplexing and Sockets Invariants") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::new_memory(1, 1, true);

        // Subscription at 100: userdata=0xDEADBEEF, type=1 (fd_read)
        gosling::store_u64_le(mem, 100, 0xDEADBEEF as u64);
        gosling::store_u8(mem, 108, 1); // fd_read
        // Output event buffer at 200
        let err_poll = gosling::wasi_poll_oneoff(mem, 100, 200, 1, 250);
        sub.assert_eq(err_poll, gosling::WASI_ERRNO_SUCCESS, "poll_oneoff succeeds");

        let nevents, _ = gosling::load_u32_le(mem, 250);
        sub.assert_eq(nevents, 1, "1 event returned");
        let u_out, _ = gosling::load_u64_le(mem, 200);
        sub.assert_eq(u_out, 0xDEADBEEF as u64, "userdata preserved in event");

        // Socket send and shutdown
        let err_shut = gosling::wasi_sock_shutdown(3, 2);
        sub.assert_eq(err_shut, gosling::WASI_ERRNO_SUCCESS, "sock_shutdown succeeds");
    };
}

fn main() {
    var runner = core::new_runner("Gosling WASI Preview 1 Subsystem Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. WASI fd_write & Scattered I/O", test_wasi_fd_write_iovecs);
    core::run_case(runner, "2. WASI Clocks, Process Exit & System Services", test_wasi_system_services);
    core::run_case(runner, "3. WASI Sockets, Polling & Streaming I/O", test_wasi_sockets_and_polling);
    let ok = core::finish(runner);
    assert(ok);
}
