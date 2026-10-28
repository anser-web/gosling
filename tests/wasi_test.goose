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

fn main() {
    var runner = core::new_runner("Gosling WASI Preview 1 Subsystem Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. WASI fd_write & Scattered I/O", test_wasi_fd_write_iovecs);
    core::run_case(runner, "2. WASI Clocks, Process Exit & System Services", test_wasi_system_services);
    let ok = core::finish(runner);
    assert(ok);
}
