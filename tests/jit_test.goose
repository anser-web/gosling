// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Verification suite for the single-pass baseline JIT / AOT compiler (Wasm -> native x86_64 machine code).
import std;
import core from "..";
import gosling from "..";

fn test_jit_x64_arithmetic_and_bitwise(t: core::T&) {
    t.run("JIT Code Generation & Verification of x86_64 Machine Code") { sub =>
        // Wasm bytecode for: return (local0 * 7) + (local1 ^ 42)
        let code_bytes: u8[13] = [
            0x20, 0x00,             // local.get 0
            0x42, 0x07,             // i64.const 7
            0x7E,                   // i64.mul
            0x20, 0x01,             // local.get 1
            0x42, 0x2A,             // i64.const 42
            0x85,                   // i64.xor
            0x7C,                   // i64.add
            0x0F,                   // return
            0x0B,                   // end
        ];

        let x64_buf, ok_jit = gosling::compile_wasm_to_x64(code_bytes[..], 2, 2, true);
        sub.assert_true(ok_jit, "Wasm bytecode successfully translated to x86_64 machine code");
        sub.assert_true(x64_buf.bytes.len > 0, "Non-empty machine code buffer generated");

        // Verify standard x86_64 function prologue: push rbp (0x55), mov rbp, rsp (0x48, 0x89, 0xE5)
        sub.assert_eq(x64_buf.bytes[0], 0x55, "Prologue starts with push rbp (0x55)");
        sub.assert_eq(x64_buf.bytes[1], 0x48, "Prologue contains REX.W prefix (0x48)");
        sub.assert_eq(x64_buf.bytes[2], 0x89, "Prologue contains mov rbp, rsp (0x89)");
        sub.assert_eq(x64_buf.bytes[3], 0xE5, "Prologue contains ModR/M 0xE5");

        // Verify standard x86_64 function epilogue: pop rax (0x58), mov rsp, rbp (0x48, 0x89, 0xEC), pop rbp (0x5D), ret (0xC3)
        let last_idx = x64_buf.bytes.len - 1;
        sub.assert_eq(x64_buf.bytes[last_idx], 0xC3, "Epilogue terminates with ret (0xC3)");
        sub.assert_eq(x64_buf.bytes[last_idx - 1], 0x5D, "Epilogue has pop rbp (0x5D)");
    };

    t.run("Native x86_64 JIT Execution - Complex Arithmetic & Bitwise Logic") { sub =>
        // Wasm bytecode: return (arg0 * 7) + (arg1 ^ 42)
        let code_arith: u8[13] = [
            0x20, 0x00,             // local.get 0
            0x42, 0x07,             // i64.const 7
            0x7E,                   // i64.mul
            0x20, 0x01,             // local.get 1
            0x42, 0x2A,             // i64.const 42
            0x85,                   // i64.xor
            0x7C,                   // i64.add
            0x0F,                   // return
            0x0B,                   // end
        ];

        let x64_buf, ok = gosling::compile_wasm_to_x64(code_arith[..], 2, 2, true);
        sub.assert_true(ok, "JIT compilation succeeded");

        // Execute natively on CPU: (10 * 7) + (50 ^ 42) = 70 + 24 = 94
        let result = gosling::native_jit_exec(x64_buf.bytes[..], 10, 50);
        sub.assert_eq(result, 94, "Native execution of (10 * 7) + (50 ^ 42) equals 94");

        // Execute second vector: (5 * 7) + (42 ^ 42) = 35 + 0 = 35
        let result2 = gosling::native_jit_exec(x64_buf.bytes[..], 5, 42);
        sub.assert_eq(result2, 35, "Native execution of (5 * 7) + (42 ^ 42) equals 35");
    };

    t.run("Native x86_64 JIT Execution - Bitwise Shifts and Masking") { sub =>
        // Wasm bytecode: return (arg0 << 4) | (arg1 >> 2)
        let code_shift: u8[13] = [
            0x20, 0x00,             // local.get 0
            0x42, 0x04,             // i64.const 4
            0x86,                   // i64.shl
            0x20, 0x01,             // local.get 1
            0x42, 0x02,             // i64.const 2
            0x88,                   // i64.shr_u
            0x84,                   // i64.or
            0x0F,                   // return
            0x0B,                   // end
        ];

        let x64_buf, ok = gosling::compile_wasm_to_x64(code_shift[..], 2, 2, true);
        sub.assert_true(ok, "JIT compilation for shifts succeeded");

        // Execute natively on CPU: (3 << 4) | (16 >> 2) = 48 | 4 = 52
        let result = gosling::native_jit_exec(x64_buf.bytes[..], 3, 16);
        sub.assert_eq(result, 52, "Native execution of (3 << 4) | (16 >> 2) equals 52");
    };

    t.run("Native x86_64 JIT Execution - Comparisons & Division") { sub =>
        // Division: arg0 / arg1
        let code_div: u8[7] = [
            0x20, 0x00,             // local.get 0
            0x20, 0x01,             // local.get 1
            0x7F,                   // i64.div_s
            0x0F,                   // return
            0x0B,                   // end
        ];
        let x64_div, ok_d = gosling::compile_wasm_to_x64(code_div[..], 2, 2, true);
        sub.assert_true(ok_d, "div_s JIT compiled");
        let div_res = gosling::native_jit_exec(x64_div.bytes[..], 100, 4);
        sub.assert_eq(div_res, 25, "100 / 4 == 25 on native CPU");

        // Comparison: arg0 < arg1 (OP_I64_LT_S: 0x53)
        let code_lt: u8[7] = [
            0x20, 0x00,             // local.get 0
            0x20, 0x01,             // local.get 1
            0x53,                   // i64.lt_s
            0x0F,                   // return
            0x0B,                   // end
        ];
        let x64_lt, ok_lt = gosling::compile_wasm_to_x64(code_lt[..], 2, 2, true);
        sub.assert_true(ok_lt, "lt_s JIT compiled");
        let lt_true = gosling::native_jit_exec(x64_lt.bytes[..], 10, 20);
        sub.assert_eq(lt_true, 1, "10 < 20 is 1");
        let lt_false = gosling::native_jit_exec(x64_lt.bytes[..], 30, 20);
        sub.assert_eq(lt_false, 0, "30 < 20 is 0");

        // Comparison: arg0 == arg1 (OP_I64_EQ: 0x51)
        let code_eq: u8[7] = [
            0x20, 0x00,             // local.get 0
            0x20, 0x01,             // local.get 1
            0x51,                   // i64.eq
            0x0F,                   // return
            0x0B,                   // end
        ];
        let x64_eq, ok_eq = gosling::compile_wasm_to_x64(code_eq[..], 2, 2, true);
        sub.assert_true(ok_eq, "eq JIT compiled");
        let eq_true = gosling::native_jit_exec(x64_eq.bytes[..], 42, 42);
        sub.assert_eq(eq_true, 1, "42 == 42 is 1");
        let eq_false = gosling::native_jit_exec(x64_eq.bytes[..], 42, 43);
        sub.assert_eq(eq_false, 0, "42 == 43 is 0");
    };
}

fn main() {
    var runner = core::new_runner("Gosling x86_64 JIT / AOT Compiler Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. x86_64 JIT Code Generation & Native CPU Execution", test_jit_x64_arithmetic_and_bitwise);
    let ok = core::finish(runner);
    assert(ok);
}
