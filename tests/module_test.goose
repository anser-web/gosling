// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Verification suite for WebAssembly Binary Decoding & Module Instantiation (wasm/module.goose, wasm/instance.goose).
//
// RUN: goose build -o %t.exe %s
// RUN: %t.exe
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn test_binary_header_validation(t: lit::T&) {
    t.run("Valid Magic and Version") { sub =>
        let valid_hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        var mod = gosling::Module { .. };
        let err = gosling::parse_module(mod, valid_hdr[..]);
        sub.assert_eq(err, gosling::WasmError.Ok, "valid header parses ok");
        sub.assert_eq(mod.funcs.len, 0, "no functions");
    };

    t.run("Invalid Magic Rejection") { sub =>
        let bad_magic: u8[8] = [0x00, 0x58, 0x58, 0x58, 0x01, 0x00, 0x00, 0x00];
        var mod = gosling::Module { .. };
        let err = gosling::parse_module(mod, bad_magic[..]);
        sub.assert_eq(err, gosling::WasmError.InvalidMagic, "bad magic rejected");
    };

    t.run("Invalid Version Rejection") { sub =>
        let bad_ver: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x02, 0x00, 0x00, 0x00];
        var mod = gosling::Module { .. };
        let err = gosling::parse_module(mod, bad_ver[..]);
        sub.assert_eq(err, gosling::WasmError.InvalidVersion, "version 2 rejected");
    };

    t.run("Limits and Constant Expression Cursor Rollback with Defer") { sub =>
        let bad_limits: u8[3] = [0xFF, 0x01, 0x02];
        var cur: i64 = 0;
        let _, ok_lim = gosling::parse_limits(bad_limits[..], cur);
        sub.assert_false(ok_lim, "bad limits rejected");
        sub.assert_eq(cur, 0, "cursor rolled back by defer to 0");

        let bad_expr: u8[3] = [0x41, 0x2A, 0x00];
        var cur2: i64 = 0;
        let _, _, ok_expr = gosling::evaluate_constant_expr(bad_expr[..], cur2);
        sub.assert_false(ok_expr, "bad expr rejected");
        sub.assert_eq(cur2, 0, "cursor rolled back by defer to 0");
    };
}

fn test_end_to_end_add_function(t: lit::T&) {
    t.run("Instantiate and Invoke add(i32, i32) -> i32") { sub =>
        let raw_wasm: u8[..64] = [
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
            0x01, 0x07, 0x01, 0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F,
            0x03, 0x02, 0x01, 0x00,
            0x07, 0x07, 0x01, 0x03, 'a', 'd', 'd', 0x00, 0x00,
            0x0A, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x0B,
        ];

        var mod = gosling::Module { .. };
        let parse_err = gosling::parse_module(mod, raw_wasm[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");
        sub.assert_eq(mod.funcs.len, 1, "1 function parsed");
        sub.assert_eq(mod.exports.len, 1, "1 export parsed");

        var inst = gosling::Instance { .. };
        let inst_err = gosling::instantiate(inst, mod);
        sub.assert_eq(inst_err, gosling::TrapCode.None, "instantiation succeeds");

        let args: gosling::Val[2] = [gosling::val_i32(15), gosling::val_i32(27)];
        let results, call_err = gosling::call(inst, mod, "add", args[..]);
        sub.assert_eq(call_err, gosling::TrapCode.None, "call add(15, 27) succeeds");
        sub.assert_eq(results.len, 1, "1 result returned");
        sub.assert_eq(gosling::as_i32(results[0]), 42, "15 + 27 = 42");

        let args2: gosling::Val[2] = [gosling::val_i32(-100), gosling::val_i32(45)];
        let results2, call_err2 = gosling::call(inst, mod, "add", args2[..]);
        sub.assert_eq(call_err2, gosling::TrapCode.None, "call add(-100, 45) succeeds");
        sub.assert_eq(gosling::as_i32(results2[0]), -55, "-100 + 45 = -55");

        sub.assert_eq(inst.vs.top, 0, "operand stack clean after successful call");

        let bad_args: gosling::Val[2] = [gosling::val_i32(1), gosling::val_i32(2)];
        let _, bad_err = gosling::call(inst, mod, "nonexistent", bad_args[..]);
        sub.assert_eq(bad_err, gosling::TrapCode.InvalidFunctionIndex, "missing export trapped");
        sub.assert_eq(inst.vs.top, 0, "operand stack preserved at 0 by defer on error");
    };
}

fn test_data_segment_initialization(t: lit::T&) {
    t.run("Active Data Segment Initialized into Memory") { sub =>
        let raw_wasm: u8[..64] = [
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
            0x05, 0x03, 0x01, 0x00, 0x01,
            0x07, 0x07, 0x01, 0x03, 'm', 'e', 'm', 0x02, 0x00,
            0x0B, 0x0B, 0x01, 0x00, 0x41, 0x10, 0x0B, 0x05, 'G', 'o', 'o', 's', 'e',
        ];

        var mod = gosling::Module { .. };
        let parse_err = gosling::parse_module(mod, raw_wasm[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module with data segment parses");
        sub.assert_eq(mod.data_segments.len, 1, "1 data segment parsed");

        var inst = gosling::Instance { .. };
        let inst_err = gosling::instantiate(inst, mod);
        sub.assert_eq(inst_err, gosling::TrapCode.None, "instantiation succeeds");

        let slice, ok_mem = gosling::get_memory_slice(inst, 16, 5);
        sub.assert_true(ok_mem, "read memory slice succeeds");
        sub.assert_eq(slice, "Goose", "data segment initialized string at offset 16");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling WebAssembly Binary & Instantiation Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Binary Header & Version Validation", test_binary_header_validation);
    lit::run_case(runner, "2. End-to-End Function Execution (add)", test_end_to_end_add_function);
    lit::run_case(runner, "3. Data Segment Memory Initialization", test_data_segment_initialization);
    let ok = lit::finish(runner);
    assert(ok);
}
