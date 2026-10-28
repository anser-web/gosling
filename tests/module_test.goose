// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Verification suite for WebAssembly Binary Decoding & Module Instantiation (wasm/module.goose, wasm/instance.goose).
import std;
import core from "..";
import gosling from "..";

fn test_binary_header_validation(t: core::T&) {
    t.run("Valid Magic and Version") { sub =>
        let valid_hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        let mod, err = gosling::parse_module(valid_hdr[..]);
        sub.assert_eq(err, gosling::WasmError.Ok, "valid header parses ok");
        sub.assert_eq(mod.funcs.len, 0, "no functions");
    };

    t.run("Invalid Magic Rejection") { sub =>
        let bad_magic: u8[8] = [0x00, 0x58, 0x58, 0x58, 0x01, 0x00, 0x00, 0x00];
        let _, err = gosling::parse_module(bad_magic[..]);
        sub.assert_eq(err, gosling::WasmError.InvalidMagic, "bad magic rejected");
    };

    t.run("Invalid Version Rejection") { sub =>
        let bad_ver: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x02, 0x00, 0x00, 0x00];
        let _, err = gosling::parse_module(bad_ver[..]);
        sub.assert_eq(err, gosling::WasmError.InvalidVersion, "version 2 rejected");
    };

    t.run("Limits and Constant Expression Cursor Rollback with Defer") { sub =>
        // Invalid limits byte (0xFF is not 0x00 or 0x01)
        let bad_limits: u8[3] = [0xFF, 0x01, 0x02];
        var cur: i64 = 0;
        let _, ok_lim = gosling::parse_limits(bad_limits[..], cur);
        sub.assert_false(ok_lim, "bad limits rejected");
        sub.assert_eq(cur, 0, "cursor rolled back by defer to 0");

        // Invalid constant expr (0x41 i32.const with bad opcode instead of 0x0B OP_END)
        let bad_expr: u8[3] = [0x41, 0x2A, 0x00];
        var cur2: i64 = 0;
        let _, ok_expr = gosling::evaluate_constant_expr(bad_expr[..], cur2);
        sub.assert_false(ok_expr, "bad expr rejected");
        sub.assert_eq(cur2, 0, "cursor rolled back by defer to 0");
    };
}

fn test_end_to_end_add_function(t: core::T&) {
    t.run("Instantiate and Invoke add(i32, i32) -> i32") { sub =>
        // Construct binary module:
        // Type Section: 1 type (i32, i32) -> (i32)
        // Func Section: 1 func -> type 0
        // Export Section: "add" -> func 0
        // Code Section: local.get 0, local.get 1, i32.add, end
        let raw_wasm: u8[..64] = [
            // Magic & Version
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
            // Type Section: ID=1, len=7, 1 type: func (i32, i32) -> (i32)
            0x01, 0x07, 0x01, 0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F,
            // Function Section: ID=3, len=2, 1 func: type_idx=0
            0x03, 0x02, 0x01, 0x00,
            // Export Section: ID=7, len=7, 1 export: "add", kind=0 (func), idx=0
            0x07, 0x07, 0x01, 0x03, 'a' as u8, 'd' as u8, 'd' as u8, 0x00, 0x00,
            // Code Section: ID=10, len=9, 1 body: len=7, 0 locals, local.get 0, local.get 1, i32.add, end
            0x0A, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x0B,
        ];

        let mod, parse_err = gosling::parse_module(raw_wasm[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");
        sub.assert_eq(mod.funcs.len, 1, "1 function parsed");
        sub.assert_eq(mod.exports.len, 1, "1 export parsed");

        var inst, inst_err = gosling::instantiate(mod);
        sub.assert_eq(inst_err, gosling::TrapCode.None, "instantiation succeeds");

        // Invoke add(15, 27)
        let args: gosling::Val[2] = [gosling::val_i32(15), gosling::val_i32(27)];
        let results, call_err = gosling::call(inst, "add", args[..]);
        sub.assert_eq(call_err, gosling::TrapCode.None, "call add(15, 27) succeeds");
        sub.assert_eq(results.len, 1, "1 result returned");
        sub.assert_eq(gosling::as_i32(results[0]), 42, "15 + 27 = 42");

        // Invoke add(-100, 45)
        let args2: gosling::Val[2] = [gosling::val_i32(-100), gosling::val_i32(45)];
        let results2, call_err2 = gosling::call(inst, "add", args2[..]);
        sub.assert_eq(call_err2, gosling::TrapCode.None, "call add(-100, 45) succeeds");
        sub.assert_eq(gosling::as_i32(results2[0]), -55, "-100 + 45 = -55");

        // Verify stack top is clean (0) after successful calls
        sub.assert_eq(inst.vm.vs.top, 0, "operand stack clean after successful call");

        // Calling a non-existent export triggers trap and preserves operand stack baseline
        let bad_args: gosling::Val[2] = [gosling::val_i32(1), gosling::val_i32(2)];
        let _, bad_err = gosling::call(inst, "nonexistent", bad_args[..]);
        sub.assert_eq(bad_err, gosling::TrapCode.InvalidFunctionIndex, "missing export trapped");
        sub.assert_eq(inst.vm.vs.top, 0, "operand stack preserved at 0 by defer on error");
    };
}

fn test_data_segment_initialization(t: core::T&) {
    t.run("Active Data Segment Initialized into Memory") { sub =>
        // Construct binary module:
        // Memory Section: 1 memory (min=1, max=1)
        // Export Section: "mem" -> memory 0
        // Data Section: active segment at offset 16 with bytes "Goose" (0x47, 0x6F, 0x6F, 0x73, 0x65)
        let raw_wasm: u8[..64] = [
            // Magic & Version
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
            // Memory Section: ID=5, len=3, 1 memory: flags=0 (no max), min=1
            0x05, 0x03, 0x01, 0x00, 0x01,
            // Export Section: ID=7, len=7, 1 export: "mem", kind=2 (mem), idx=0
            0x07, 0x07, 0x01, 0x03, 'm' as u8, 'e' as u8, 'm' as u8, 0x02, 0x00,
            // Data Section: ID=11, len=11, 1 segment: mem=0, i32.const 16, end, len=5, "Goose"
            0x0B, 0x0B, 0x01, 0x00, 0x41, 0x10, 0x0B, 0x05, 'G' as u8, 'o' as u8, 'o' as u8, 's' as u8, 'e' as u8,
        ];

        let mod, parse_err = gosling::parse_module(raw_wasm[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module with data segment parses");
        sub.assert_eq(mod.data_segments.len, 1, "1 data segment parsed");

        var inst, inst_err = gosling::instantiate(mod);
        sub.assert_eq(inst_err, gosling::TrapCode.None, "instantiation succeeds");

        // Read initialized memory bytes at offset 16
        let slice, ok_mem = gosling::get_memory_slice(inst, 16, 5);
        sub.assert_true(ok_mem, "read memory slice succeeds");
        sub.assert_eq(slice, "Goose", "data segment initialized string at offset 16");
    };
}

fn main() {
    var runner = core::new_runner("Gosling WebAssembly Binary & Instantiation Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. Binary Header & Version Validation", test_binary_header_validation);
    core::run_case(runner, "2. End-to-End Function Execution (add)", test_end_to_end_add_function);
    core::run_case(runner, "3. Data Segment Memory Initialization", test_data_segment_initialization);
    let ok = core::finish(runner);
    assert(ok);
}
