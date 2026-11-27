// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Security, W3C WebAssembly 1.0/2.0 conformance, fuel metering, scale, and WASI hardening test suite.
//
// RUN: goose build -o %t.exe %s
// RUN: %t.exe
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_section(out: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    out.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, out);
    out.append(payload);
}

fn append_wasm_header(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);
}

fn test_u64_effective_address_wraparound(t: lit::T&) {
    t.run("i32.load & v128.load Reject 32-bit Base + Offset Wraparound") { sub =>
        // Two exports:
        //   load_wrap(base: i32) -> i32: local.get 0, i32.load align=0 offset=1, end
        //   v128_wrap(base: i32) -> i32: local.get 0, v128.load align=0 offset=1, i8x16.bitmask, end
        //   v128_partial(base: i32) -> (): local.get 0, i32.const 0xFF, i8x16.splat, v128.store align=0 offset=0, end
        var wasm: u8[>..] = [];
        append_wasm_header(wasm);

        // Type section: type 0 = (i32) -> (i32), type 1 = (i32) -> ()
        let types: u8[10] = [0x02, 0x60, 0x01, 0x7F, 0x01, 0x7F, 0x60, 0x01, 0x7F, 0x00];
        append_section(wasm, 1, types[..]);

        // Function section: 3 funcs -> types 0, 0, 1
        let funcs: u8[4] = [0x03, 0x00, 0x00, 0x01];
        append_section(wasm, 3, funcs[..]);

        // Memory section: 1 memory min=1 max=1
        let mem: u8[4] = [0x01, 0x01, 0x01, 0x01];
        append_section(wasm, 5, mem[..]);

        // Export section: "lw"->0, "vw"->1, "vs"->2
        let exps: u8[16] = [
            0x03,
            0x02, 'l', 'w', 0x00, 0x00,
            0x02, 'v', 'w', 0x00, 0x01,
            0x02, 'v', 's', 0x00, 0x02,
        ];
        append_section(wasm, 7, exps[..]);

        // Code section
        var code: u8[>..] = [];
        code.push(0x03);
        // body 0: 0 locals, local.get 0, i32.load align=0 offset=1, end
        let b0: u8[8] = [0x07, 0x00, 0x20, 0x00, 0x28, 0x00, 0x01, 0x0B];
        code.append(b0[..]);
        // body 1: 0 locals, local.get 0, v128.load align=0 offset=1, i8x16.bitmask, end
        let b1: u8[11] = [0x0A, 0x00, 0x20, 0x00, 0xFD, 0x00, 0x00, 0x01, 0xFD, 0x64, 0x0B];
        code.append(b1[..]);
        // body 2: 0 locals, local.get 0, i32.const -1 (0x7F), i8x16.splat, v128.store align=0 offset=0, end
        let b2: u8[13] = [0x0C, 0x00, 0x20, 0x00, 0x41, 0x7F, 0xFD, 0x0F, 0xFD, 0x0B, 0x00, 0x00, 0x0B];
        code.append(b2[..]);
        append_section(wasm, 10, code[..]);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "module parses");
        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "module instantiates");

        // base = 0xFFFFFFFF (-1), offset = 1 -> effective u64 address 0x100000000 (must trap, NOT wrap to 0!)
        let wrap_arg: gosling::Val[1] = [gosling::val_u32(0xFFFFFFFF)];
        let _, tr_lw = gosling::call(inst, mod, "lw", wrap_arg[..]);
        sub.assert_eq(tr_lw, gosling::TrapCode.MemoryOutOfBounds, "i32.load 0xFFFFFFFF+1 traps OOB");

        let _, tr_vw = gosling::call(inst, mod, "vw", wrap_arg[..]);
        sub.assert_eq(tr_vw, gosling::TrapCode.MemoryOutOfBounds, "v128.load 0xFFFFFFFF+1 traps OOB");

        // v128.store at 65528 (only 8 bytes remain in 65536-byte memory) must trap atomically with no partial write
        let partial_arg: gosling::Val[1] = [gosling::val_u32(65528)];
        let _, tr_vs = gosling::call(inst, mod, "vs", partial_arg[..]);
        sub.assert_eq(tr_vs, gosling::TrapCode.MemoryOutOfBounds, "v128.store crossing end traps OOB");
        let b_check, _ = gosling::load_u8(inst.mem, 65528);
        sub.assert_eq(b_check, 0 as u8, "v128.store trap did not partially write lower 8 bytes");
    };
}

fn test_fuel_metering_and_recovery(t: lit::T&) {
    t.run("Infinite Loop Traps OutOfFuel and Recovers Cleanly") { sub =>
        var wasm: u8[>..] = [];
        append_wasm_header(wasm);

        // Type 0: () -> (), Type 1: (i32, i32) -> (i32)
        let types: u8[10] = [0x02, 0x60, 0x00, 0x00, 0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F];
        append_section(wasm, 1, types[..]);
        let funcs: u8[3] = [0x02, 0x00, 0x01];
        append_section(wasm, 3, funcs[..]);
        let exps: u8[14] = [
            0x02,
            0x04, 's', 'p', 'i', 'n', 0x00, 0x00,
            0x03, 'a', 'd', 'd', 0x00, 0x01,
        ];
        append_section(wasm, 7, exps[..]);

        var code: u8[>..] = [];
        code.push(0x02);
        // spin: 0 locals, loop (empty), br 0, end, end
        let spin_b: u8[8] = [0x07, 0x00, 0x03, 0x40, 0x0C, 0x00, 0x0B, 0x0B];
        code.append(spin_b[..]);
        // add: 0 locals, local.get 0, local.get 1, i32.add, end
        let add_b: u8[8] = [0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x0B];
        code.append(add_b[..]);
        append_section(wasm, 10, code[..]);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "parses");

        var limits = gosling::SandboxLimits { initial_fuel: 500, enable_fuel: true, .. };
        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod, limits), gosling::TrapCode.None, "instantiates");

        let no_args: gosling::Val[..1] = [];
        let _, tr_spin = gosling::call(inst, mod, "spin", no_args[..]);
        sub.assert_eq(tr_spin, gosling::TrapCode.OutOfFuel, "infinite loop traps OutOfFuel");
        sub.assert_eq(gosling::remaining_fuel(inst), 0 as u64, "fuel exhausted to 0");
        sub.assert_eq(inst.call_stack.top, 0, "call stack unwound");
        sub.assert_eq(inst.cs.top, 0, "control stack unwound");
        sub.assert_eq(inst.vs.top, 0, "value stack unwound");

        // Refuel and run a normal function on the same instance
        gosling::set_fuel(inst, 1000);
        let add_args: gosling::Val[2] = [gosling::val_i32(19), gosling::val_i32(23)];
        let res, tr_add = gosling::call(inst, mod, "add", add_args[..]);
        sub.assert_eq(tr_add, gosling::TrapCode.None, "subsequent call succeeds after refuel");
        sub.assert_eq(gosling::as_i32(res[0]), 42, "19 + 23 = 42");
    };
}

fn test_signed_div_rem_trunc_toward_zero(t: lit::T&) {
    t.run("i32 & i64 rem_s and div_s Truncate Toward Zero (Not Euclidean)") { sub =>
        var inst = gosling::Instance { .. };
        gosling::init_value_stack(inst.vs);

        // -7 rem_s 3 == -1 (Euclidean would wrongly give +2!)
        let _ = gosling::push(inst.vs, gosling::val_i32(-7));
        let _ = gosling::push(inst.vs, gosling::val_i32(3));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_I32_REM_S), gosling::TrapCode.None, "i32.rem_s");
        let r1, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(r1), -1, "-7 rem_s 3 == -1");

        // 7 rem_s -3 == 1
        let _ = gosling::push(inst.vs, gosling::val_i32(7));
        let _ = gosling::push(inst.vs, gosling::val_i32(-3));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_REM_S);
        let r2, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(r2), 1, "7 rem_s -3 == 1");

        // -7 rem_s -3 == -1
        let _ = gosling::push(inst.vs, gosling::val_i32(-7));
        let _ = gosling::push(inst.vs, gosling::val_i32(-3));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_REM_S);
        let r3, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(r3), -1, "-7 rem_s -3 == -1");

        // INT32_MIN rem_s -1 == 0
        let _ = gosling::push(inst.vs, gosling::val_i32(-2147483647 - 1));
        let _ = gosling::push(inst.vs, gosling::val_i32(-1));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_I32_REM_S), gosling::TrapCode.None, "INT32_MIN rem_s -1");
        let r4, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(r4), 0, "INT32_MIN rem_s -1 == 0");

        // -7 div_s 3 == -2
        let _ = gosling::push(inst.vs, gosling::val_i32(-7));
        let _ = gosling::push(inst.vs, gosling::val_i32(3));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_DIV_S);
        let q1, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(q1), -2, "-7 div_s 3 == -2");

        // i64: -7 rem_s 3 == -1, INT64_MIN div_s -1 traps, INT64_MIN rem_s -1 == 0
        let _ = gosling::push(inst.vs, gosling::val_i64(-7));
        let _ = gosling::push(inst.vs, gosling::val_i64(3));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I64_REM_S);
        let r64, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i64(r64), -1, "i64 -7 rem_s 3 == -1");

        let _ = gosling::push(inst.vs, gosling::val_i64(-9223372036854775807 - 1));
        let _ = gosling::push(inst.vs, gosling::val_i64(-1));
        sub.assert_eq(
            gosling::execute_numeric_op(inst, gosling::OP_I64_DIV_S),
            gosling::TrapCode.IntegerOverflow,
            "INT64_MIN div_s -1 traps overflow",
        );

        let _ = gosling::push(inst.vs, gosling::val_i64(-9223372036854775807 - 1));
        let _ = gosling::push(inst.vs, gosling::val_i64(-1));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_I64_REM_S), gosling::TrapCode.None, "INT64_MIN rem_s -1");
        let r64_min, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i64(r64_min), 0, "INT64_MIN rem_s -1 == 0");
    };
}

fn test_ieee754_floats_and_truncations(t: lit::T&) {
    t.run("f32/f64 Arithmetic, NaN Propagation, Signed Zero, Trapping & Sat Trunc") { sub =>
        var inst = gosling::Instance { .. };
        gosling::init_value_stack(inst.vs);

        // f32.add: 1.5 + 2.25 = 3.75
        let _ = gosling::push(inst.vs, gosling::val_f32(1.5));
        let _ = gosling::push(inst.vs, gosling::val_f32(2.25));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_F32_ADD), gosling::TrapCode.None, "f32.add");
        let v_add, _ = gosling::pop(inst.vs);
        sub.assert_true(gosling::as_f32(v_add) == 3.75, "1.5 + 2.25 == 3.75");

        // f64.sqrt(9.0) == 3.0
        let _ = gosling::push(inst.vs, gosling::val_f64(9.0));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_F64_SQRT), gosling::TrapCode.None, "f64.sqrt");
        let v_sqrt, _ = gosling::pop(inst.vs);
        sub.assert_true(gosling::as_f64(v_sqrt) == 3.0, "sqrt(9.0) == 3.0");

        // f64.min(-0.0, +0.0) must preserve -0.0 sign bit (0x8000000000000000)
        let neg_zero = gosling::Val { kind: gosling::ValType.F64, bits: 0x8000000000000000 };
        let pos_zero = gosling::Val { kind: gosling::ValType.F64, bits: 0 };
        let _ = gosling::push(inst.vs, neg_zero);
        let _ = gosling::push(inst.vs, pos_zero);
        let _ = gosling::execute_numeric_op(inst, gosling::OP_F64_MIN);
        let v_min0, _ = gosling::pop(inst.vs);
        sub.assert_eq(v_min0.bits, 0x8000000000000000 as u64, "f64.min(-0.0, +0.0) == -0.0");

        // f64.max(-0.0, +0.0) == +0.0
        let _ = gosling::push(inst.vs, neg_zero);
        let _ = gosling::push(inst.vs, pos_zero);
        let _ = gosling::execute_numeric_op(inst, gosling::OP_F64_MAX);
        let v_max0, _ = gosling::pop(inst.vs);
        sub.assert_eq(v_max0.bits, 0 as u64, "f64.max(-0.0, +0.0) == +0.0");

        // f32.min(NaN, 1.0) must propagate NaN (not return 1.0 like C fminf!)
        let f32_nan = gosling::Val { kind: gosling::ValType.F32, bits: 0x7FC00000 };
        let _ = gosling::push(inst.vs, f32_nan);
        let _ = gosling::push(inst.vs, gosling::val_f32(1.0));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_F32_MIN);
        let v_nan_min, _ = gosling::pop(inst.vs);
        let _ = gosling::push(inst.vs, v_nan_min);
        let _ = gosling::push(inst.vs, v_nan_min);
        let _ = gosling::execute_numeric_op(inst, gosling::OP_F32_NE);
        let is_nan, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(is_nan), 1, "f32.min(NaN, 1.0) propagates NaN");

        // Trapping i32.trunc_f32_s: NaN -> InvalidConversionToInteger, 2^31 -> IntegerOverflow, -2^31 -> INT32_MIN
        let _ = gosling::push(inst.vs, f32_nan);
        sub.assert_eq(
            gosling::execute_numeric_op(inst, gosling::OP_I32_TRUNC_F32_S),
            gosling::TrapCode.InvalidConversionToInteger,
            "trunc(NaN) traps InvalidConversionToInteger",
        );

        let _ = gosling::push(inst.vs, gosling::val_f32(2147483648.0));
        sub.assert_eq(
            gosling::execute_numeric_op(inst, gosling::OP_I32_TRUNC_F32_S),
            gosling::TrapCode.IntegerOverflow,
            "trunc(2147483648.0f) traps IntegerOverflow",
        );

        let _ = gosling::push(inst.vs, gosling::val_f32(-2147483648.0));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_I32_TRUNC_F32_S), gosling::TrapCode.None, "trunc(-2^31)");
        let v_min32, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(v_min32), -2147483647 - 1, "trunc(-2147483648.0f) == INT32_MIN");

        // Exact saturating boundaries (2^31, 2^32, 2^63, 2^64, NaN)
        sub.assert_eq(gosling::native_trunc_sat_f32_s(2147483648.0), 2147483647, "sat f32_s(2^31) == INT32_MAX");
        sub.assert_eq(gosling::native_trunc_sat_f32_u(4294967296.0), 0xFFFFFFFF as u32, "sat f32_u(2^32) == UINT32_MAX");
        sub.assert_eq(gosling::native_trunc_sat_f64_s64(9223372036854775808.0), 9223372036854775807, "sat f64_s64(2^63)");
        sub.assert_eq(
            gosling::native_trunc_sat_f64_u64(18446744073709551616.0),
            0xFFFFFFFFFFFFFFFF as u64,
            "sat f64_u64(2^64)",
        );
        sub.assert_eq(gosling::native_trunc_sat_f32_s(gosling::as_f32(f32_nan)), 0, "sat f32_s(NaN) == 0");

        // Unknown opcode trapped (never silent NOP)
        sub.assert_eq(
            gosling::execute_numeric_op(inst, 0xFE),
            gosling::TrapCode.UnsupportedOpcode,
            "unknown opcode returns UnsupportedOpcode",
        );
    };
}

fn test_validation_and_wasm2_features(t: lit::T&) {
    t.run("Validator Rejects Unknown Opcodes, Bad Section Order, Duplicate Exports") { sub =>
        // 1. Unknown opcode 0xFE in code section -> ValidationFailed
        var bad_op: u8[>..] = [];
        append_wasm_header(bad_op);
        let t_sec: u8[4] = [0x01, 0x60, 0x00, 0x00];
        let f_sec: u8[2] = [0x01, 0x00];
        let c_sec: u8[5] = [0x01, 0x03, 0x00, 0xFE, 0x0B];
        append_section(bad_op, 1, t_sec[..]);
        append_section(bad_op, 3, f_sec[..]);
        append_section(bad_op, 10, c_sec[..]);

        var mod1 = gosling::Module { .. };
        sub.assert_eq(
            gosling::parse_module(mod1, bad_op[..]),
            gosling::WasmError.ValidationFailed,
            "unknown opcode 0xFE rejected at parse time",
        );

        // 2. Out-of-order sections (Memory 5 before Type 1) -> InvalidSectionOrder
        var bad_ord: u8[>..] = [];
        append_wasm_header(bad_ord);
        let m_sec: u8[3] = [0x01, 0x00, 0x01];
        append_section(bad_ord, 5, m_sec[..]);
        append_section(bad_ord, 1, t_sec[..]);
        var mod2 = gosling::Module { .. };
        sub.assert_eq(
            gosling::parse_module(mod2, bad_ord[..]),
            gosling::WasmError.InvalidSectionOrder,
            "out-of-order sections rejected",
        );

        // 3. Duplicate export names -> DuplicateExport
        var dup_exp: u8[>..] = [];
        append_wasm_header(dup_exp);
        append_section(dup_exp, 1, t_sec[..]);
        append_section(dup_exp, 3, f_sec[..]);
        let exps: u8[9] = [0x02, 0x01, 'f', 0x00, 0x00, 0x01, 'f', 0x00, 0x00];
        append_section(dup_exp, 7, exps[..]);
        let c_ok: u8[4] = [0x01, 0x02, 0x00, 0x0B];
        append_section(dup_exp, 10, c_ok[..]);
        var mod3 = gosling::Module { .. };
        sub.assert_eq(
            gosling::parse_module(mod3, dup_exp[..]),
            gosling::WasmError.DuplicateExport,
            "duplicate export name rejected",
        );
    };

    t.run("Multi-Value Block, If/Else Jump Table, Select Typed, Ref & Table Ops") { sub =>
        // Type 0: () -> (i32, i32)
        // Type 1: (i32) -> (i32)
        var wasm: u8[>..] = [];
        append_wasm_header(wasm);
        let types: u8[11] = [0x02, 0x60, 0x00, 0x02, 0x7F, 0x7F, 0x60, 0x01, 0x7F, 0x01, 0x7F];
        append_section(wasm, 1, types[..]);
        let funcs: u8[4] = [0x03, 0x00, 0x01, 0x01];
        append_section(wasm, 3, funcs[..]);
        // Table 0: funcref min=2 max=4
        let tbl: u8[5] = [0x01, 0x70, 0x01, 0x02, 0x04];
        append_section(wasm, 4, tbl[..]);
        let exps: u8[16] = [
            0x03,
            0x02, 'm', 'v', 0x00, 0x00,
            0x02, 'i', 'f', 0x00, 0x01,
            0x02, 'r', 'f', 0x00, 0x02,
        ];
        append_section(wasm, 7, exps[..]);

        var code: u8[>..] = [];
        code.push(0x03);
        // mv(): block (type 0: () -> (i32, i32)), i32.const 10, i32.const 20, br 0, end, end
        let b0_full: u8[12] = [0x0B, 0x00, 0x02, 0x00, 0x41, 0x0A, 0x41, 0x14, 0x0C, 0x00, 0x0B, 0x0B];
        code.append(b0_full[..]);
        // if(x): local.get 0, if (i32) i32.const 7 else i32.const 9 end, end
        let b1_full: u8[13] = [0x0C, 0x00, 0x20, 0x00, 0x04, 0x7F, 0x41, 0x07, 0x05, 0x41, 0x09, 0x0B, 0x0B];
        code.append(b1_full[..]);
        // rf(x): table.set 0[0] = ref.null funcref; table.set 0[1] = ref.func 1;
        //        local.get 0, table.get 0, ref.is_null, end
        let b2_full: u8[20] = [
            0x13, 0x00,
            0x41, 0x00, 0xD0, 0x70, 0x26, 0x00,
            0x41, 0x01, 0xD2, 0x01, 0x26, 0x00,
            0x20, 0x00, 0x25, 0x00, 0xD1, 0x0B,
        ];
        code.append(b2_full[..]);
        append_section(wasm, 10, code[..]);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "wasm2 module parses");
        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "wasm2 module instantiates");

        let no_args: gosling::Val[..1] = [];
        let mv_res, tr_mv = gosling::call(inst, mod, "mv", no_args[..]);
        sub.assert_eq(tr_mv, gosling::TrapCode.None, "multi-value block succeeds");
        sub.assert_eq(mv_res.len, 2, "returns 2 values");
        sub.assert_eq(gosling::as_i32(mv_res[0]), 10, "first value == 10");
        sub.assert_eq(gosling::as_i32(mv_res[1]), 20, "second value == 20");

        let a1: gosling::Val[1] = [gosling::val_i32(1)];
        let r_then, tr_then = gosling::call(inst, mod, "if", a1[..]);
        sub.assert_eq(tr_then, gosling::TrapCode.None, "if(1)");
        sub.assert_eq(gosling::as_i32(r_then[0]), 7, "if(1) == 7");

        let a0: gosling::Val[1] = [gosling::val_i32(0)];
        let r_else, tr_else = gosling::call(inst, mod, "if", a0[..]);
        sub.assert_eq(tr_else, gosling::TrapCode.None, "if(0)");
        sub.assert_eq(gosling::as_i32(r_else[0]), 9, "if(0) == 9");

        let r_null, tr_n0 = gosling::call(inst, mod, "rf", a0[..]);
        sub.assert_eq(tr_n0, gosling::TrapCode.None, "ref.is_null on table[0]");
        sub.assert_eq(gosling::as_i32(r_null[0]), 1, "table[0] holds ref.null");

        let r_nonnull, tr_n1 = gosling::call(inst, mod, "rf", a1[..]);
        sub.assert_eq(tr_n1, gosling::TrapCode.None, "ref.is_null on table[1]");
        sub.assert_eq(gosling::as_i32(r_nonnull[0]), 0, "table[1] holds ref.func 1");
    };
}

fn test_scale_and_fail_closed_limits(t: lit::T&) {
    t.run("200 Functions and 32-Page (2 MiB) Memory Growth Succeed") { sub =>
        var wasm: u8[>..] = [];
        append_wasm_header(wasm);

        // Type 0: () -> (i32)
        let types: u8[5] = [0x01, 0x60, 0x00, 0x01, 0x7F];
        append_section(wasm, 1, types[..]);

        // 200 functions, all type 0
        var fsec: u8[>..] = [];
        gosling::encode_u32_leb(200, fsec);
        for _ in 200 { fsec.push(0x00); }
        append_section(wasm, 3, fsec[..]);

        // Memory: min=1, max=64
        let mem: u8[4] = [0x01, 0x01, 0x01, 0x40];
        append_section(wasm, 5, mem[..]);

        // Export "f199" -> func 199
        var esec: u8[>..] = [];
        esec.push(0x01);
        esec.push(0x04);
        esec.append("f199");
        esec.push(0x00);
        gosling::encode_u32_leb(199, esec);
        append_section(wasm, 7, esec[..]);

        // Code section: func i returns i
        var csec: u8[>..] = [];
        gosling::encode_u32_leb(200, csec);
        for i in 200 {
            var body: u8[..16] = [];
            body.push(0x00); // 0 locals
            body.push(0x41); // i32.const
            gosling::encode_i32_leb(i as! i32, body);
            body.push(0x0B); // end
            gosling::encode_u32_leb(body.len as! u32, csec);
            csec.append(body[..]);
        }
        append_section(wasm, 10, csec[..]);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "200-fn module parses");
        sub.assert_eq(mod.funcs.len, 200, "200 functions decoded");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "200-fn module instantiates");

        let no_args: gosling::Val[..1] = [];
        let res, tr = gosling::call(inst, mod, "f199", no_args[..]);
        sub.assert_eq(tr, gosling::TrapCode.None, "call f199 succeeds");
        sub.assert_eq(gosling::as_i32(res[0]), 199, "f199 returns 199");

        // Grow memory from 1 page to 32 pages (2 MiB)
        let prev = gosling::memory_grow(inst.mem, 31);
        sub.assert_eq(prev, 1, "memory_grow(31) returns previous 1 page");
        sub.assert_eq(inst.mem.pages, 32 as u32, "memory is now 32 pages (2 MiB)");
        sub.assert_eq(gosling::store_u8(inst.mem, 2000000, 0x5A as u8), gosling::TrapCode.None, "write at 2MB");
        let b2m, tr2m = gosling::load_u8(inst.mem, 2000000);
        sub.assert_eq(tr2m, gosling::TrapCode.None, "read at 2MB");
        sub.assert_eq(b2m, 0x5A as u8, "2MB byte preserved");
    };

    t.run("Memory Min Pages Exceeding SandboxLimits Fails Closed") { sub =>
        var wasm: u8[>..] = [];
        append_wasm_header(wasm);
        let mem: u8[3] = [0x01, 0x00, 0x0A]; // min=10 pages
        append_section(wasm, 5, mem[..]);

        var tight = gosling::SandboxLimits { max_memory_pages: 4, .. };
        var mod_fail = gosling::Module { .. };
        sub.assert_eq(
            gosling::parse_module(mod_fail, wasm[..], tight),
            gosling::WasmError.MemoryLimitExceeded,
            "parse_module rejects min_pages > max_memory_pages",
        );

        var mod_ok = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod_ok, wasm[..]), gosling::WasmError.Ok, "parses under default 256 limit");
        var inst = gosling::Instance { .. };
        sub.assert_eq(
            gosling::instantiate(inst, mod_ok, tight),
            gosling::TrapCode.MemoryOutOfBounds,
            "instantiate with tighter limit fails closed",
        );
    };
}

fn test_wasi_hardening_and_args_env(t: lit::T&) {
    t.run("OS CSPRNG and Stateful Deterministic RNG") { sub =>
        var ctx = gosling::new_wasi_context(true);
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");

        sub.assert_eq(gosling::wasi_random_get(ctx, mem, 0, 32), gosling::WASI_ERRNO_SUCCESS, "os random #1");
        sub.assert_eq(gosling::wasi_random_get(ctx, mem, 32, 32), gosling::WASI_ERRNO_SUCCESS, "os random #2");
        var diff = false;
        for i in 32 {
            let a, _ = gosling::load_u8(mem, i as u64);
            let b, _ = gosling::load_u8(mem, (32 + i) as u64);
            if a != b { diff = true; }
        }
        sub.assert_true(diff, "two OS CSPRNG calls produce distinct 32-byte blocks");

        // Deterministic RNG mode advances state and is reproducible
        var det1 = gosling::new_wasi_context(true);
        gosling::wasi_set_deterministic_rng(det1, 0xCAFEBABE);
        sub.assert_eq(gosling::wasi_random_get(det1, mem, 100, 16), gosling::WASI_ERRNO_SUCCESS, "det #1");
        sub.assert_eq(gosling::wasi_random_get(det1, mem, 116, 16), gosling::WASI_ERRNO_SUCCESS, "det #2");

        var det_diff = false;
        for i in 16 {
            let a, _ = gosling::load_u8(mem, (100 + i) as u64);
            let b, _ = gosling::load_u8(mem, (116 + i) as u64);
            if a != b { det_diff = true; }
        }
        sub.assert_true(det_diff, "deterministic RNG advances state across calls");

        var det2 = gosling::new_wasi_context(true);
        gosling::wasi_set_deterministic_rng(det2, 0xCAFEBABE);
        sub.assert_eq(gosling::wasi_random_get(det2, mem, 200, 16), gosling::WASI_ERRNO_SUCCESS, "det replay");
        for i in 16 {
            let a, _ = gosling::load_u8(mem, (100 + i) as u64);
            let b, _ = gosling::load_u8(mem, (200 + i) as u64);
            sub.assert_eq(a, b, "same seed reproduces exact byte stream");
        }
    };

    t.run("args_get and environ_get Real Serialization") { sub =>
        var ctx = gosling::new_wasi_context(true);
        sub.assert_true(gosling::wasi_add_arg(ctx, "qjs"), "add arg 0");
        sub.assert_true(gosling::wasi_add_arg(ctx, "--sandbox"), "add arg 1");
        sub.assert_true(gosling::wasi_add_env(ctx, "MODE=agent"), "add env 0");

        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init memory");

        sub.assert_eq(gosling::wasi_args_sizes_get(ctx, mem, 0, 4), gosling::WASI_ERRNO_SUCCESS, "args_sizes_get");
        let argc, _ = gosling::load_u32_le(mem, 0);
        let abuf_sz, _ = gosling::load_u32_le(mem, 4);
        sub.assert_eq(argc, 2 as u32, "argc == 2");
        sub.assert_eq(abuf_sz, 14 as u32, "argv_buf_size == len('qjs\\0--sandbox\\0') == 14");

        sub.assert_eq(gosling::wasi_args_get(ctx, mem, 100, 200), gosling::WASI_ERRNO_SUCCESS, "args_get");
        let p0, _ = gosling::load_u32_le(mem, 100);
        let p1, _ = gosling::load_u32_le(mem, 104);
        sub.assert_eq(p0, 200 as u32, "argv[0] points to 200");
        sub.assert_eq(p1, 204 as u32, "argv[1] points to 204");
        sub.assert_eq(mem.bytes[200..203], "qjs", "argv[0] string matches");
        sub.assert_eq(mem.bytes[203], 0 as u8, "argv[0] null terminated");
        sub.assert_eq(mem.bytes[204..213], "--sandbox", "argv[1] string matches");
        sub.assert_eq(mem.bytes[213], 0 as u8, "argv[1] null terminated");

        sub.assert_eq(gosling::wasi_environ_sizes_get(ctx, mem, 16, 20), gosling::WASI_ERRNO_SUCCESS, "env_sizes");
        let envc, _ = gosling::load_u32_le(mem, 16);
        let ebuf_sz, _ = gosling::load_u32_le(mem, 20);
        sub.assert_eq(envc, 1 as u32, "environ_count == 1");
        sub.assert_eq(ebuf_sz, 11 as u32, "environ_buf_size == 11");

        sub.assert_eq(gosling::wasi_environ_get(ctx, mem, 300, 400), gosling::WASI_ERRNO_SUCCESS, "environ_get");
        let ep0, _ = gosling::load_u32_le(mem, 300);
        sub.assert_eq(ep0, 400 as u32, "environ[0] points to 400");
        sub.assert_eq(mem.bytes[400..410], "MODE=agent", "environ[0] string matches");
        sub.assert_eq(mem.bytes[410], 0 as u8, "environ[0] null terminated");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling Sandbox Security & W3C Spec Conformance Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. 64-bit Effective Address Wraparound Guard", test_u64_effective_address_wraparound);
    lit::run_case(runner, "2. Execution Fuel Metering & Clean Recovery", test_fuel_metering_and_recovery);
    lit::run_case(runner, "3. Truncated-Toward-Zero Signed Div/Rem", test_signed_div_rem_trunc_toward_zero);
    lit::run_case(runner, "4. IEEE-754 Floats, NaN, Signed Zero & Truncations", test_ieee754_floats_and_truncations);
    lit::run_case(runner, "5. Bytecode Validator & Wasm 2.0 Features", test_validation_and_wasm2_features);
    lit::run_case(runner, "6. Resizable Scale (200 Fns, 2 MiB) & Fail-Closed Limits", test_scale_and_fail_closed_limits);
    lit::run_case(runner, "7. WASI CSPRNG, Args/Env & Hardening", test_wasi_hardening_and_args_env);
    let ok = lit::finish(runner);
    assert(ok);
}
