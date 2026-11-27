// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Verification suite for WebAssembly Interpreter Engine & Instruction Execution (wasm/interp.goose).
//
// RUN: goose build -o %t.exe %s
// RUN: %t.exe
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn add_test_type(
    mod:     gosling::Module&,
    params:  const gosling::ValType[:],
    results: const gosling::ValType[:],
) -> u32 {
    let p_start = mod.type_vals.len as! u32;
    for i in params.len { mod.type_vals.push(params[i]); }
    let r_start = mod.type_vals.len as! u32;
    for i in results.len { mod.type_vals.push(results[i]); }
    let idx = mod.types.len as! u32;
    mod.types.push(gosling::FuncType {
        param_start:  p_start,
        param_len:    params.len as! u16,
        result_start: r_start,
        result_len:   results.len as! u16,
    });
    return idx;
}

fn add_test_func(mod: gosling::Module&, type_idx: u32, code: const u8[:]) {
    let off = mod.raw_wasm.len as! u32;
    mod.raw_wasm.append(code);
    mod.funcs.push(gosling::FunctionBody {
        type_idx: type_idx,
        code_off: off,
        code_len: code.len as! u32,
        ..
    });
}

fn add_test_data(mod: gosling::Module&, payload: const u8[:], is_passive: bool) {
    let off = mod.raw_wasm.len as! u32;
    mod.raw_wasm.append(payload);
    mod.data_segments.push(gosling::DataSegment {
        mem_idx:    0,
        offset:     0,
        data_off:   off,
        data_len:   payload.len as! u32,
        is_passive: is_passive,
        ..
    });
}

fn test_value_and_control_stacks(t: lit::T&) {
    t.run("Value Stack Operations") { sub =>
        var vs = gosling::ValueStack { .. };
        gosling::init_value_stack(vs);
        sub.assert_eq(vs.top, 0, "initial top is 0");

        let t_push1 = gosling::push(vs, gosling::val_i32(42));
        sub.assert_eq(t_push1, gosling::TrapCode.None, "push 42 succeeds");
        sub.assert_eq(vs.top, 1, "top is 1");

        let t_push2 = gosling::push(vs, gosling::val_i64(1000));
        sub.assert_eq(t_push2, gosling::TrapCode.None, "push 1000 succeeds");
        sub.assert_eq(vs.top, 2, "top is 2");

        let pk, t_pk = gosling::peek(vs);
        sub.assert_eq(t_pk, gosling::TrapCode.None, "peek succeeds");
        sub.assert_eq(gosling::as_i64(pk), 1000, "peeked value is 1000");
        sub.assert_eq(vs.top, 2, "peek did not decrement top");

        let v2, t_pop2 = gosling::pop(vs);
        sub.assert_eq(t_pop2, gosling::TrapCode.None, "pop 1 succeeds");
        sub.assert_eq(gosling::as_i64(v2), 1000, "popped value is 1000");

        let v1, t_pop1 = gosling::pop(vs);
        sub.assert_eq(t_pop1, gosling::TrapCode.None, "pop 2 succeeds");
        sub.assert_eq(gosling::as_i32(v1), 42, "popped value is 42");

        let _, t_underflow = gosling::pop(vs);
        sub.assert_eq(t_underflow, gosling::TrapCode.ValueStackUnderflow, "pop on empty stack underflows");
    };

    t.run("Control Stack Operations") { sub =>
        var cs = gosling::ControlStack { .. };
        gosling::init_control_stack(cs);
        sub.assert_eq(cs.top, 0, "initial cs top is 0");

        let frame1 = gosling::ControlFrame {
            is_loop:            false,
            start_ip:           0,
            end_ip:             10,
            else_ip:            -1,
            value_stack_height: 0,
            params_arity:       0,
            arity:              1,
        };

        let t_p = gosling::push(cs, frame1);
        sub.assert_eq(t_p, gosling::TrapCode.None, "push control frame succeeds");
        sub.assert_eq(cs.top, 1, "top is 1");

        let peeked, t_peek = gosling::peek(cs, 0);
        sub.assert_eq(t_peek, gosling::TrapCode.None, "peek label 0 succeeds");
        sub.assert_eq(peeked.end_ip, 10, "frame end_ip matches");

        let _, t_oob_peek = gosling::peek(cs, 1);
        sub.assert_eq(t_oob_peek, gosling::TrapCode.CallStackExhausted, "peek depth >= top fails");

        let popped, t_pop = gosling::pop(cs);
        sub.assert_eq(t_pop, gosling::TrapCode.None, "pop control frame succeeds");
        sub.assert_eq(popped.end_ip, 10, "popped frame matches");
    };
}

fn test_numeric_eval(t: lit::T&) {
    t.run("i32 Arithmetic & Traps") { sub =>
        var inst = gosling::Instance { .. };
        gosling::init_value_stack(inst.vs);

        let _ = gosling::push(inst.vs, gosling::val_i32(20));
        let _ = gosling::push(inst.vs, gosling::val_i32(22));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_I32_ADD), gosling::TrapCode.None, "i32.add");
        let res_add, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_add), 42, "20 + 22 = 42");

        let _ = gosling::push(inst.vs, gosling::val_i32(100));
        let _ = gosling::push(inst.vs, gosling::val_i32(35));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_I32_SUB), gosling::TrapCode.None, "i32.sub");
        let res_sub, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_sub), 65, "100 - 35 = 65");

        let _ = gosling::push(inst.vs, gosling::val_i32(7));
        let _ = gosling::push(inst.vs, gosling::val_i32(6));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_I32_MUL), gosling::TrapCode.None, "i32.mul");
        let res_mul, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_mul), 42, "7 * 6 = 42");

        let _ = gosling::push(inst.vs, gosling::val_i32(-100));
        let _ = gosling::push(inst.vs, gosling::val_i32(5));
        sub.assert_eq(gosling::execute_numeric_op(inst, gosling::OP_I32_DIV_S), gosling::TrapCode.None, "i32.div_s");
        let res_divs, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_divs), -20, "-100 / 5 = -20");

        let _ = gosling::push(inst.vs, gosling::val_i32(42));
        let _ = gosling::push(inst.vs, gosling::val_i32(0));
        sub.assert_eq(
            gosling::execute_numeric_op(inst, gosling::OP_I32_DIV_S),
            gosling::TrapCode.IntegerDivideByZero,
            "division by zero traps",
        );

        let _ = gosling::push(inst.vs, gosling::val_i32(-2147483647 - 1));
        let _ = gosling::push(inst.vs, gosling::val_i32(-1));
        sub.assert_eq(
            gosling::execute_numeric_op(inst, gosling::OP_I32_DIV_S),
            gosling::TrapCode.IntegerOverflow,
            "i32.div_s overflow traps",
        );

        let _ = gosling::push(inst.vs, gosling::val_i32(42));
        let _ = gosling::push(inst.vs, gosling::val_i32(0));
        sub.assert_eq(
            gosling::execute_numeric_op(inst, gosling::OP_I32_REM_S),
            gosling::TrapCode.IntegerDivideByZero,
            "remainder by zero traps",
        );
    };

    t.run("i32 Bitwise Operations") { sub =>
        var inst = gosling::Instance { .. };
        gosling::init_value_stack(inst.vs);

        let _ = gosling::push(inst.vs, gosling::val_i32(0x0F));
        let _ = gosling::push(inst.vs, gosling::val_i32(0x55));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_AND);
        let res_and, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_and), 0x05, "0x0F & 0x55 = 0x05");

        let _ = gosling::push(inst.vs, gosling::val_i32(0x0F));
        let _ = gosling::push(inst.vs, gosling::val_i32(0xF0));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_OR);
        let res_or, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_or), 0xFF, "0x0F | 0xF0 = 0xFF");

        let _ = gosling::push(inst.vs, gosling::val_i32(0xAA));
        let _ = gosling::push(inst.vs, gosling::val_i32(0xFF));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_XOR);
        let res_xor, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_xor), 0x55, "0xAA ^ 0xFF = 0x55");

        let _ = gosling::push(inst.vs, gosling::val_i32(1));
        let _ = gosling::push(inst.vs, gosling::val_i32(4));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_SHL);
        let res_shl, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_shl), 16, "1 << 4 = 16");

        let _ = gosling::push(inst.vs, gosling::val_u32(0x80000000));
        let _ = gosling::push(inst.vs, gosling::val_u32(1));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_ROTL);
        let res_rotl, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_u32(res_rotl), 1 as u32, "rotl bit wrap");

        let _ = gosling::push(inst.vs, gosling::val_u32(0x0000000F));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_POPCNT);
        let res_pop, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_u32(res_pop), 4 as u32, "popcnt of 0xF is 4");
    };

    t.run("i32 Comparisons") { sub =>
        var inst = gosling::Instance { .. };
        gosling::init_value_stack(inst.vs);

        let _ = gosling::push(inst.vs, gosling::val_i32(0));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_EQZ);
        let res_eqz1, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_eqz1), 1, "0 eqz is 1");

        let _ = gosling::push(inst.vs, gosling::val_i32(42));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_EQZ);
        let res_eqz2, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_eqz2), 0, "42 eqz is 0");

        let _ = gosling::push(inst.vs, gosling::val_i32(-5));
        let _ = gosling::push(inst.vs, gosling::val_i32(5));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_LT_S);
        let res_lts, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_lts), 1, "-5 < 5 is true");

        let _ = gosling::push(inst.vs, gosling::val_i32(-5));
        let _ = gosling::push(inst.vs, gosling::val_i32(5));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_LT_U);
        let res_ltu, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res_ltu), 0, "-5 < 5 unsigned is false");
    };
}

fn test_conversions(t: lit::T&) {
    t.run("Integer Sign Extension and Wrapping") { sub =>
        var inst = gosling::Instance { .. };
        gosling::init_value_stack(inst.vs);

        let _ = gosling::push(inst.vs, gosling::val_u64(0x123456789ABCDEF0));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I32_WRAP_I64);
        let res_wrap, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_u32(res_wrap), 0x9ABCDEF0 as u32, "i32.wrap_i64 truncates top 32 bits");

        let _ = gosling::push(inst.vs, gosling::val_i32(-1));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I64_EXTEND_I32_S);
        let res_exts, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i64(res_exts), -1, "i64.extend_i32_s preserves sign");

        let _ = gosling::push(inst.vs, gosling::val_i32(-1));
        let _ = gosling::execute_numeric_op(inst, gosling::OP_I64_EXTEND_I32_U);
        let res_extu, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_u64(res_extu), 0xFFFFFFFF as u64, "i64.extend_i32_u zero extends");
    };
}

fn test_callstack_trampoline(t: lit::T&) {
    t.run("OP_RETURN inside block clears ControlStack") { sub =>
        var mod = gosling::Module { .. };
        let empty:   gosling::ValType[..1] = [];
        let ret_i32: gosling::ValType[1]   = [gosling::ValType.I32];
        let t0 = add_test_type(mod, empty[..], ret_i32[..]);

        let code_bytes: u8[9] = [0x02, 0x40, 0x41, 0x2A, 0x0F, 0x0B, 0x41, 0x00, 0x0B];
        add_test_func(mod, t0, code_bytes[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");
        let trap = gosling::execute_function(inst, mod, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "execute_function with early return succeeds");
        sub.assert_eq(inst.cs.top, 0, "control stack is completely unwound");
        sub.assert_eq(inst.call_stack.top, 0, "call stack is completely unwound");
        sub.assert_eq(inst.locals.top, 0, "locals stack is completely unwound");
        sub.assert_eq(inst.vs.top, 1, "value stack contains 1 result");
        let res, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res), 42, "return value is 42");
    };

    t.run("Nested function call via stackless trampoline") { sub =>
        var mod = gosling::Module { .. };
        let empty:   gosling::ValType[..1] = [];
        let one_i32: gosling::ValType[1]   = [gosling::ValType.I32];
        let t0 = add_test_type(mod, empty[..], one_i32[..]);
        let t1 = add_test_type(mod, one_i32[..], one_i32[..]);

        let code0: u8[8] = [0x41, 0x14, 0x10, 0x01, 0x41, 0x02, 0x6C, 0x0B];
        let code1: u8[6] = [0x20, 0x00, 0x41, 0x01, 0x6A, 0x0B];
        add_test_func(mod, t0, code0[..]);
        add_test_func(mod, t1, code1[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");
        let trap = gosling::execute_function(inst, mod, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "nested call succeeds");
        sub.assert_eq(inst.call_stack.top, 0, "call stack is 0");
        sub.assert_eq(inst.cs.top, 0, "control stack is 0");
        sub.assert_eq(inst.locals.top, 0, "locals stack is 0");
        let res, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res), 42, "(20 + 1) * 2 = 42");
    };

    t.run("Trap unwinding restores clean Instance state") { sub =>
        var mod = gosling::Module { .. };
        let empty: gosling::ValType[..1] = [];
        let t0 = add_test_type(mod, empty[..], empty[..]);

        // block (empty) -> unreachable -> end block -> end function
        let code_trap: u8[5] = [0x02, 0x40, 0x00, 0x0B, 0x0B];
        add_test_func(mod, t0, code_trap[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");
        let trap = gosling::execute_function(inst, mod, 0);
        sub.assert_eq(trap, gosling::TrapCode.Unreachable, "unreachable instruction traps");
        sub.assert_eq(inst.call_stack.top, 0, "call stack unwound to 0 on trap");
        sub.assert_eq(inst.cs.top, 0, "control stack unwound to 0 on trap");
        sub.assert_eq(inst.locals.top, 0, "locals stack unwound to 0 on trap");
    };
}

fn test_prefix_fc_bulk_and_sat(t: lit::T&) {
    t.run("memory.fill and memory.copy instruction dispatch") { sub =>
        var mod = gosling::Module { .. };
        mod.memories.push(gosling::MemoryType { limits: gosling::Limits { min: 1, max: 1, has_max: true } });
        let empty:   gosling::ValType[..1] = [];
        let ret_i32: gosling::ValType[1]   = [gosling::ValType.I32];
        let t0 = add_test_type(mod, empty[..], ret_i32[..]);

        let code_bytes: u8[27] = [
            0x41, 0x0A, 0x41, 0x2A, 0x41, 0x10, 0xFC, 0x0B, 0x00,
            0x41, 0xE4, 0x00, 0x41, 0x0A, 0x41, 0x10, 0xFC, 0x0A, 0x00, 0x00,
            0x41, 0xE9, 0x00, 0x2D, 0x00, 0x00, 0x0B,
        ];
        add_test_func(mod, t0, code_bytes[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");
        let trap = gosling::execute_function(inst, mod, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "memory.fill and memory.copy succeed");
        let res, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(res), 42, "byte loaded from copied region is 42");
    };

    t.run("Non-trapping saturating float-to-int truncations") { sub =>
        var mod = gosling::Module { .. };
        let empty:   gosling::ValType[..1] = [];
        let ret_i32: gosling::ValType[1]   = [gosling::ValType.I32];
        let t0 = add_test_type(mod, empty[..], ret_i32[..]);

        let code_norm: u8[8] = [0x43, 0xCD, 0xCC, 0x2A, 0x42, 0xFC, 0x00, 0x0B];
        let code_of:   u8[8] = [0x43, 0x5E, 0xD0, 0x32, 0x4F, 0xFC, 0x00, 0x0B];
        let code_neg:  u8[8] = [0x43, 0x00, 0x00, 0x20, 0xC1, 0xFC, 0x01, 0x0B];
        add_test_func(mod, t0, code_norm[..]);
        add_test_func(mod, t0, code_of[..]);
        add_test_func(mod, t0, code_neg[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");

        sub.assert_eq(gosling::execute_function(inst, mod, 0), gosling::TrapCode.None, "trunc_sat normal");
        let v0, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(v0), 42, "42.7f saturates to 42");

        sub.assert_eq(gosling::execute_function(inst, mod, 1), gosling::TrapCode.None, "trunc_sat overflow");
        let v1, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(v1), 2147483647, "3e9f saturates to INT32_MAX");

        sub.assert_eq(gosling::execute_function(inst, mod, 2), gosling::TrapCode.None, "trunc_sat_u negative");
        let v2, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_u32(v2), 0 as u32, "-10.0f saturates to 0");
    };

    t.run("memory.init and data.drop instruction dispatch") { sub =>
        var mod = gosling::Module { .. };
        mod.memories.push(gosling::MemoryType { limits: gosling::Limits { min: 1, max: 1, has_max: true } });
        let data_payload: u8[5] = [0xAA, 0xBB, 0xCC, 0xDD, 0xEE];
        add_test_data(mod, data_payload[..], true);

        let empty:   gosling::ValType[..1] = [];
        let ret_i32: gosling::ValType[1]   = [gosling::ValType.I32];
        let t0 = add_test_type(mod, empty[..], ret_i32[..]);

        let code_init: u8[19] = [
            0x41, 0x32, 0x41, 0x00, 0x41, 0x05, 0xFC, 0x08, 0x00, 0x00,
            0xFC, 0x09, 0x00, 0x41, 0x34, 0x2D, 0x00, 0x00, 0x0B,
        ];
        add_test_func(mod, t0, code_init[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");
        sub.assert_eq(gosling::execute_function(inst, mod, 0), gosling::TrapCode.None, "memory.init & data.drop");
        let v, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(v), 0xCC, "memory.init byte at offset 52 is 0xCC");
        sub.assert_true(inst.data_dropped[0], "data segment 0 marked dropped on instance (not module)");
    };
}

fn test_simd_v128(t: lit::T&) {
    t.run("SIMD Splat, Eq and Bitmask Scanning") { sub =>
        var mod = gosling::Module { .. };
        let empty:   gosling::ValType[..1] = [];
        let ret_i32: gosling::ValType[1]   = [gosling::ValType.I32];
        let t0 = add_test_type(mod, empty[..], ret_i32[..]);

        let code_simd: u8[13] = [
            0x41, 0x41, 0xFD, 0x0F, 0x41, 0x41, 0xFD, 0x0F, 0xFD, 0x23, 0xFD, 0x64, 0x0B,
        ];
        add_test_func(mod, t0, code_simd[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");
        sub.assert_eq(gosling::execute_function(inst, mod, 0), gosling::TrapCode.None, "SIMD splat/eq/bitmask");
        let v, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(v), 0xFFFF, "Equal splat vectors produce bitmask 0xFFFF");
    };

    t.run("SIMD Bitwise Operations (and, or, xor)") { sub =>
        var mod = gosling::Module { .. };
        let empty:   gosling::ValType[..1] = [];
        let ret_i32: gosling::ValType[1]   = [gosling::ValType.I32];
        let t0 = add_test_type(mod, empty[..], ret_i32[..]);

        let code_or: u8[14] = [
            0x41, 0xAA, 0x01, 0xFD, 0x0F, 0x41, 0x55, 0xFD, 0x0F, 0xFD, 0x50, 0xFD, 0x64, 0x0B,
        ];
        add_test_func(mod, t0, code_or[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");
        sub.assert_eq(gosling::execute_function(inst, mod, 0), gosling::TrapCode.None, "SIMD v128.or");
        let v, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(v), 0xFFFF, "0xAA | 0x55 produces 0xFF on all 16 lanes");
    };

    t.run("SIMD Memory Store & Load Roundtrip") { sub =>
        var mod = gosling::Module { .. };
        mod.memories.push(gosling::MemoryType { limits: gosling::Limits { min: 1, max: 1, has_max: true } });
        let empty:   gosling::ValType[..1] = [];
        let ret_i32: gosling::ValType[1]   = [gosling::ValType.I32];
        let t0 = add_test_type(mod, empty[..], ret_i32[..]);

        let code_mem: u8[20] = [
            0x41, 0x20, 0x41, 0x80, 0x01, 0xFD, 0x0F,
            0xFD, 0x0B, 0x00, 0x00,
            0x41, 0x20, 0xFD, 0x00, 0x00, 0x00,
            0xFD, 0x64, 0x0B,
        ];
        add_test_func(mod, t0, code_mem[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.Ok, "validates");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");
        sub.assert_eq(gosling::execute_function(inst, mod, 0), gosling::TrapCode.None, "v128.store & v128.load");
        let v, _ = gosling::pop(inst.vs);
        sub.assert_eq(gosling::as_i32(v), 0xFFFF, "Loaded v128 preserves MSBs on all 16 lanes");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling WebAssembly Interpreter Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Value Stack & Control Stack Invariants", test_value_and_control_stacks);
    lit::run_case(runner, "2. Numeric Arithmetic, Bitwise & Comparisons", test_numeric_eval);
    lit::run_case(runner, "3. Value Conversions & Sign Extensions", test_conversions);
    lit::run_case(runner, "4. CallStack Trampoline & Unwinding Invariants", test_callstack_trampoline);
    lit::run_case(runner, "5. Prefix 0xFC Bulk Memory & Saturating Floats", test_prefix_fc_bulk_and_sat);
    lit::run_case(runner, "6. Prefix 0xFD 128-bit SIMD Vector Execution", test_simd_v128);
    let ok = lit::finish(runner);
    assert(ok);
}
