// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Verification suite for WebAssembly Interpreter Engine & Instruction Execution (wasm/interp.goose).
import std;
import core from "..";
import gosling from "..";

fn test_value_and_control_stacks(t: core::T&) {
    t.run("Value Stack Operations") { sub =>
        var vs = gosling::new_value_stack();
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
        var cs = gosling::new_control_stack();
        sub.assert_eq(cs.top, 0, "initial cs top is 0");

        let frame1 = gosling::ControlFrame {
            is_loop: false,
            start_ip: 0,
            end_ip: 10,
            else_ip: -1,
            value_stack_height: 0,
            result_type: gosling::ValType.I32,
            arity: 1,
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

fn test_numeric_eval(t: core::T&) {
    t.run("i32 Arithmetic & Traps") { sub =>
        var vm = gosling::new_vm(gosling::new_module());

        // 20 + 22 = 42
        gosling::push(vm.vs, gosling::val_i32(20));
        gosling::push(vm.vs, gosling::val_i32(22));
        let tr_add = gosling::execute_numeric_op(vm, gosling::OP_I32_ADD);
        sub.assert_eq(tr_add, gosling::TrapCode.None, "i32.add succeeds");
        let res_add, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_add), 42, "20 + 22 = 42");

        // 100 - 35 = 65
        gosling::push(vm.vs, gosling::val_i32(100));
        gosling::push(vm.vs, gosling::val_i32(35));
        let tr_sub = gosling::execute_numeric_op(vm, gosling::OP_I32_SUB);
        sub.assert_eq(tr_sub, gosling::TrapCode.None, "i32.sub succeeds");
        let res_sub, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_sub), 65, "100 - 35 = 65");

        // 7 * 6 = 42
        gosling::push(vm.vs, gosling::val_i32(7));
        gosling::push(vm.vs, gosling::val_i32(6));
        let tr_mul = gosling::execute_numeric_op(vm, gosling::OP_I32_MUL);
        sub.assert_eq(tr_mul, gosling::TrapCode.None, "i32.mul succeeds");
        let res_mul, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_mul), 42, "7 * 6 = 42");

        // -100 / 5 = -20
        gosling::push(vm.vs, gosling::val_i32(-100));
        gosling::push(vm.vs, gosling::val_i32(5));
        let tr_divs = gosling::execute_numeric_op(vm, gosling::OP_I32_DIV_S);
        sub.assert_eq(tr_divs, gosling::TrapCode.None, "i32.div_s succeeds");
        let res_divs, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_divs), -20, "-100 / 5 = -20");

        // Division by zero trap
        gosling::push(vm.vs, gosling::val_i32(42));
        gosling::push(vm.vs, gosling::val_i32(0));
        let tr_div0 = gosling::execute_numeric_op(vm, gosling::OP_I32_DIV_S);
        sub.assert_eq(tr_div0, gosling::TrapCode.IntegerDivideByZero, "division by zero traps");

        // Integer overflow trap: INT32_MIN / -1
        gosling::push(vm.vs, gosling::val_i32(-2147483648));
        gosling::push(vm.vs, gosling::val_i32(-1));
        let tr_ovf = gosling::execute_numeric_op(vm, gosling::OP_I32_DIV_S);
        sub.assert_eq(tr_ovf, gosling::TrapCode.IntegerOverflow, "i32.div_s overflow traps");

        // Remainder by zero trap
        gosling::push(vm.vs, gosling::val_i32(42));
        gosling::push(vm.vs, gosling::val_i32(0));
        let tr_rem0 = gosling::execute_numeric_op(vm, gosling::OP_I32_REM_S);
        sub.assert_eq(tr_rem0, gosling::TrapCode.IntegerDivideByZero, "remainder by zero traps");
    };

    t.run("i32 Bitwise Operations") { sub =>
        var vm = gosling::new_vm(gosling::new_module());

        // AND: 0x0F & 0x55 = 0x05
        gosling::push(vm.vs, gosling::val_i32(0x0F));
        gosling::push(vm.vs, gosling::val_i32(0x55));
        gosling::execute_numeric_op(vm, gosling::OP_I32_AND);
        let res_and, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_and), 0x05, "0x0F & 0x55 = 0x05");

        // OR: 0x0F | 0xF0 = 0xFF
        gosling::push(vm.vs, gosling::val_i32(0x0F));
        gosling::push(vm.vs, gosling::val_i32(0xF0));
        gosling::execute_numeric_op(vm, gosling::OP_I32_OR);
        let res_or, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_or), 0xFF, "0x0F | 0xF0 = 0xFF");

        // XOR: 0xAA ^ 0xFF = 0x55
        gosling::push(vm.vs, gosling::val_i32(0xAA));
        gosling::push(vm.vs, gosling::val_i32(0xFF));
        gosling::execute_numeric_op(vm, gosling::OP_I32_XOR);
        let res_xor, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_xor), 0x55, "0xAA ^ 0xFF = 0x55");

        // SHL: 1 << 4 = 16
        gosling::push(vm.vs, gosling::val_i32(1));
        gosling::push(vm.vs, gosling::val_i32(4));
        gosling::execute_numeric_op(vm, gosling::OP_I32_SHL);
        let res_shl, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_shl), 16, "1 << 4 = 16");

        // ROTL: 0x80000000 rotl 1 = 1
        gosling::push(vm.vs, gosling::val_u32(0x80000000));
        gosling::push(vm.vs, gosling::val_u32(1));
        gosling::execute_numeric_op(vm, gosling::OP_I32_ROTL);
        let res_rotl, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_u32(res_rotl), 1 as u32, "rotl bit wrap");

        // POPCNT: popcnt(0x0000000F) = 4
        gosling::push(vm.vs, gosling::val_u32(0x0000000F));
        gosling::execute_numeric_op(vm, gosling::OP_I32_POPCNT);
        let res_pop, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_u32(res_pop), 4 as u32, "popcnt of 0xF is 4");
    };

    t.run("i32 Comparisons") { sub =>
        var vm = gosling::new_vm(gosling::new_module());

        // EQZ: 0 eqz = 1, 42 eqz = 0
        gosling::push(vm.vs, gosling::val_i32(0));
        gosling::execute_numeric_op(vm, gosling::OP_I32_EQZ);
        let res_eqz1, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_eqz1), 1, "0 eqz is 1");

        gosling::push(vm.vs, gosling::val_i32(42));
        gosling::execute_numeric_op(vm, gosling::OP_I32_EQZ);
        let res_eqz2, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_eqz2), 0, "42 eqz is 0");

        // LT_S: -5 < 5 = 1
        gosling::push(vm.vs, gosling::val_i32(-5));
        gosling::push(vm.vs, gosling::val_i32(5));
        gosling::execute_numeric_op(vm, gosling::OP_I32_LT_S);
        let res_lts, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_lts), 1, "-5 < 5 is true");

        // LT_U: -5 (0xFFFFFFFB) < 5 (unsigned) is false (0)
        gosling::push(vm.vs, gosling::val_i32(-5));
        gosling::push(vm.vs, gosling::val_i32(5));
        gosling::execute_numeric_op(vm, gosling::OP_I32_LT_U);
        let res_ltu, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res_ltu), 0, "-5 < 5 unsigned is false");
    };
}

fn test_conversions(t: core::T&) {
    t.run("Integer Sign Extension and Wrapping") { sub =>
        var vm = gosling::new_vm(gosling::new_module());

        // i32.wrap_i64: 0x123456789ABCDEF0 -> 0x9ABCDEF0
        gosling::push(vm.vs, gosling::val_u64(0x123456789ABCDEF0));
        gosling::execute_numeric_op(vm, gosling::OP_I32_WRAP_I64);
        let res_wrap, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_u32(res_wrap), 0x9ABCDEF0 as u32, "i32.wrap_i64 truncates top 32 bits");

        // i64.extend_i32_s: -1 (0xFFFFFFFF) -> -1L (0xFFFFFFFFFFFFFFFF)
        gosling::push(vm.vs, gosling::val_i32(-1));
        gosling::execute_numeric_op(vm, gosling::OP_I64_EXTEND_I32_S);
        let res_exts, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i64(res_exts), -1, "i64.extend_i32_s preserves sign");

        // i64.extend_i32_u: -1 (0xFFFFFFFF) -> 0x00000000FFFFFFFF
        gosling::push(vm.vs, gosling::val_i32(-1));
        gosling::execute_numeric_op(vm, gosling::OP_I64_EXTEND_I32_U);
        let res_extu, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_u64(res_extu), 0xFFFFFFFF as u64, "i64.extend_i32_u zero extends");
    };
}

fn test_callstack_trampoline(t: core::T&) {
    t.run("OP_RETURN inside block clears ControlStack") { sub =>
        var mod = gosling::new_module();
        var ft = gosling::FuncType { params: [], results: [] };
        ft.results.push(gosling::ValType.I32);
        mod.types.push(ft);

        // Bytecode: block (0x40) -> i32.const 42 (0x41, 0x2A) -> return (0x0F) -> end (0x0B) -> i32.const 0 (0x41, 0x00) -> end (0x0B)
        let code_bytes: u8[9] = [0x02, 0x40, 0x41, 0x2A, 0x0F, 0x0B, 0x41, 0x00, 0x0B];
        let fn0 = gosling::FunctionBody {
            type_idx: 0,
            locals: [],
            total_locals: 0,
            code: code_bytes[..],
        };
        mod.funcs.push(fn0);

        var vm = gosling::new_vm(mod);
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "execute_function with early return succeeds");
        sub.assert_eq(vm.cs.top, 0, "control stack is completely unwound (no leak)");
        sub.assert_eq(vm.call_stack.top, 0, "call stack is completely unwound");
        sub.assert_eq(vm.locals.top, 0, "locals stack is completely unwound");
        sub.assert_eq(vm.vs.top, 1, "value stack contains 1 result");
        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 42, "return value is 42");
    };

    t.run("Nested function call via stackless trampoline") { sub =>
        var mod = gosling::new_module();
        // Type 0: () -> (i32)
        var ft0 = gosling::FuncType { params: [], results: [] };
        ft0.results.push(gosling::ValType.I32);
        mod.types.push(ft0);

        // Type 1: (i32) -> (i32)
        var ft1 = gosling::FuncType { params: [], results: [] };
        ft1.params.push(gosling::ValType.I32);
        ft1.results.push(gosling::ValType.I32);
        mod.types.push(ft1);

        // Func 0: i32.const 20 -> call 1 -> i32.const 2 -> i32.mul -> end
        // [0x41, 0x14, 0x10, 0x01, 0x41, 0x02, 0x6C, 0x0B]
        let code0: u8[8] = [0x41, 0x14, 0x10, 0x01, 0x41, 0x02, 0x6C, 0x0B];
        let fn0 = gosling::FunctionBody {
            type_idx: 0,
            locals: [],
            total_locals: 0,
            code: code0[..],
        };
        mod.funcs.push(fn0);

        // Func 1: local.get 0 -> i32.const 1 -> i32.add -> end
        // [0x20, 0x00, 0x41, 0x01, 0x6A, 0x0B]
        let code1: u8[6] = [0x20, 0x00, 0x41, 0x01, 0x6A, 0x0B];
        let fn1 = gosling::FunctionBody {
            type_idx: 1,
            locals: [],
            total_locals: 0,
            code: code1[..],
        };
        mod.funcs.push(fn1);

        var vm = gosling::new_vm(mod);
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "nested call succeeds");
        sub.assert_eq(vm.call_stack.top, 0, "call stack is 0");
        sub.assert_eq(vm.cs.top, 0, "control stack is 0");
        sub.assert_eq(vm.locals.top, 0, "locals stack is 0");
        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 42, "(20 + 1) * 2 = 42");
    };

    t.run("Trap unwinding restores clean VM state") { sub =>
        var mod = gosling::new_module();
        var ft = gosling::FuncType { params: [], results: [] };
        mod.types.push(ft);

        // Func 0: block -> unreachable -> end -> end
        let code_trap: u8[4] = [0x02, 0x40, 0x00, 0x0B];
        let fn0 = gosling::FunctionBody {
            type_idx: 0,
            locals: [],
            total_locals: 0,
            code: code_trap[..],
        };
        mod.funcs.push(fn0);

        var vm = gosling::new_vm(mod);
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.Unreachable, "unreachable instruction traps");
        sub.assert_eq(vm.call_stack.top, 0, "call stack unwound to 0 on trap");
        sub.assert_eq(vm.cs.top, 0, "control stack unwound to 0 on trap");
        sub.assert_eq(vm.locals.top, 0, "locals stack unwound to 0 on trap");
    };
}

fn test_prefix_fc_bulk_and_sat(t: core::T&) {
    t.run("memory.fill and memory.copy instruction dispatch") { sub =>
        var mod = gosling::new_module();
        var mem_type = gosling::MemoryType { limits: gosling::Limits { min: 1, max: 1, has_max: true } };
        mod.memories.push(mem_type);

        var ft = gosling::FuncType { params: [], results: [] };
        ft.results.push(gosling::ValType.I32);
        mod.types.push(ft);

        let code_bytes: u8[27] = [
            0x41, 0x0A,
            0x41, 0x2A,
            0x41, 0x10,
            0xFC, 0x0B, 0x00,
            0x41, 0xE4, 0x00,
            0x41, 0x0A,
            0x41, 0x10,
            0xFC, 0x0A, 0x00, 0x00,
            0x41, 0xE9, 0x00,
            0x2D, 0x00, 0x00,
            0x0B,
        ];
        let fn0 = gosling::FunctionBody {
            type_idx: 0,
            locals: [],
            total_locals: 0,
            code: code_bytes[..],
        };
        mod.funcs.push(fn0);

        var vm = gosling::new_vm(mod);
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "memory.fill and memory.copy succeed");
        sub.assert_eq(vm.vs.top, 1, "value stack has load result");
        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 42, "byte loaded from copied region is 42");
    };

    t.run("Non-trapping saturating float-to-int truncations") { sub =>
        var mod = gosling::new_module();
        var ft = gosling::FuncType { params: [], results: [] };
        ft.results.push(gosling::ValType.I32);
        mod.types.push(ft);

        let code_norm: u8[8] = [0x43, 0xCD, 0xCC, 0x2A, 0x42, 0xFC, 0x00, 0x0B];
        mod.funcs.push(gosling::FunctionBody { type_idx: 0, locals: [], total_locals: 0, code: code_norm[..] });

        let code_of: u8[8] = [0x43, 0x5E, 0xD0, 0x32, 0x4F, 0xFC, 0x00, 0x0B];
        mod.funcs.push(gosling::FunctionBody { type_idx: 0, locals: [], total_locals: 0, code: code_of[..] });

        let code_neg: u8[8] = [0x43, 0x00, 0x00, 0x20, 0xC1, 0xFC, 0x01, 0x0B];
        mod.funcs.push(gosling::FunctionBody { type_idx: 0, locals: [], total_locals: 0, code: code_neg[..] });

        var vm = gosling::new_vm(mod);

        let tr0 = gosling::execute_function(vm, 0);
        sub.assert_eq(tr0, gosling::TrapCode.None, "trunc_sat normal executes");
        let v0, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(v0), 42, "42.7f saturates to 42");

        let tr1 = gosling::execute_function(vm, 1);
        sub.assert_eq(tr1, gosling::TrapCode.None, "trunc_sat overflow executes without trapping");
        let v1, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(v1), 2147483647, "3e9f saturates to INT32_MAX");

        let tr2 = gosling::execute_function(vm, 2);
        sub.assert_eq(tr2, gosling::TrapCode.None, "trunc_sat_u negative executes without trapping");
        let v2, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_u32(v2), 0, "-10.0f saturates to 0");
    };

    t.run("memory.init and data.drop instruction dispatch") { sub =>
        var mod = gosling::new_module();
        var mem_type = gosling::MemoryType { limits: gosling::Limits { min: 1, max: 1, has_max: true } };
        mod.memories.push(mem_type);

        let data_payload: u8[5] = [0xAA, 0xBB, 0xCC, 0xDD, 0xEE];
        mod.data_segments.push(gosling::DataSegment {
            mem_idx: 0,
            offset: 0,
            bytes: data_payload[..],
            is_passive: true,
            is_dropped: false,
        });

        var ft = gosling::FuncType { params: [], results: [] };
        ft.results.push(gosling::ValType.I32);
        mod.types.push(ft);

        let code_init: u8[19] = [
            0x41, 0x32,
            0x41, 0x00,
            0x41, 0x05,
            0xFC, 0x08, 0x00, 0x00,
            0xFC, 0x09, 0x00,
            0x41, 0x34,
            0x2D, 0x00, 0x00,
            0x0B,
        ];
        mod.funcs.push(gosling::FunctionBody { type_idx: 0, locals: [], total_locals: 0, code: code_init[..] });

        var vm = gosling::new_vm(mod);
        let tr = gosling::execute_function(vm, 0);
        sub.assert_eq(tr, gosling::TrapCode.None, "memory.init and data.drop succeed");
        let v, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(v), 0xCC, "memory.init initialized byte at offset 52 is 0xCC");
        sub.assert_true(vm.mod.data_segments[0].is_dropped, "data segment 0 marked as dropped");
    };
}

fn test_simd_v128(t: core::T&) {
    t.run("SIMD Splat, Eq and Bitmask Scanning") { sub =>
        var mod = gosling::new_module();
        var ft = gosling::FuncType { params: [], results: [] };
        ft.results.push(gosling::ValType.I32);
        mod.types.push(ft);

        let code_simd: u8[13] = [
            0x41, 0x41,             // i32.const 65 ('A')
            0xFD, 0x0F,             // i8x16.splat
            0x41, 0x41,             // i32.const 65 ('A')
            0xFD, 0x0F,             // i8x16.splat
            0xFD, 0x23,             // i8x16.eq
            0xFD, 0x64,             // i8x16.bitmask
            0x0B,                   // end
        ];
        mod.funcs.push(gosling::FunctionBody { type_idx: 0, locals: [], total_locals: 0, code: code_simd[..] });

        var vm = gosling::new_vm(mod);
        let tr = gosling::execute_function(vm, 0);
        sub.assert_eq(tr, gosling::TrapCode.None, "SIMD splat/eq/bitmask executed cleanly");
        let v, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(v), 0xFFFF, "Equal splat vectors produce bitmask 0xFFFF");
    };

    t.run("SIMD Bitwise Operations (and, or, xor)") { sub =>
        var mod = gosling::new_module();
        var ft = gosling::FuncType { params: [], results: [] };
        ft.results.push(gosling::ValType.I32);
        mod.types.push(ft);

        let code_or: u8[14] = [
            0x41, 0xAA, 0x01,       // i32.const 0xAA (LEB)
            0xFD, 0x0F,             // i8x16.splat
            0x41, 0x55,             // i32.const 0x55
            0xFD, 0x0F,             // i8x16.splat
            0xFD, 0x50,             // v128.or
            0xFD, 0x64,             // i8x16.bitmask
            0x0B,                   // end
        ];
        mod.funcs.push(gosling::FunctionBody { type_idx: 0, locals: [], total_locals: 0, code: code_or[..] });

        var vm = gosling::new_vm(mod);
        let tr = gosling::execute_function(vm, 0);
        sub.assert_eq(tr, gosling::TrapCode.None, "SIMD v128.or executed cleanly");
        let v, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(v), 0xFFFF, "0xAA | 0x55 produces 0xFF on all 16 lanes");
    };

    t.run("SIMD Memory Store & Load Roundtrip") { sub =>
        var mod = gosling::new_module();
        var mem_type = gosling::MemoryType { limits: gosling::Limits { min: 1, max: 1, has_max: true } };
        mod.memories.push(mem_type);

        var ft = gosling::FuncType { params: [], results: [] };
        ft.results.push(gosling::ValType.I32);
        mod.types.push(ft);

        let code_mem: u8[20] = [
            0x41, 0x20,             // i32.const 32 (addr)
            0x41, 0x80, 0x01,       // i32.const 128 (val)
            0xFD, 0x0F,             // i8x16.splat
            0xFD, 0x0B, 0x00, 0x00, // v128.store align=0 offset=0
            0x41, 0x20,             // i32.const 32 (addr)
            0xFD, 0x00, 0x00, 0x00, // v128.load align=0 offset=0
            0xFD, 0x64,             // i8x16.bitmask
            0x0B,                   // end
        ];
        mod.funcs.push(gosling::FunctionBody { type_idx: 0, locals: [], total_locals: 0, code: code_mem[..] });

        var vm = gosling::new_vm(mod);
        let tr = gosling::execute_function(vm, 0);
        sub.assert_eq(tr, gosling::TrapCode.None, "v128.store and v128.load executed cleanly");
        let v, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(v), 0xFFFF, "Loaded v128 preserves MSBs on all 16 lanes");
    };
}

fn main() {
    var runner = core::new_runner("Gosling WebAssembly Interpreter Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. Value Stack & Control Stack Invariants", test_value_and_control_stacks);
    core::run_case(runner, "2. Numeric Arithmetic, Bitwise & Comparisons", test_numeric_eval);
    core::run_case(runner, "3. Value Conversions & Sign Extensions", test_conversions);
    core::run_case(runner, "4. CallStack Trampoline & Unwinding Invariants", test_callstack_trampoline);
    core::run_case(runner, "5. Prefix 0xFC Bulk Memory & Saturating Floats", test_prefix_fc_bulk_and_sat);
    core::run_case(runner, "6. Prefix 0xFD 128-bit SIMD Vector Execution", test_simd_v128);
    let ok = core::finish(runner);
    assert(ok);
}
