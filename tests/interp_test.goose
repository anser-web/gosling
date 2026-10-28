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

fn main() {
    var runner = core::new_runner("Gosling WebAssembly Interpreter Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. Value Stack & Control Stack Invariants", test_value_and_control_stacks);
    core::run_case(runner, "2. Numeric Arithmetic, Bitwise & Comparisons", test_numeric_eval);
    core::run_case(runner, "3. Value Conversions & Sign Extensions", test_conversions);
    let ok = core::finish(runner);
    assert(ok);
}
