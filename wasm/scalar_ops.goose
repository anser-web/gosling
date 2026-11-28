// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Direct ValueStack scalar numeric evaluator used by opcode conformance tests.
// Implements W3C WebAssembly Core Specification Section 4.3 numeric instructions.
namespace gosling;

import std;
import core;
import .types;
import .opcodes;
import .stack;
import .state;

fn execute_float_op(inst: Instance&, op: u8) -> TrapCode {
    if op >= OP_F32_EQ && op <= OP_F32_GE {
        let b, t2 = pop(inst.vs);
        guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs);
        guard t1 == TrapCode.None else { return t1; }
        let fa = as_f32(a);
        let fb = as_f32(b);
        let res = match op {
            OP_F32_EQ => fa == fb,
            OP_F32_NE => fa != fb,
            OP_F32_LT => fa < fb,
            OP_F32_GT => fa > fb,
            OP_F32_LE => fa <= fb,
            OP_F32_GE => fa >= fb,
            _ => false,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_F64_EQ && op <= OP_F64_GE {
        let b, t2 = pop(inst.vs);
        guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs);
        guard t1 == TrapCode.None else { return t1; }
        let fa = as_f64(a);
        let fb = as_f64(b);
        let res = match op {
            OP_F64_EQ => fa == fb,
            OP_F64_NE => fa != fb,
            OP_F64_LT => fa < fb,
            OP_F64_GT => fa > fb,
            OP_F64_LE => fa <= fb,
            OP_F64_GE => fa >= fb,
            _ => false,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_F32_ABS && op <= OP_F32_SQRT {
        let a, t = pop(inst.vs);
        guard t == TrapCode.None else { return t; }
        let x = as_f32(a);
        let res = match op {
            OP_F32_ABS => native_f32_abs(x),
            OP_F32_NEG => native_f32_neg(x),
            OP_F32_CEIL => native_f32_ceil(x),
            OP_F32_FLOOR => native_f32_floor(x),
            OP_F32_TRUNC => native_f32_trunc(x),
            OP_F32_NEAREST => native_f32_nearest(x),
            OP_F32_SQRT => native_f32_sqrt(x),
            _ => x,
        };
        return push(inst.vs, val_f32(res));
    }
    if op >= OP_F32_ADD && op <= OP_F32_COPYSIGN {
        let b, t2 = pop(inst.vs);
        guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs);
        guard t1 == TrapCode.None else { return t1; }
        let fa = as_f32(a);
        let fb = as_f32(b);
        let res = match op {
            OP_F32_ADD => fa + fb,
            OP_F32_SUB => fa - fb,
            OP_F32_MUL => fa * fb,
            OP_F32_DIV => fa / fb,
            OP_F32_MIN => native_f32_min(fa, fb),
            OP_F32_MAX => native_f32_max(fa, fb),
            OP_F32_COPYSIGN => native_f32_copysign(fa, fb),
            _ => fa,
        };
        return push(inst.vs, val_f32(res));
    }
    if op >= OP_F64_ABS && op <= OP_F64_SQRT {
        let a, t = pop(inst.vs);
        guard t == TrapCode.None else { return t; }
        let x = as_f64(a);
        let res = match op {
            OP_F64_ABS => native_f64_abs(x),
            OP_F64_NEG => native_f64_neg(x),
            OP_F64_CEIL => native_f64_ceil(x),
            OP_F64_FLOOR => native_f64_floor(x),
            OP_F64_TRUNC => native_f64_trunc(x),
            OP_F64_NEAREST => native_f64_nearest(x),
            OP_F64_SQRT => native_f64_sqrt(x),
            _ => x,
        };
        return push(inst.vs, val_f64(res));
    }
    if op >= OP_F64_ADD && op <= OP_F64_COPYSIGN {
        let b, t2 = pop(inst.vs);
        guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs);
        guard t1 == TrapCode.None else { return t1; }
        let fa = as_f64(a);
        let fb = as_f64(b);
        let res = match op {
            OP_F64_ADD => fa + fb,
            OP_F64_SUB => fa - fb,
            OP_F64_MUL => fa * fb,
            OP_F64_DIV => fa / fb,
            OP_F64_MIN => native_f64_min(fa, fb),
            OP_F64_MAX => native_f64_max(fa, fb),
            OP_F64_COPYSIGN => native_f64_copysign(fa, fb),
            _ => fa,
        };
        return push(inst.vs, val_f64(res));
    }
    return TrapCode.UnsupportedOpcode;
}

fn execute_conversion_op(inst: Instance&, op: u8) -> TrapCode {
    let v, t = pop(inst.vs);
    guard t == TrapCode.None else { return t; }
    if (op >= OP_I32_TRUNC_F32_S && op <= OP_I32_TRUNC_F64_U)
        || (op >= OP_I64_TRUNC_F32_S && op <= OP_I64_TRUNC_F64_U)
    {
        let bits, tr = eval_trunc_trap(op, v.bits);
        guard tr == TrapCode.None else { return tr; }
        let kind = if op <= OP_I32_TRUNC_F64_U { ValType.I32 } else { ValType.I64 };
        return push(inst.vs, Val { kind: kind, bits: bits, .. });
    }
    match op {
        OP_I32_WRAP_I64 => { return push(inst.vs, val_u32(as_u64(v) as! u32)); },
        OP_I64_EXTEND_I32_S => { return push(inst.vs, val_i64(as_i32(v))); },
        OP_I64_EXTEND_I32_U => { return push(inst.vs, val_u64(as_u32(v))); },
        OP_F32_CONVERT_I32_S => { return push(inst.vs, val_f32(as_i32(v))); },
        OP_F32_CONVERT_I32_U => { return push(inst.vs, val_f32(as_u32(v))); },
        OP_F32_CONVERT_I64_S => { return push(inst.vs, val_f32(as_i64(v))); },
        OP_F32_CONVERT_I64_U => { return push(inst.vs, val_f32(as_u64(v))); },
        OP_F32_DEMOTE_F64 => { return push(inst.vs, val_f32(as_f64(v) as! f32)); },
        OP_F64_CONVERT_I32_S => { return push(inst.vs, val_f64(as_i32(v))); },
        OP_F64_CONVERT_I32_U => { return push(inst.vs, val_f64(as_u32(v))); },
        OP_F64_CONVERT_I64_S => { return push(inst.vs, val_f64(as_i64(v))); },
        OP_F64_CONVERT_I64_U => { return push(inst.vs, val_f64(as_u64(v))); },
        OP_F64_PROMOTE_F32 => { return push(inst.vs, val_f64(as_f32(v))); },
        OP_I32_REINTERPRET_F32 => { return push(inst.vs, val_u32(as_u32(v))); },
        OP_I64_REINTERPRET_F64 => { return push(inst.vs, val_u64(as_u64(v))); },
        OP_F32_REINTERPRET_I32 => { return push(inst.vs, Val { kind: ValType.F32, bits: as_u32(v) }); },
        OP_F64_REINTERPRET_I64 => { return push(inst.vs, Val { kind: ValType.F64, bits: as_u64(v) }); },
        OP_I32_EXTEND8_S => { return push(inst.vs, val_i32(((as_u32(v) & 0xFF) as! u8) as! i8)); },
        OP_I32_EXTEND16_S => { return push(inst.vs, val_i32(((as_u32(v) & 0xFFFF) as! u16) as! i16)); },
        OP_I64_EXTEND8_S => { return push(inst.vs, val_i64(((as_u64(v) & 0xFF) as! u8) as! i8)); },
        OP_I64_EXTEND16_S => { return push(inst.vs, val_i64(((as_u64(v) & 0xFFFF) as! u16) as! i16)); },
        OP_I64_EXTEND32_S => { return push(inst.vs, val_i64(((as_u64(v) & 0xFFFFFFFF) as! u32) as! i32)); },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
}

fn execute_numeric_op(inst: Instance&, op: u8) -> TrapCode {
    if (op >= OP_F32_EQ && op <= OP_F64_GE) || (op >= OP_F32_ABS && op <= OP_F64_COPYSIGN) {
        return execute_float_op(inst, op);
    }
    if op >= OP_I32_WRAP_I64 && op <= OP_I64_EXTEND32_S {
        return execute_conversion_op(inst, op);
    }
    if op == OP_I32_EQZ || op == OP_I64_EQZ || (op >= OP_I32_CLZ && op <= OP_I32_POPCNT)
        || (op >= OP_I64_CLZ && op <= OP_I64_POPCNT)
    {
        let a, t = pop(inst.vs);
        guard t == TrapCode.None else { return t; }
        let u32v = as_u32(a);
        let u64v = as_u64(a);
        let out = match op {
            OP_I32_EQZ => val_i32(if as_i32(a) == 0 { 1 } else { 0 }),
            OP_I64_EQZ => val_i32(if as_i64(a) == 0 { 1 } else { 0 }),
            OP_I32_CLZ => val_u32(if u32v == 0 { 32 } else { (clz(u32v) - 32) as! u32 }),
            OP_I32_CTZ => val_u32(if u32v == 0 { 32 } else { ctz(u32v) as! u32 }),
            OP_I32_POPCNT => val_u32(popcount(u32v) as! u32),
            OP_I64_CLZ => val_u64(clz(u64v) as! u64),
            OP_I64_CTZ => val_u64(ctz(u64v) as! u64),
            _ => val_u64(popcount(u64v) as! u64),
        };
        return push(inst.vs, out);
    }

    let b, t2 = pop(inst.vs);
    guard t2 == TrapCode.None else { return t2; }
    let a, t1 = pop(inst.vs);
    guard t1 == TrapCode.None else { return t1; }

    if op >= OP_I32_EQ && op <= OP_I32_GE_U {
        let s_a = as_i32(a);
        let s_b = as_i32(b);
        let u_a = as_u32(a);
        let u_b = as_u32(b);
        let res = match op {
            OP_I32_EQ => s_a == s_b,
            OP_I32_NE => s_a != s_b,
            OP_I32_LT_S => s_a < s_b,
            OP_I32_LT_U => u_a < u_b,
            OP_I32_GT_S => s_a > s_b,
            OP_I32_GT_U => u_a > u_b,
            OP_I32_LE_S => s_a <= s_b,
            OP_I32_LE_U => u_a <= u_b,
            OP_I32_GE_S => s_a >= s_b,
            _ => u_a >= u_b,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_I64_EQ && op <= OP_I64_GE_U {
        let s_a = as_i64(a);
        let s_b = as_i64(b);
        let u_a = as_u64(a);
        let u_b = as_u64(b);
        let res = match op {
            OP_I64_EQ => s_a == s_b,
            OP_I64_NE => s_a != s_b,
            OP_I64_LT_S => s_a < s_b,
            OP_I64_LT_U => u_a < u_b,
            OP_I64_GT_S => s_a > s_b,
            OP_I64_GT_U => u_a > u_b,
            OP_I64_LE_S => s_a <= s_b,
            OP_I64_LE_U => u_a <= u_b,
            OP_I64_GE_S => s_a >= s_b,
            _ => u_a >= u_b,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_I32_ADD && op <= OP_I32_ROTR {
        let s_a = as_i32(a);
        let s_b = as_i32(b);
        let u_a = as_u32(a);
        let u_b = as_u32(b);
        match op {
            OP_I32_DIV_S => {
                guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
                guard !(s_a == (-2147483647 - 1) && s_b == -1) else { return TrapCode.IntegerOverflow; }
                let q, _ = wasm_div_rem_i32_s(s_a, s_b);
                return push(inst.vs, val_i32(q));
            },
            OP_I32_DIV_U => {
                guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
                return push(inst.vs, val_u32(u_a / u_b));
            },
            OP_I32_REM_S => {
                guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
                if s_a == (-2147483647 - 1) && s_b == -1 { return push(inst.vs, val_i32(0)); }
                let _, rem = wasm_div_rem_i32_s(s_a, s_b);
                return push(inst.vs, val_i32(rem));
            },
            OP_I32_REM_U => {
                guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
                return push(inst.vs, val_u32(u_a % u_b));
            },
            OP_I32_SHR_S => { return push(inst.vs, val_i32(s_a >> (u_b & 31))); },
            _ => {
                let res = match op {
                    OP_I32_ADD => u_a + u_b,
                    OP_I32_SUB => u_a - u_b,
                    OP_I32_MUL => u_a * u_b,
                    OP_I32_AND => u_a & u_b,
                    OP_I32_OR => u_a | u_b,
                    OP_I32_XOR => u_a ^ u_b,
                    OP_I32_SHL => u_a << (u_b & 31),
                    OP_I32_SHR_U => u_a >> (u_b & 31),
                    OP_I32_ROTL => core::rotl32(u_a, u_b),
                    _ => core::rotr32(u_a, u_b),
                };
                return push(inst.vs, val_u32(res));
            },
        }
    }
    if op >= OP_I64_ADD && op <= OP_I64_ROTR {
        let s_a = as_i64(a);
        let s_b = as_i64(b);
        let u_a = as_u64(a);
        let u_b = as_u64(b);
        let sh = (u_b & 63) as! u32;
        match op {
            OP_I64_DIV_S => {
                guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
                guard !(s_a == (-9223372036854775807 - 1) && s_b == -1) else { return TrapCode.IntegerOverflow; }
                let q, _ = wasm_div_rem_i64_s(s_a, s_b);
                return push(inst.vs, val_i64(q));
            },
            OP_I64_DIV_U => {
                guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
                return push(inst.vs, val_u64(u_a / u_b));
            },
            OP_I64_REM_S => {
                guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
                if s_a == (-9223372036854775807 - 1) && s_b == -1 { return push(inst.vs, val_i64(0)); }
                let _, rem = wasm_div_rem_i64_s(s_a, s_b);
                return push(inst.vs, val_i64(rem));
            },
            OP_I64_REM_U => {
                guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
                return push(inst.vs, val_u64(u_a % u_b));
            },
            OP_I64_SHR_S => { return push(inst.vs, val_i64(s_a >> sh)); },
            _ => {
                let res = match op {
                    OP_I64_ADD => u_a + u_b,
                    OP_I64_SUB => u_a - u_b,
                    OP_I64_MUL => u_a * u_b,
                    OP_I64_AND => u_a & u_b,
                    OP_I64_OR => u_a | u_b,
                    OP_I64_XOR => u_a ^ u_b,
                    OP_I64_SHL => u_a << sh,
                    OP_I64_SHR_U => u_a >> sh,
                    OP_I64_ROTL => core::rotl64(u_a, sh),
                    _ => core::rotr64(u_a, sh),
                };
                return push(inst.vs, val_u64(res));
            },
        }
    }
    return TrapCode.UnsupportedOpcode;
}
