// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Mutable WebAssembly sandbox execution state and shared scalar helpers.
// Decoupled from immutable validated `Module` blueprints and interpreter loops.
namespace gosling;

import std;
import binary;
import .types;
import .opcodes;
import .ir;
import .memory;
import .table;
import .stack;
import .module;
import .wasi;

const RUN_DONE:            u8 = 0;
const RUN_TRAP:            u8 = 1;
const RUN_COLD:            u8 = 2;
const RUN_GROW_REGS:       u8 = 3;
const RUN_INIT_REF_LOCALS: u8 = 4;

// Mutable sandbox execution state, decoupled from the immutable validated `Module` blueprint.
root struct Instance {
    limits:          SandboxLimits      = SandboxLimits { .. },
    mem:             Memory             = Memory { .. },
    tbl:             Table              = Table { .. },
    globals:         u64[>..]           = [],
    regs:            u64[>..]           = [],
    v128_hi:         u64[>..]           = [],
    fast_frames:     FastCallFrame[>..] = [],
    data_dropped:    bool[>..]          = [],
    elem_dropped:    bool[>..]          = [],
    vs:              ValueStack         = ValueStack { .. },
    cs:              ControlStack       = ControlStack { .. },
    call_stack:      CallStack          = CallStack { .. },
    locals:          LocalStorage       = LocalStorage { .. },
    wasi:            WasiContext        = WasiContext { .. },
    fuel_remaining:  u64                = 0,
    fuel_enabled:    bool               = true,
    is_instantiated: bool               = false,
}

// Truncated-toward-zero signed 32-bit division and remainder (W3C Wasm Section 4.3.2).
// Computed via unsigned magnitudes because Goose `%` is Euclidean.
fn wasm_div_rem_i32_s(a: i32, b: i32) -> i32, i32 {
    let neg_a = a < 0;
    let neg_b = b < 0;
    let ua: u32 = if neg_a { 0 - (a as! u32) } else { a as! u32 };
    let ub: u32 = if neg_b { 0 - (b as! u32) } else { b as! u32 };
    let q = if neg_a != neg_b { (0 - (ua / ub)) as! i32 } else { (ua / ub) as! i32 };
    let r = if neg_a { (0 - (ua % ub)) as! i32 } else { (ua % ub) as! i32 };
    return q, r;
}

// Truncated-toward-zero signed 64-bit division and remainder (W3C Wasm Section 4.3.2).
fn wasm_div_rem_i64_s(a: i64, b: i64) -> i64, i64 {
    let neg_a = a < 0;
    let neg_b = b < 0;
    let ua: u64 = if neg_a { 0 - (a as! u64) } else { a as! u64 };
    let ub: u64 = if neg_b { 0 - (b as! u64) } else { b as! u64 };
    let q = if neg_a != neg_b { (0 - (ua / ub)) as! i64 } else { (ua / ub) as! i64 };
    let r = if neg_a { (0 - (ua % ub)) as! i64 } else { (ua % ub) as! i64 };
    return q, r;
}

fn trunc_status_to_trap(rc: i32) -> TrapCode {
    if rc == 1 { return TrapCode.InvalidConversionToInteger; }
    return TrapCode.IntegerOverflow;
}

fn eval_trunc_trap(op: u8, src: u64) -> u64, TrapCode {
    let f32v = binary::f32_of_bits(src as! u32);
    let f64v = binary::f64_of_bits(src);
    match op {
        OP_I32_TRUNC_F32_S => {
            var o: i32 = 0;
            let rc = native_trunc_f32_s(f32v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o as! u32, TrapCode.None;
        },
        OP_I32_TRUNC_F32_U => {
            var o: u32 = 0;
            let rc = native_trunc_f32_u(f32v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o, TrapCode.None;
        },
        OP_I32_TRUNC_F64_S => {
            var o: i32 = 0;
            let rc = native_trunc_f64_s(f64v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o as! u32, TrapCode.None;
        },
        OP_I32_TRUNC_F64_U => {
            var o: u32 = 0;
            let rc = native_trunc_f64_u(f64v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o, TrapCode.None;
        },
        OP_I64_TRUNC_F32_S => {
            var o: i64 = 0;
            let rc = native_trunc_f32_s64(f32v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o as! u64, TrapCode.None;
        },
        OP_I64_TRUNC_F32_U => {
            var o: u64 = 0;
            let rc = native_trunc_f32_u64(f32v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o, TrapCode.None;
        },
        OP_I64_TRUNC_F64_S => {
            var o: i64 = 0;
            let rc = native_trunc_f64_s64(f64v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o as! u64, TrapCode.None;
        },
        OP_I64_TRUNC_F64_U => {
            var o: u64 = 0;
            let rc = native_trunc_f64_u64(f64v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o, TrapCode.None;
        },
        _ => { return 0, TrapCode.UnsupportedOpcode; },
    }
}

inline fn charge_fuel(fuel: u64&, cost: u8, fuel_on: bool) -> bool {
    if !fuel_on { return true; }
    let c: u64 = cost;
    if fuel < c {
        fuel = 0;
        return false;
    }
    fuel -= c;
    return true;
}

fn ensure_reg_capacity(inst: Instance&, mod: const Module&, logical_needed: i64, frame_base: i64) -> TrapCode {
    let max_regs = inst.limits.max_total_locals + inst.limits.max_value_stack;
    guard logical_needed <= max_regs else { return TrapCode.ValueStackExhausted; }
    let req_len = max(logical_needed, frame_base + MAX_FRAME_SLOTS + 8);
    if req_len > inst.regs.len {
        let next_cap = max(max(inst.regs.len * 2, req_len), 512);
        inst.regs.resize(next_cap, 0);
        if mod.uses_v128 {
            inst.v128_hi.resize(next_cap, 0);
        }
    }
    return TrapCode.None;
}
