// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// W3C WebAssembly 2.0 128-bit Fixed-Width SIMD (`0xFD`) runtime execution kernels.
// Separated from `interp_cold.goose` to keep every subsystem concise and modular.
namespace gosling;

import std;
import binary;
import core;
import .types;
import .opcodes;
import .ir;
import .memory;
import .module;
import .state;

inline fn v128_get_byte(lo: u64, hi: u64, idx: u32) -> u8 {
    if idx < 8 { return ((lo >> ((idx as u64) * 8)) & 0xFF) as! u8; }
    return ((hi >> (((idx - 8) as u64) * 8)) & 0xFF) as! u8;
}

inline fn v128_get_u16(lo: u64, hi: u64, lane: u32) -> u16 {
    if lane < 4 { return ((lo >> ((lane as u64) * 16)) & 0xFFFF) as! u16; }
    return ((hi >> (((lane - 4) as u64) * 16)) & 0xFFFF) as! u16;
}

inline fn v128_get_u32(lo: u64, hi: u64, lane: u32) -> u32 {
    if lane < 2 { return ((lo >> ((lane as u64) * 32)) & 0xFFFFFFFF) as! u32; }
    return ((hi >> (((lane - 2) as u64) * 32)) & 0xFFFFFFFF) as! u32;
}

inline fn v128_set_byte(lo: u64&, hi: u64&, lane: u32, val: u8) {
    if lane < 8 {
        let sh = (lane as u64) * 8;
        lo = (lo & (~((0xFF as u64) << sh))) | ((val as u64) << sh);
    } else {
        let sh = ((lane - 8) as u64) * 8;
        hi = (hi & (~((0xFF as u64) << sh))) | ((val as u64) << sh);
    }
}

inline fn v128_set_u16(lo: u64&, hi: u64&, lane: u32, val: u16) {
    if lane < 4 {
        let sh = (lane as u64) * 16;
        lo = (lo & (~((0xFFFF as u64) << sh))) | ((val as u64) << sh);
    } else {
        let sh = ((lane - 4) as u64) * 16;
        hi = (hi & (~((0xFFFF as u64) << sh))) | ((val as u64) << sh);
    }
}

inline fn v128_set_u32(lo: u64&, hi: u64&, lane: u32, val: u32) {
    if lane < 2 {
        let sh = (lane as u64) * 32;
        lo = (lo & (~((0xFFFFFFFF as u64) << sh))) | ((val as u64) << sh);
    } else {
        let sh = ((lane - 2) as u64) * 32;
        hi = (hi & (~((0xFFFFFFFF as u64) << sh))) | ((val as u64) << sh);
    }
}

const SWAR_LO_BYTES:  u64 = 0x0101010101010101;
const SWAR_HI_BYTES:  u64 = 0x8080808080808080;
const SWAR_LOW7_MASK: u64 = 0x7F7F7F7F7F7F7F7F;
const SWAR_PACK_MSB:  u64 = 0x0102040810204080;

// Branchless 8-lane byte equality mask via Mycroft zero-byte detection (0 loops).
inline fn lane8_eq(a: u64, b: u64) -> u64 {
    let x = a ^ b;
    let z = ((x - SWAR_LO_BYTES) & (~x)) & SWAR_HI_BYTES;
    return (z >> 7) * 0xFF;
}

// Branchless 8-lane wrapping byte add/sub via SWAR high-bit carry isolation (0 loops).
inline fn lane8_add_sub(a: u64, b: u64, is_sub: bool) -> u64 {
    if is_sub {
        let d = (a | SWAR_HI_BYTES) - (b & SWAR_LOW7_MASK);
        return d ^ ((a ^ (~b)) & SWAR_HI_BYTES);
    }
    let s = (a & SWAR_LOW7_MASK) + (b & SWAR_LOW7_MASK);
    return s ^ ((a ^ b) & SWAR_HI_BYTES);
}

fn lane16_arith(a: u64, b: u64, sub_op: u32) -> u64 {
    let a0 = (a & 0xFFFF) as! u16;
    let b0 = (b & 0xFFFF) as! u16;
    let a1 = ((a >> 16) & 0xFFFF) as! u16;
    let b1 = ((b >> 16) & 0xFFFF) as! u16;
    let a2 = ((a >> 32) & 0xFFFF) as! u16;
    let b2 = ((b >> 32) & 0xFFFF) as! u16;
    let a3 = ((a >> 48) & 0xFFFF) as! u16;
    let b3 = ((b >> 48) & 0xFFFF) as! u16;
    if sub_op == OP_SIMD_I16X8_ADD {
        return (a0 + b0) | (((a1 + b1) as u64) << 16)
            | (((a2 + b2) as u64) << 32) | (((a3 + b3) as u64) << 48);
    }
    if sub_op == OP_SIMD_I16X8_SUB {
        return (a0 - b0) | (((a1 - b1) as u64) << 16)
            | (((a2 - b2) as u64) << 32) | (((a3 - b3) as u64) << 48);
    }
    return (a0 * b0) | (((a1 * b1) as u64) << 16)
        | (((a2 * b2) as u64) << 32) | (((a3 * b3) as u64) << 48);
}

// Branchless 16-byte all-nonzero check via Mycroft SWAR zero-byte test (0 loops).
inline fn v128_i8x16_all_true(lo: u64, hi: u64) -> u32 {
    let has_zero = (((lo - SWAR_LO_BYTES) & (~lo)) | ((hi - SWAR_LO_BYTES) & (~hi))) & SWAR_HI_BYTES;
    return if has_zero == 0 { 1 } else { 0 };
}

// Branchless 16-byte MSB bitmask extraction via SWAR magic multiplication (0 loops).
inline fn v128_i8x16_bitmask(lo: u64, hi: u64) -> u32 {
    let ml = (((lo & SWAR_HI_BYTES) >> 7) * SWAR_PACK_MSB) >> 56;
    let mh = (((hi & SWAR_HI_BYTES) >> 7) * SWAR_PACK_MSB) >> 56;
    return (ml as! u32) | ((mh as! u32) << 8);
}

fn v128_i32x4_all_true(lo: u64, hi: u64) -> u32 {
    if (lo as! u32) == 0 || ((lo >> 32) as! u32) == 0 || (hi as! u32) == 0 || ((hi >> 32) as! u32) == 0 {
        return 0;
    }
    return 1;
}

fn v128_i32x4_bitmask(lo: u64, hi: u64) -> u32 {
    var m: u32 = 0;
    if ((lo >> 31) & 1) != 0 { m |= 1; }
    if ((lo >> 63) & 1) != 0 { m |= 2; }
    if ((hi >> 31) & 1) != 0 { m |= 4; }
    if ((hi >> 63) & 1) != 0 { m |= 8; }
    return m;
}

fn v128_shuffle(alo: u64, ahi: u64, blo: u64, bhi: u64, mlo: u64, mhi: u64) -> u64, u64 {
    var olo: u64 = 0;
    var ohi: u64 = 0;
    for i in 16 {
        let sel = v128_get_byte(mlo, mhi, i as! u32);
        let b = if sel < 16 { v128_get_byte(alo, ahi, sel) } else { v128_get_byte(blo, bhi, sel - 16) };
        v128_set_byte(olo, ohi, i as! u32, b);
    }
    return olo, ohi;
}

// W3C spec: any lane index >= 16 (including 16..127 and 128..255) MUST produce 0.
fn v128_swizzle(alo: u64, ahi: u64, blo: u64, bhi: u64) -> u64, u64 {
    var olo: u64 = 0;
    var ohi: u64 = 0;
    for i in 16 {
        let sel = v128_get_byte(blo, bhi, i as! u32);
        let b: u8 = if sel < 16 { v128_get_byte(alo, ahi, sel) } else { 0 };
        v128_set_byte(olo, ohi, i as! u32, b);
    }
    return olo, ohi;
}

fn eval_i32_lane_unary(u: u32, sub: u32) -> u32 {
    return match sub {
        OP_SIMD_I32X4_ABS => if (u & 0x80000000) != 0 { 0 - u } else { u },
        OP_SIMD_I32X4_NEG => 0 - u,
        OP_SIMD_F32X4_ABS => u & 0x7FFFFFFF,
        OP_SIMD_F32X4_NEG => u ^ 0x80000000,
        OP_SIMD_F32X4_SQRT => binary::bits_of_f32(native_f32_sqrt(binary::f32_of_bits(u))),
        OP_SIMD_I32X4_TRUNC_SAT_F_S => native_trunc_sat_f32_s(binary::f32_of_bits(u)) as! u32,
        OP_SIMD_I32X4_TRUNC_SAT_F_U => native_trunc_sat_f32_u(binary::f32_of_bits(u)),
        OP_SIMD_F32X4_CONVERT_I_S => binary::bits_of_f32(u as! i32),
        _ => binary::bits_of_f32(u),
    };
}

fn eval_i32_lane_binary(ua: u32, ub: u32, sub: u32) -> u32 {
    let sa = ua as! i32;
    let sb = ub as! i32;
    return match sub {
        OP_SIMD_I32X4_ADD => ua + ub,
        OP_SIMD_I32X4_SUB => ua - ub,
        OP_SIMD_I32X4_MUL => ua * ub,
        OP_SIMD_I32X4_MIN_S => if sa < sb { ua } else { ub },
        OP_SIMD_I32X4_MIN_U => if ua < ub { ua } else { ub },
        OP_SIMD_I32X4_MAX_S => if sa > sb { ua } else { ub },
        OP_SIMD_I32X4_MAX_U => if ua > ub { ua } else { ub },
        OP_SIMD_I32X4_SHL => ua << (ub & 31),
        OP_SIMD_I32X4_SHR_S => (sa >> (ub & 31)) as! u32,
        OP_SIMD_I32X4_SHR_U => ua >> (ub & 31),
        OP_SIMD_I32X4_EQ => if ua == ub { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_NE => if ua != ub { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_LT_S => if sa < sb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_LT_U => if ua < ub { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_GT_S => if sa > sb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_GT_U => if ua > ub { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_LE_S => if sa <= sb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_LE_U => if ua <= ub { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_GE_S => if sa >= sb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_I32X4_GE_U => if ua >= ub { 0xFFFFFFFF } else { 0 },
        _ => eval_f32_lane_binary(ua, ub, sub),
    };
}

fn eval_f32_lane_binary(ua: u32, ub: u32, sub: u32) -> u32 {
    let fa = binary::f32_of_bits(ua);
    let fb = binary::f32_of_bits(ub);
    return match sub {
        OP_SIMD_F32X4_ADD => binary::bits_of_f32(fa + fb),
        OP_SIMD_F32X4_SUB => binary::bits_of_f32(fa - fb),
        OP_SIMD_F32X4_MUL => binary::bits_of_f32(fa * fb),
        OP_SIMD_F32X4_DIV => binary::bits_of_f32(fa / fb),
        OP_SIMD_F32X4_MIN => binary::bits_of_f32(native_f32_min(fa, fb)),
        OP_SIMD_F32X4_MAX => binary::bits_of_f32(native_f32_max(fa, fb)),
        OP_SIMD_F32X4_EQ => if fa == fb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_F32X4_NE => if fa != fb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_F32X4_LT => if fa < fb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_F32X4_GT => if fa > fb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_F32X4_LE => if fa <= fb { 0xFFFFFFFF } else { 0 },
        _ => if fa >= fb { 0xFFFFFFFF } else { 0 },
    };
}

fn eval_f64_lane_unary(u: u64, sub: u32) -> u64 {
    return match sub {
        OP_SIMD_F64X2_ABS => u & 0x7FFFFFFFFFFFFFFF,
        OP_SIMD_F64X2_NEG => u ^ 0x8000000000000000,
        _ => binary::bits_of_f64(native_f64_sqrt(binary::f64_of_bits(u))),
    };
}

fn eval_f64_lane_binary(ua: u64, ub: u64, sub: u32) -> u64 {
    let fa = binary::f64_of_bits(ua);
    let fb = binary::f64_of_bits(ub);
    return match sub {
        OP_SIMD_F64X2_ADD => binary::bits_of_f64(fa + fb),
        OP_SIMD_F64X2_SUB => binary::bits_of_f64(fa - fb),
        OP_SIMD_F64X2_MUL => binary::bits_of_f64(fa * fb),
        OP_SIMD_F64X2_DIV => binary::bits_of_f64(fa / fb),
        OP_SIMD_F64X2_MIN => binary::bits_of_f64(native_f64_min(fa, fb)),
        OP_SIMD_F64X2_MAX => binary::bits_of_f64(native_f64_max(fa, fb)),
        OP_SIMD_F64X2_EQ => if fa == fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_NE => if fa != fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_LT => if fa < fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_GT => if fa > fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_LE => if fa <= fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        _ => if fa >= fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
    };
}

fn pack_u32_pair(w0: u32, w1: u32) -> u64 {
    return w0 | ((w1 as u64) << 32);
}

fn exec_simd_lane(fregs: u64[:], fhi: u64[:], ins: IrInstr, sub: u32, lane: u32) -> TrapCode {
    let alo = fregs[ins.r1];
    let ahi = fhi[ins.r1];
    let blo = fregs[ins.r2];
    match sub {
        OP_SIMD_I8X16_EXTRACT_S => {
            let s: i32 = v128_get_byte(alo, ahi, lane) as! i8;
            fregs[ins.r0] = s as! u32;
            return TrapCode.None;
        },
        OP_SIMD_I8X16_EXTRACT_U => { fregs[ins.r0] = v128_get_byte(alo, ahi, lane); return TrapCode.None; },
        OP_SIMD_I16X8_EXTRACT_S => {
            let s: i32 = v128_get_u16(alo, ahi, lane) as! i16;
            fregs[ins.r0] = s as! u32;
            return TrapCode.None;
        },
        OP_SIMD_I16X8_EXTRACT_U => { fregs[ins.r0] = v128_get_u16(alo, ahi, lane); return TrapCode.None; },
        OP_SIMD_I32X4_EXTRACT, OP_SIMD_F32X4_EXTRACT => {
            fregs[ins.r0] = v128_get_u32(alo, ahi, lane);
            return TrapCode.None;
        },
        OP_SIMD_I64X2_EXTRACT, OP_SIMD_F64X2_EXTRACT => {
            fregs[ins.r0] = if lane == 0 { alo } else { ahi };
            return TrapCode.None;
        },
        _ => {},
    }
    var olo = alo;
    var ohi = ahi;
    match sub {
        OP_SIMD_I8X16_REPLACE => { v128_set_byte(olo, ohi, lane, (blo & 0xFF) as! u8); },
        OP_SIMD_I16X8_REPLACE => { v128_set_u16(olo, ohi, lane, (blo & 0xFFFF) as! u16); },
        OP_SIMD_I32X4_REPLACE, OP_SIMD_F32X4_REPLACE => { v128_set_u32(olo, ohi, lane, blo as! u32); },
        OP_SIMD_I64X2_REPLACE, OP_SIMD_F64X2_REPLACE => {
            if lane == 0 { olo = blo; } else { ohi = blo; }
        },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
    fregs[ins.r0] = olo;
    fhi[ins.r0] = ohi;
    return TrapCode.None;
}

fn exec_cold_simd(inst: Instance&, mod: const Module&, fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    guard fp <= inst.v128_hi.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
    let fhi = inst.v128_hi[fp..fp + MAX_FRAME_SLOTS];

    if ins.op == IrOp.V128Load {
        let eff = (fregs[ins.r1] as! u32) as u64 + ins.imm;
        let lo, hi, tr = load_v128(inst.mem, eff);
        guard tr == TrapCode.None else { return tr; }
        fregs[ins.r0] = lo;
        fhi[ins.r0] = hi;
        return TrapCode.None;
    }
    if ins.op == IrOp.V128Store {
        let eff = (fregs[ins.r1] as! u32) as u64 + ins.imm;
        return store_v128(inst.mem, eff, fregs[ins.r2], fhi[ins.r2]);
    }
    if ins.op == IrOp.V128Const {
        let ci: i64 = ins.imm;
        guard ci >= 0 && ci <= mod.const64.len - 2 else { return TrapCode.UnsupportedOpcode; }
        fregs[ins.r0] = mod.const64[ci];
        fhi[ins.r0] = mod.const64[ci + 1];
        return TrapCode.None;
    }
    if ins.op == IrOp.SimdShuffle {
        let ci: i64 = ins.imm;
        guard ci >= 0 && ci <= mod.const64.len - 2 else { return TrapCode.UnsupportedOpcode; }
        let olo, ohi = v128_shuffle(
            fregs[ins.r1], fhi[ins.r1], fregs[ins.r2], fhi[ins.r2], mod.const64[ci], mod.const64[ci + 1],
        );
        fregs[ins.r0] = olo;
        fhi[ins.r0] = ohi;
        return TrapCode.None;
    }
    if ins.op == IrOp.SimdBitselect {
        let rc = ins.imm as! u8;
        let clo = fregs[rc];
        let chi = fhi[rc];
        fregs[ins.r0] = (fregs[ins.r1] & clo) | (fregs[ins.r2] & (~clo));
        fhi[ins.r0] = (fhi[ins.r1] & chi) | (fhi[ins.r2] & (~chi));
        return TrapCode.None;
    }

    let sub = ins.imm & 0xFFFF;
    let lane = ins.imm >> 16;
    if sub >= OP_SIMD_I8X16_EXTRACT_S && sub <= OP_SIMD_F64X2_REPLACE {
        return exec_simd_lane(fregs, fhi, ins, sub, lane);
    }

    let alo = fregs[ins.r1];
    let ahi = fhi[ins.r1];
    let blo = fregs[ins.r2];
    let bhi = fhi[ins.r2];
    var lo: u64 = 0;
    var hi: u64 = 0;

    match sub {
        OP_SIMD_V128_ANY_TRUE => { fregs[ins.r0] = if alo != 0 || ahi != 0 { 1 } else { 0 }; return TrapCode.None; },
        OP_SIMD_I8X16_ALL_TRUE => { fregs[ins.r0] = v128_i8x16_all_true(alo, ahi); return TrapCode.None; },
        OP_SIMD_I8X16_BITMASK => { fregs[ins.r0] = v128_i8x16_bitmask(alo, ahi); return TrapCode.None; },
        OP_SIMD_I32X4_ALL_TRUE => { fregs[ins.r0] = v128_i32x4_all_true(alo, ahi); return TrapCode.None; },
        OP_SIMD_I32X4_BITMASK => { fregs[ins.r0] = v128_i32x4_bitmask(alo, ahi); return TrapCode.None; },
        OP_SIMD_I8X16_SPLAT => {
            let b = alo & 0xFF;
            let w = b | (b << 8) | (b << 16) | (b << 24) | (b << 32) | (b << 40) | (b << 48) | (b << 56);
            lo = w;
            hi = w;
        },
        OP_SIMD_I16X8_SPLAT => {
            let w16 = alo & 0xFFFF;
            let w = w16 | (w16 << 16) | (w16 << 32) | (w16 << 48);
            lo = w;
            hi = w;
        },
        OP_SIMD_I32X4_SPLAT, OP_SIMD_F32X4_SPLAT => {
            let u: u64 = alo as! u32;
            lo = u | (u << 32);
            hi = lo;
        },
        OP_SIMD_I64X2_SPLAT, OP_SIMD_F64X2_SPLAT => { lo = alo; hi = alo; },
        OP_SIMD_I8X16_SWIZZLE => {
            let olo, ohi = v128_swizzle(alo, ahi, blo, bhi);
            lo = olo;
            hi = ohi;
        },
        OP_SIMD_V128_NOT => { lo = ~alo; hi = ~ahi; },
        OP_SIMD_V128_AND => { lo = alo & blo; hi = ahi & bhi; },
        OP_SIMD_V128_ANDNOT => { lo = alo & (~blo); hi = ahi & (~bhi); },
        OP_SIMD_V128_OR => { lo = alo | blo; hi = ahi | bhi; },
        OP_SIMD_V128_XOR => { lo = alo ^ blo; hi = ahi ^ bhi; },
        OP_SIMD_I8X16_EQ => { lo = lane8_eq(alo, blo); hi = lane8_eq(ahi, bhi); },
        OP_SIMD_I8X16_NE => { lo = ~lane8_eq(alo, blo); hi = ~lane8_eq(ahi, bhi); },
        OP_SIMD_I8X16_ADD => { lo = lane8_add_sub(alo, blo, false); hi = lane8_add_sub(ahi, bhi, false); },
        OP_SIMD_I8X16_SUB => { lo = lane8_add_sub(alo, blo, true); hi = lane8_add_sub(ahi, bhi, true); },
        OP_SIMD_I16X8_ADD, OP_SIMD_I16X8_SUB, OP_SIMD_I16X8_MUL => {
            lo = lane16_arith(alo, blo, sub);
            hi = lane16_arith(ahi, bhi, sub);
        },
        OP_SIMD_I64X2_ADD => { lo = alo + blo; hi = ahi + bhi; },
        OP_SIMD_I64X2_SUB => { lo = alo - blo; hi = ahi - bhi; },
        OP_SIMD_I32X4_ABS, OP_SIMD_I32X4_NEG, OP_SIMD_F32X4_ABS, OP_SIMD_F32X4_NEG, OP_SIMD_F32X4_SQRT,
        OP_SIMD_I32X4_TRUNC_SAT_F_S, OP_SIMD_I32X4_TRUNC_SAT_F_U,
        OP_SIMD_F32X4_CONVERT_I_S, OP_SIMD_F32X4_CONVERT_I_U => {
            lo = pack_u32_pair(
                eval_i32_lane_unary(alo as! u32, sub),
                eval_i32_lane_unary((alo >> 32) as! u32, sub),
            );
            hi = pack_u32_pair(
                eval_i32_lane_unary(ahi as! u32, sub),
                eval_i32_lane_unary((ahi >> 32) as! u32, sub),
            );
        },
        OP_SIMD_I32X4_SHL, OP_SIMD_I32X4_SHR_S, OP_SIMD_I32X4_SHR_U => {
            let sh = blo as! u32;
            lo = pack_u32_pair(
                eval_i32_lane_binary(alo as! u32, sh, sub),
                eval_i32_lane_binary((alo >> 32) as! u32, sh, sub),
            );
            hi = pack_u32_pair(
                eval_i32_lane_binary(ahi as! u32, sh, sub),
                eval_i32_lane_binary((ahi >> 32) as! u32, sh, sub),
            );
        },
        OP_SIMD_I32X4_EQ, OP_SIMD_I32X4_NE, OP_SIMD_I32X4_LT_S, OP_SIMD_I32X4_LT_U,
        OP_SIMD_I32X4_GT_S, OP_SIMD_I32X4_GT_U, OP_SIMD_I32X4_LE_S, OP_SIMD_I32X4_LE_U,
        OP_SIMD_I32X4_GE_S, OP_SIMD_I32X4_GE_U,
        OP_SIMD_I32X4_ADD, OP_SIMD_I32X4_SUB, OP_SIMD_I32X4_MUL,
        OP_SIMD_I32X4_MIN_S, OP_SIMD_I32X4_MIN_U, OP_SIMD_I32X4_MAX_S, OP_SIMD_I32X4_MAX_U,
        OP_SIMD_F32X4_EQ, OP_SIMD_F32X4_NE, OP_SIMD_F32X4_LT, OP_SIMD_F32X4_GT, OP_SIMD_F32X4_LE, OP_SIMD_F32X4_GE,
        OP_SIMD_F32X4_ADD, OP_SIMD_F32X4_SUB, OP_SIMD_F32X4_MUL, OP_SIMD_F32X4_DIV,
        OP_SIMD_F32X4_MIN, OP_SIMD_F32X4_MAX => {
            lo = pack_u32_pair(
                eval_i32_lane_binary(alo as! u32, blo as! u32, sub),
                eval_i32_lane_binary((alo >> 32) as! u32, (blo >> 32) as! u32, sub),
            );
            hi = pack_u32_pair(
                eval_i32_lane_binary(ahi as! u32, bhi as! u32, sub),
                eval_i32_lane_binary((ahi >> 32) as! u32, (bhi >> 32) as! u32, sub),
            );
        },
        OP_SIMD_F64X2_ABS, OP_SIMD_F64X2_NEG, OP_SIMD_F64X2_SQRT => {
            lo = eval_f64_lane_unary(alo, sub);
            hi = eval_f64_lane_unary(ahi, sub);
        },
        OP_SIMD_F64X2_EQ, OP_SIMD_F64X2_NE, OP_SIMD_F64X2_LT, OP_SIMD_F64X2_GT, OP_SIMD_F64X2_LE, OP_SIMD_F64X2_GE,
        OP_SIMD_F64X2_ADD, OP_SIMD_F64X2_SUB, OP_SIMD_F64X2_MUL, OP_SIMD_F64X2_DIV,
        OP_SIMD_F64X2_MIN, OP_SIMD_F64X2_MAX => {
            lo = eval_f64_lane_binary(alo, blo, sub);
            hi = eval_f64_lane_binary(ahi, bhi, sub);
        },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
    fregs[ins.r0] = lo;
    fhi[ins.r0] = hi;
    return TrapCode.None;
}
