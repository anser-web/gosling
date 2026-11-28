// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// W3C WebAssembly 2.0 128-bit Fixed-Width SIMD (`0xFD`) runtime execution kernels.
// Covers all 236 official Wasm 2.0 SIMD opcodes plus `v128` select and globals.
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

inline fn pack_u32_pair(w0: u32, w1: u32) -> u64 {
    return w0 | ((w1 as u64) << 32);
}

inline fn sat_i8(v: i32) -> u8 {
    if v < -128 { return 0x80; }
    if v > 127 { return 0x7F; }
    return (v as! i8) as! u8;
}

inline fn sat_u8(v: i32) -> u8 {
    if v < 0 { return 0; }
    if v > 255 { return 0xFF; }
    return v as! u8;
}

inline fn sat_i16(v: i32) -> u16 {
    if v < -32768 { return 0x8000; }
    if v > 32767 { return 0x7FFF; }
    return (v as! i16) as! u16;
}

inline fn sat_u16(v: i32) -> u16 {
    if v < 0 { return 0; }
    if v > 65535 { return 0xFFFF; }
    return v as! u16;
}

const SWAR_LO_BYTES:  u64 = 0x0101010101010101;
const SWAR_HI_BYTES:  u64 = 0x8080808080808080;
const SWAR_LOW7_MASK: u64 = 0x7F7F7F7F7F7F7F7F;
const SWAR_PACK_MSB:  u64 = 0x0102040810204080;

// Branchless borrow-free 8-lane byte equality mask (0 loops, exact for all 2^128 inputs).
inline fn lane8_eq(a: u64, b: u64) -> u64 {
    let x = a ^ b;
    let t = (x & SWAR_LOW7_MASK) + SWAR_LOW7_MASK;
    let z = ~(t | x | SWAR_LOW7_MASK);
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

fn v128_i16x8_all_true(lo: u64, hi: u64) -> u32 {
    for k in 8 {
        if v128_get_u16(lo, hi, k as! u32) == 0 { return 0; }
    }
    return 1;
}

fn v128_i16x8_bitmask(lo: u64, hi: u64) -> u32 {
    var m: u32 = 0;
    for k in 8 {
        let u = v128_get_u16(lo, hi, k as! u32);
        if (u & 0x8000) != 0 { m |= (1 as u32) << (k as! u32); }
    }
    return m;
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

fn eval_i8_lane_unary(u: u8, sub: u32) -> u8 {
    return match sub {
        OP_SIMD_I8X16_ABS => if (u & 0x80) != 0 { 0 - u } else { u },
        OP_SIMD_I8X16_NEG => 0 - u,
        _ => popcount(u) as! u8,
    };
}

fn eval_i8_lane_binary(ua: u8, ub: u8, sub: u32) -> u8 {
    let sa: i32 = ua as! i8;
    let sb: i32 = ub as! i8;
    return match sub {
        OP_SIMD_I8X16_LT_S => if sa < sb { 0xFF } else { 0 },
        OP_SIMD_I8X16_LT_U => if ua < ub { 0xFF } else { 0 },
        OP_SIMD_I8X16_GT_S => if sa > sb { 0xFF } else { 0 },
        OP_SIMD_I8X16_GT_U => if ua > ub { 0xFF } else { 0 },
        OP_SIMD_I8X16_LE_S => if sa <= sb { 0xFF } else { 0 },
        OP_SIMD_I8X16_LE_U => if ua <= ub { 0xFF } else { 0 },
        OP_SIMD_I8X16_GE_S => if sa >= sb { 0xFF } else { 0 },
        OP_SIMD_I8X16_GE_U => if ua >= ub { 0xFF } else { 0 },
        OP_SIMD_I8X16_SHL => ((ua as u32) << (ub & 7)) as! u8,
        OP_SIMD_I8X16_SHR_S => (sa >> (ub & 7)) as! u8,
        OP_SIMD_I8X16_SHR_U => ((ua as u32) >> (ub & 7)) as! u8,
        OP_SIMD_I8X16_ADD_SAT_S => sat_i8(sa + sb),
        OP_SIMD_I8X16_ADD_SAT_U => sat_u8((ua as i32) + ub),
        OP_SIMD_I8X16_SUB_SAT_S => sat_i8(sa - sb),
        OP_SIMD_I8X16_SUB_SAT_U => if ua > ub { ua - ub } else { 0 },
        OP_SIMD_I8X16_MIN_S => if sa < sb { ua } else { ub },
        OP_SIMD_I8X16_MIN_U => if ua < ub { ua } else { ub },
        OP_SIMD_I8X16_MAX_S => if sa > sb { ua } else { ub },
        OP_SIMD_I8X16_MAX_U => if ua > ub { ua } else { ub },
        _ => (((ua as u32) + ub + 1) >> 1) as! u8,
    };
}

fn eval_i16_lane_unary(u: u16, sub: u32) -> u16 {
    if sub == OP_SIMD_I16X8_ABS {
        return if (u & 0x8000) != 0 { 0 - u } else { u };
    }
    return 0 - u;
}

fn eval_i16_lane_binary(ua: u16, ub: u16, sub: u32) -> u16 {
    let sa: i32 = ua as! i16;
    let sb: i32 = ub as! i16;
    return match sub {
        OP_SIMD_I16X8_EQ => if ua == ub { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_NE => if ua != ub { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_LT_S => if sa < sb { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_LT_U => if ua < ub { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_GT_S => if sa > sb { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_GT_U => if ua > ub { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_LE_S => if sa <= sb { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_LE_U => if ua <= ub { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_GE_S => if sa >= sb { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_GE_U => if ua >= ub { 0xFFFF } else { 0 },
        OP_SIMD_I16X8_SHL => ((ua as u32) << (ub & 15)) as! u16,
        OP_SIMD_I16X8_SHR_S => (sa >> (ub & 15)) as! u16,
        OP_SIMD_I16X8_SHR_U => ((ua as u32) >> (ub & 15)) as! u16,
        OP_SIMD_I16X8_ADD => ua + ub,
        OP_SIMD_I16X8_SUB => ua - ub,
        OP_SIMD_I16X8_MUL => ua * ub,
        OP_SIMD_I16X8_ADD_SAT_S => sat_i16(sa + sb),
        OP_SIMD_I16X8_ADD_SAT_U => sat_u16((ua as i32) + ub),
        OP_SIMD_I16X8_SUB_SAT_S => sat_i16(sa - sb),
        OP_SIMD_I16X8_SUB_SAT_U => if ua > ub { ua - ub } else { 0 },
        OP_SIMD_I16X8_MIN_S => if sa < sb { ua } else { ub },
        OP_SIMD_I16X8_MIN_U => if ua < ub { ua } else { ub },
        OP_SIMD_I16X8_MAX_S => if sa > sb { ua } else { ub },
        OP_SIMD_I16X8_MAX_U => if ua > ub { ua } else { ub },
        OP_SIMD_I16X8_Q15MULR_SAT_S => sat_i16((sa * sb + 0x4000) >> 15),
        _ => (((ua as u32) + ub + 1) >> 1) as! u16,
    };
}

fn eval_i32_lane_unary(u: u32, sub: u32) -> u32 {
    return match sub {
        OP_SIMD_I32X4_ABS => if (u & 0x80000000) != 0 { 0 - u } else { u },
        OP_SIMD_I32X4_NEG => 0 - u,
        OP_SIMD_F32X4_ABS => u & 0x7FFFFFFF,
        OP_SIMD_F32X4_NEG => u ^ 0x80000000,
        OP_SIMD_F32X4_CEIL => binary::bits_of_f32(native_f32_ceil(binary::f32_of_bits(u))),
        OP_SIMD_F32X4_FLOOR => binary::bits_of_f32(native_f32_floor(binary::f32_of_bits(u))),
        OP_SIMD_F32X4_TRUNC => binary::bits_of_f32(native_f32_trunc(binary::f32_of_bits(u))),
        OP_SIMD_F32X4_NEAREST => binary::bits_of_f32(native_f32_nearest(binary::f32_of_bits(u))),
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
        OP_SIMD_F32X4_PMIN => if fb < fa { ub } else { ua },
        OP_SIMD_F32X4_PMAX => if fa < fb { ub } else { ua },
        OP_SIMD_F32X4_EQ => if fa == fb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_F32X4_NE => if fa != fb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_F32X4_LT => if fa < fb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_F32X4_GT => if fa > fb { 0xFFFFFFFF } else { 0 },
        OP_SIMD_F32X4_LE => if fa <= fb { 0xFFFFFFFF } else { 0 },
        _ => if fa >= fb { 0xFFFFFFFF } else { 0 },
    };
}

fn eval_i64_lane_unary(u: u64, sub: u32) -> u64 {
    return match sub {
        OP_SIMD_I64X2_ABS => if (u & 0x8000000000000000) != 0 { 0 - u } else { u },
        OP_SIMD_I64X2_NEG => 0 - u,
        OP_SIMD_F64X2_ABS => u & 0x7FFFFFFFFFFFFFFF,
        OP_SIMD_F64X2_NEG => u ^ 0x8000000000000000,
        OP_SIMD_F64X2_CEIL => binary::bits_of_f64(native_f64_ceil(binary::f64_of_bits(u))),
        OP_SIMD_F64X2_FLOOR => binary::bits_of_f64(native_f64_floor(binary::f64_of_bits(u))),
        OP_SIMD_F64X2_TRUNC => binary::bits_of_f64(native_f64_trunc(binary::f64_of_bits(u))),
        OP_SIMD_F64X2_NEAREST => binary::bits_of_f64(native_f64_nearest(binary::f64_of_bits(u))),
        _ => binary::bits_of_f64(native_f64_sqrt(binary::f64_of_bits(u))),
    };
}

fn eval_i64_lane_binary(ua: u64, ub: u64, sub: u32) -> u64 {
    let sa = ua as! i64;
    let sb = ub as! i64;
    let fa = binary::f64_of_bits(ua);
    let fb = binary::f64_of_bits(ub);
    return match sub {
        OP_SIMD_I64X2_ADD => ua + ub,
        OP_SIMD_I64X2_SUB => ua - ub,
        OP_SIMD_I64X2_MUL => ua * ub,
        OP_SIMD_I64X2_SHL => ua << (ub & 63),
        OP_SIMD_I64X2_SHR_S => (sa >> ((ub & 63) as! i64)) as! u64,
        OP_SIMD_I64X2_SHR_U => ua >> (ub & 63),
        OP_SIMD_I64X2_EQ => if ua == ub { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_I64X2_NE => if ua != ub { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_I64X2_LT_S => if sa < sb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_I64X2_GT_S => if sa > sb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_I64X2_LE_S => if sa <= sb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_I64X2_GE_S => if sa >= sb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_ADD => binary::bits_of_f64(fa + fb),
        OP_SIMD_F64X2_SUB => binary::bits_of_f64(fa - fb),
        OP_SIMD_F64X2_MUL => binary::bits_of_f64(fa * fb),
        OP_SIMD_F64X2_DIV => binary::bits_of_f64(fa / fb),
        OP_SIMD_F64X2_MIN => binary::bits_of_f64(native_f64_min(fa, fb)),
        OP_SIMD_F64X2_MAX => binary::bits_of_f64(native_f64_max(fa, fb)),
        OP_SIMD_F64X2_PMIN => if fb < fa { ub } else { ua },
        OP_SIMD_F64X2_PMAX => if fa < fb { ub } else { ua },
        OP_SIMD_F64X2_EQ => if fa == fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_NE => if fa != fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_LT => if fa < fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_GT => if fa > fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        OP_SIMD_F64X2_LE => if fa <= fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
        _ => if fa >= fb { 0xFFFFFFFFFFFFFFFF } else { 0 },
    };
}

// Handles all cross-width SIMD operations: narrow, extend, extadd_pairwise, extmul, dot, and f32/f64/i32 casts.
fn eval_simd_cross_width(alo: u64, ahi: u64, blo: u64, bhi: u64, sub: u32) -> u64, u64, bool {
    var olo: u64 = 0;
    var ohi: u64 = 0;
    match sub {
        OP_SIMD_I8X16_NARROW_I16_S, OP_SIMD_I8X16_NARROW_I16_U => {
            let is_s = sub == OP_SIMD_I8X16_NARROW_I16_S;
            for k in 8 {
                let va: i32 = v128_get_u16(alo, ahi, k as! u32) as! i16;
                let vb: i32 = v128_get_u16(blo, bhi, k as! u32) as! i16;
                v128_set_byte(olo, ohi, k as! u32, if is_s { sat_i8(va) } else { sat_u8(va) });
                v128_set_byte(olo, ohi, (k + 8) as! u32, if is_s { sat_i8(vb) } else { sat_u8(vb) });
            }
        },
        OP_SIMD_I16X8_NARROW_I32_S, OP_SIMD_I16X8_NARROW_I32_U => {
            let is_s = sub == OP_SIMD_I16X8_NARROW_I32_S;
            for k in 4 {
                let va = v128_get_u32(alo, ahi, k as! u32) as! i32;
                let vb = v128_get_u32(blo, bhi, k as! u32) as! i32;
                v128_set_u16(olo, ohi, k as! u32, if is_s { sat_i16(va) } else { sat_u16(va) });
                v128_set_u16(olo, ohi, (k + 4) as! u32, if is_s { sat_i16(vb) } else { sat_u16(vb) });
            }
        },
        OP_SIMD_I16X8_EXTEND_LO_I8_S, OP_SIMD_I16X8_EXTEND_HI_I8_S,
        OP_SIMD_I16X8_EXTEND_LO_I8_U, OP_SIMD_I16X8_EXTEND_HI_I8_U => {
            let is_hi = sub == OP_SIMD_I16X8_EXTEND_HI_I8_S || sub == OP_SIMD_I16X8_EXTEND_HI_I8_U;
            let is_s = sub == OP_SIMD_I16X8_EXTEND_LO_I8_S || sub == OP_SIMD_I16X8_EXTEND_HI_I8_S;
            let base: u32 = if is_hi { 8 } else { 0 };
            for k in 8 {
                let b = v128_get_byte(alo, ahi, base + (k as! u32));
                let w: u16 = if is_s { (b as! i8) as! u16 } else { b };
                v128_set_u16(olo, ohi, k as! u32, w);
            }
        },
        OP_SIMD_I32X4_EXTEND_LO_I16_S, OP_SIMD_I32X4_EXTEND_HI_I16_S,
        OP_SIMD_I32X4_EXTEND_LO_I16_U, OP_SIMD_I32X4_EXTEND_HI_I16_U => {
            let is_hi = sub == OP_SIMD_I32X4_EXTEND_HI_I16_S || sub == OP_SIMD_I32X4_EXTEND_HI_I16_U;
            let is_s = sub == OP_SIMD_I32X4_EXTEND_LO_I16_S || sub == OP_SIMD_I32X4_EXTEND_HI_I16_S;
            let base: u32 = if is_hi { 4 } else { 0 };
            for k in 4 {
                let h = v128_get_u16(alo, ahi, base + (k as! u32));
                let w: u32 = if is_s { (h as! i16) as! u32 } else { h };
                v128_set_u32(olo, ohi, k as! u32, w);
            }
        },
        OP_SIMD_I64X2_EXTEND_LO_I32_S, OP_SIMD_I64X2_EXTEND_HI_I32_S,
        OP_SIMD_I64X2_EXTEND_LO_I32_U, OP_SIMD_I64X2_EXTEND_HI_I32_U => {
            let is_hi = sub == OP_SIMD_I64X2_EXTEND_HI_I32_S || sub == OP_SIMD_I64X2_EXTEND_HI_I32_U;
            let is_s = sub == OP_SIMD_I64X2_EXTEND_LO_I32_S || sub == OP_SIMD_I64X2_EXTEND_HI_I32_S;
            let src = if is_hi { ahi } else { alo };
            let w0 = src as! u32;
            let w1 = (src >> 32) as! u32;
            olo = if is_s { (w0 as! i32) as! u64 } else { w0 };
            ohi = if is_s { (w1 as! i32) as! u64 } else { w1 };
        },
        OP_SIMD_I16X8_EXTADD_PW_I8_S, OP_SIMD_I16X8_EXTADD_PW_I8_U => {
            let is_s = sub == OP_SIMD_I16X8_EXTADD_PW_I8_S;
            for k in 8 {
                let b0 = v128_get_byte(alo, ahi, (k as! u32) * 2);
                let b1 = v128_get_byte(alo, ahi, (k as! u32) * 2 + 1);
                let s = if is_s { ((b0 as! i8) as i32) + (b1 as! i8) } else { (b0 as i32) + b1 };
                v128_set_u16(olo, ohi, k as! u32, s as! u16);
            }
        },
        OP_SIMD_I32X4_EXTADD_PW_I16_S, OP_SIMD_I32X4_EXTADD_PW_I16_U => {
            let is_s = sub == OP_SIMD_I32X4_EXTADD_PW_I16_S;
            for k in 4 {
                let h0 = v128_get_u16(alo, ahi, (k as! u32) * 2);
                let h1 = v128_get_u16(alo, ahi, (k as! u32) * 2 + 1);
                let s: u32 = if is_s {
                    (((h0 as! i16) as i32) + (h1 as! i16)) as! u32
                } else {
                    (h0 as u32) + h1
                };
                v128_set_u32(olo, ohi, k as! u32, s);
            }
        },
        OP_SIMD_I32X4_DOT_I16_S => {
            for k in 4 {
                let a0: i32 = v128_get_u16(alo, ahi, (k as! u32) * 2) as! i16;
                let a1: i32 = v128_get_u16(alo, ahi, (k as! u32) * 2 + 1) as! i16;
                let b0: i32 = v128_get_u16(blo, bhi, (k as! u32) * 2) as! i16;
                let b1: i32 = v128_get_u16(blo, bhi, (k as! u32) * 2 + 1) as! i16;
                let p0 = (a0 * b0) as! u32;
                let p1 = (a1 * b1) as! u32;
                v128_set_u32(olo, ohi, k as! u32, p0 + p1);
            }
        },
        OP_SIMD_I16X8_EXTMUL_LO_I8_S, OP_SIMD_I16X8_EXTMUL_HI_I8_S,
        OP_SIMD_I16X8_EXTMUL_LO_I8_U, OP_SIMD_I16X8_EXTMUL_HI_I8_U => {
            let is_hi = sub == OP_SIMD_I16X8_EXTMUL_HI_I8_S || sub == OP_SIMD_I16X8_EXTMUL_HI_I8_U;
            let is_s = sub == OP_SIMD_I16X8_EXTMUL_LO_I8_S || sub == OP_SIMD_I16X8_EXTMUL_HI_I8_S;
            let base: u32 = if is_hi { 8 } else { 0 };
            for k in 8 {
                let ba = v128_get_byte(alo, ahi, base + (k as! u32));
                let bb = v128_get_byte(blo, bhi, base + (k as! u32));
                let p: u16 = if is_s {
                    (((ba as! i8) as i32) * (bb as! i8)) as! u16
                } else {
                    ((ba as u32) * bb) as! u16
                };
                v128_set_u16(olo, ohi, k as! u32, p);
            }
        },
        OP_SIMD_I32X4_EXTMUL_LO_I16_S, OP_SIMD_I32X4_EXTMUL_HI_I16_S,
        OP_SIMD_I32X4_EXTMUL_LO_I16_U, OP_SIMD_I32X4_EXTMUL_HI_I16_U => {
            let is_hi = sub == OP_SIMD_I32X4_EXTMUL_HI_I16_S || sub == OP_SIMD_I32X4_EXTMUL_HI_I16_U;
            let is_s = sub == OP_SIMD_I32X4_EXTMUL_LO_I16_S || sub == OP_SIMD_I32X4_EXTMUL_HI_I16_S;
            let base: u32 = if is_hi { 4 } else { 0 };
            for k in 4 {
                let ha = v128_get_u16(alo, ahi, base + (k as! u32));
                let hb = v128_get_u16(blo, bhi, base + (k as! u32));
                let p: u32 = if is_s {
                    (((ha as! i16) as i32) * (hb as! i16)) as! u32
                } else {
                    (ha as u32) * hb
                };
                v128_set_u32(olo, ohi, k as! u32, p);
            }
        },
        OP_SIMD_I64X2_EXTMUL_LO_I32_S, OP_SIMD_I64X2_EXTMUL_HI_I32_S,
        OP_SIMD_I64X2_EXTMUL_LO_I32_U, OP_SIMD_I64X2_EXTMUL_HI_I32_U => {
            let is_hi = sub == OP_SIMD_I64X2_EXTMUL_HI_I32_S || sub == OP_SIMD_I64X2_EXTMUL_HI_I32_U;
            let is_s = sub == OP_SIMD_I64X2_EXTMUL_LO_I32_S || sub == OP_SIMD_I64X2_EXTMUL_HI_I32_S;
            let sa = if is_hi { ahi } else { alo };
            let sb = if is_hi { bhi } else { blo };
            let a0 = sa as! u32;
            let a1 = (sa >> 32) as! u32;
            let b0 = sb as! u32;
            let b1 = (sb >> 32) as! u32;
            if is_s {
                olo = (((a0 as! i32) as i64) * (b0 as! i32)) as! u64;
                ohi = (((a1 as! i32) as i64) * (b1 as! i32)) as! u64;
            } else {
                olo = (a0 as u64) * b0;
                ohi = (a1 as u64) * b1;
            }
        },
        OP_SIMD_F32X4_DEMOTE_F64X2_Z => {
            let w0 = binary::bits_of_f32(binary::f64_of_bits(alo) as! f32);
            let w1 = binary::bits_of_f32(binary::f64_of_bits(ahi) as! f32);
            olo = pack_u32_pair(w0, w1);
            ohi = 0;
        },
        OP_SIMD_F64X2_PROMOTE_LOW_F32 => {
            olo = binary::bits_of_f64(binary::f32_of_bits(alo as! u32));
            ohi = binary::bits_of_f64(binary::f32_of_bits((alo >> 32) as! u32));
        },
        OP_SIMD_I32X4_TRUNC_SAT_F64_SZ => {
            let w0 = native_trunc_sat_f64_s(binary::f64_of_bits(alo)) as! u32;
            let w1 = native_trunc_sat_f64_s(binary::f64_of_bits(ahi)) as! u32;
            olo = pack_u32_pair(w0, w1);
            ohi = 0;
        },
        OP_SIMD_I32X4_TRUNC_SAT_F64_UZ => {
            let w0 = native_trunc_sat_f64_u(binary::f64_of_bits(alo));
            let w1 = native_trunc_sat_f64_u(binary::f64_of_bits(ahi));
            olo = pack_u32_pair(w0, w1);
            ohi = 0;
        },
        OP_SIMD_F64X2_CONVERT_LO_I32_S => {
            olo = binary::bits_of_f64((alo as! u32) as! i32);
            ohi = binary::bits_of_f64(((alo >> 32) as! u32) as! i32);
        },
        OP_SIMD_F64X2_CONVERT_LO_I32_U => {
            olo = binary::bits_of_f64(alo as! u32);
            ohi = binary::bits_of_f64((alo >> 32) as! u32);
        },
        _ => { return 0, 0, false; },
    }
    return olo, ohi, true;
}

fn exec_simd_mem(inst: Instance&, mod: const Module&, fregs: u64[:], fhi: u64[:], ins: IrInstr) -> TrapCode {
    let ci: i64 = ins.imm;
    guard ci >= 0 && ci < mod.const64.len else { return TrapCode.UnsupportedOpcode; }
    let meta = mod.const64[ci];
    let is_m64 = (meta >> 63) != 0;
    let lane:    u32 = ((meta >> 32) & 0xFF) as! u32;
    let mem_idx: u32 = ((meta >> 40) & 0xFF) as! u32;
    let sub:     u32 = ((meta >> 48) & 0x7FFF) as! u32;
    var eff: u64 = 0;
    if is_m64 {
        guard ci + 1 < mod.const64.len else { return TrapCode.MemoryOutOfBounds; }
        let base64 = fregs[ins.r1];
        let off64 = mod.const64[ci + 1];
        guard base64 <= 0xFFFFFFFFFFFFFFFF - off64 else { return TrapCode.MemoryOutOfBounds; }
        eff = base64 + off64;
    } else {
        let offset: u64 = meta & 0xFFFFFFFF;
        eff = (fregs[ins.r1] as! u32) + offset;
    }

    if sub == OP_SIMD_V128_LOAD {
        let lo, hi, tr = inst_memory_v128_load(inst, mem_idx, eff);
        guard tr == TrapCode.None else { return tr; }
        fregs[ins.r0] = lo;
        fhi[ins.r0] = hi;
        return TrapCode.None;
    }
    if sub == OP_SIMD_V128_STORE {
        return inst_memory_v128_store(inst, mem_idx, eff, fregs[ins.r2], fhi[ins.r2]);
    }
    if sub >= OP_SIMD_V128_STORE8_LANE && sub <= OP_SIMD_V128_STORE64_LANE {
        let vlo = fregs[ins.r2];
        let vhi = fhi[ins.r2];
        return match sub {
            OP_SIMD_V128_STORE8_LANE => inst_memory_store(inst, mem_idx, 4, eff, v128_get_byte(vlo, vhi, lane)),
            OP_SIMD_V128_STORE16_LANE => inst_memory_store(inst, mem_idx, 5, eff, v128_get_u16(vlo, vhi, lane)),
            OP_SIMD_V128_STORE32_LANE => inst_memory_store(inst, mem_idx, 0, eff, v128_get_u32(vlo, vhi, lane)),
            _ => inst_memory_store(inst, mem_idx, 1, eff, if lane == 0 { vlo } else { vhi }),
        };
    }
    if sub >= OP_SIMD_V128_LOAD8_LANE && sub <= OP_SIMD_V128_LOAD64_LANE {
        let kind: u8 = match sub {
            OP_SIMD_V128_LOAD8_LANE => 5,
            OP_SIMD_V128_LOAD16_LANE => 7,
            OP_SIMD_V128_LOAD32_LANE => 0,
            _ => 1,
        };
        let raw, tr = inst_memory_load(inst, mem_idx, kind, eff);
        guard tr == TrapCode.None else { return tr; }
        var olo = fregs[ins.r2];
        var ohi = fhi[ins.r2];
        match sub {
            OP_SIMD_V128_LOAD8_LANE => { v128_set_byte(olo, ohi, lane, (raw & 0xFF) as! u8); },
            OP_SIMD_V128_LOAD16_LANE => { v128_set_u16(olo, ohi, lane, (raw & 0xFFFF) as! u16); },
            OP_SIMD_V128_LOAD32_LANE => { v128_set_u32(olo, ohi, lane, raw as! u32); },
            _ => { if lane == 0 { olo = raw; } else { ohi = raw; } },
        }
        fregs[ins.r0] = olo;
        fhi[ins.r0] = ohi;
        return TrapCode.None;
    }

    let load_kind: u8 = match sub {
        OP_SIMD_V128_LOAD8_SPLAT => 5,
        OP_SIMD_V128_LOAD16_SPLAT => 7,
        OP_SIMD_V128_LOAD32_SPLAT, OP_SIMD_V128_LOAD32_ZERO => 0,
        _ => 1,
    };
    let raw, tr = inst_memory_load(inst, mem_idx, load_kind, eff);
    guard tr == TrapCode.None else { return tr; }
    var olo: u64 = 0;
    var ohi: u64 = 0;
    match sub {
        OP_SIMD_V128_LOAD8X8_S, OP_SIMD_V128_LOAD8X8_U => {
            let is_s = sub == OP_SIMD_V128_LOAD8X8_S;
            for k in 8 {
                let b = ((raw >> ((k as u64) * 8)) & 0xFF) as! u8;
                let w: u16 = if is_s { (b as! i8) as! u16 } else { b };
                v128_set_u16(olo, ohi, k as! u32, w);
            }
        },
        OP_SIMD_V128_LOAD16X4_S, OP_SIMD_V128_LOAD16X4_U => {
            let is_s = sub == OP_SIMD_V128_LOAD16X4_S;
            for k in 4 {
                let h = ((raw >> ((k as u64) * 16)) & 0xFFFF) as! u16;
                let w: u32 = if is_s { (h as! i16) as! u32 } else { h };
                v128_set_u32(olo, ohi, k as! u32, w);
            }
        },
        OP_SIMD_V128_LOAD32X2_S, OP_SIMD_V128_LOAD32X2_U => {
            let is_s = sub == OP_SIMD_V128_LOAD32X2_S;
            let w0 = raw as! u32;
            let w1 = (raw >> 32) as! u32;
            olo = if is_s { (w0 as! i32) as! u64 } else { w0 };
            ohi = if is_s { (w1 as! i32) as! u64 } else { w1 };
        },
        OP_SIMD_V128_LOAD8_SPLAT => {
            let b = raw & 0xFF;
            let w = b | (b << 8) | (b << 16) | (b << 24) | (b << 32) | (b << 40) | (b << 48) | (b << 56);
            olo = w;
            ohi = w;
        },
        OP_SIMD_V128_LOAD16_SPLAT => {
            let h = raw & 0xFFFF;
            let w = h | (h << 16) | (h << 32) | (h << 48);
            olo = w;
            ohi = w;
        },
        OP_SIMD_V128_LOAD32_SPLAT => {
            let u: u64 = raw as! u32;
            olo = u | (u << 32);
            ohi = olo;
        },
        OP_SIMD_V128_LOAD64_SPLAT => { olo = raw; ohi = raw; },
        OP_SIMD_V128_LOAD32_ZERO => { olo = raw as! u32; ohi = 0; },
        OP_SIMD_V128_LOAD64_ZERO => { olo = raw; ohi = 0; },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
    fregs[ins.r0] = olo;
    fhi[ins.r0] = ohi;
    return TrapCode.None;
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

    if ins.op == IrOp.SimdMem {
        return exec_simd_mem(inst, mod, fregs, fhi, ins);
    }
    if ins.op == IrOp.SelectV128 {
        let rc = ins.imm as! u8;
        let pick_a = (fregs[rc] as! u32) != 0;
        fregs[ins.r0] = if pick_a { fregs[ins.r1] } else { fregs[ins.r2] };
        fhi[ins.r0] = if pick_a { fhi[ins.r1] } else { fhi[ins.r2] };
        return TrapCode.None;
    }
    if ins.op == IrOp.GlobalGetV128 {
        let gi: i64 = ins.imm;
        guard gi >= 0 && gi < inst.globals.len && gi < inst.globals_hi.len else {
            return TrapCode.InvalidGlobalIndex;
        }
        fregs[ins.r0] = inst.globals[gi];
        fhi[ins.r0] = inst.globals_hi[gi];
        return TrapCode.None;
    }
    if ins.op == IrOp.GlobalSetV128 {
        let gi: i64 = ins.imm;
        guard gi >= 0 && gi < inst.globals.len && gi < inst.globals_hi.len else {
            return TrapCode.InvalidGlobalIndex;
        }
        inst.globals[gi] = fregs[ins.r1];
        inst.globals_hi[gi] = fhi[ins.r1];
        return TrapCode.None;
    }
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
    if ins.op == IrOp.SimdTernary {
        return exec_simd_ternary(fregs, fhi, ins);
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

    if sub >= OP_SIMD_I8X16_RELAXED_SWIZZLE && sub <= OP_SIMD_I16X8_RELAXED_DOT_I8_I7_S {
        let rlo, rhi, ok_r = exec_simd_relaxed_op(alo, ahi, blo, bhi, sub);
        guard ok_r else { return TrapCode.UnsupportedOpcode; }
        fregs[ins.r0] = rlo;
        fhi[ins.r0] = rhi;
        return TrapCode.None;
    }

    match sub {
        OP_SIMD_V128_ANY_TRUE => { fregs[ins.r0] = if alo != 0 || ahi != 0 { 1 } else { 0 }; return TrapCode.None; },
        OP_SIMD_I8X16_ALL_TRUE => { fregs[ins.r0] = v128_i8x16_all_true(alo, ahi); return TrapCode.None; },
        OP_SIMD_I8X16_BITMASK => { fregs[ins.r0] = v128_i8x16_bitmask(alo, ahi); return TrapCode.None; },
        OP_SIMD_I16X8_ALL_TRUE => { fregs[ins.r0] = v128_i16x8_all_true(alo, ahi); return TrapCode.None; },
        OP_SIMD_I16X8_BITMASK => { fregs[ins.r0] = v128_i16x8_bitmask(alo, ahi); return TrapCode.None; },
        OP_SIMD_I32X4_ALL_TRUE => { fregs[ins.r0] = v128_i32x4_all_true(alo, ahi); return TrapCode.None; },
        OP_SIMD_I32X4_BITMASK => { fregs[ins.r0] = v128_i32x4_bitmask(alo, ahi); return TrapCode.None; },
        OP_SIMD_I64X2_ALL_TRUE => { fregs[ins.r0] = if alo != 0 && ahi != 0 { 1 } else { 0 }; return TrapCode.None; },
        OP_SIMD_I64X2_BITMASK => {
            fregs[ins.r0] = ((alo >> 63) & 1) | (((ahi >> 63) & 1) << 1);
            return TrapCode.None;
        },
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
        OP_SIMD_I8X16_ABS, OP_SIMD_I8X16_NEG, OP_SIMD_I8X16_POPCNT => {
            for k in 16 {
                let u = v128_get_byte(alo, ahi, k as! u32);
                v128_set_byte(lo, hi, k as! u32, eval_i8_lane_unary(u, sub));
            }
        },
        OP_SIMD_I8X16_SHL, OP_SIMD_I8X16_SHR_S, OP_SIMD_I8X16_SHR_U => {
            let sh = (blo & 7) as! u8;
            for k in 16 {
                let u = v128_get_byte(alo, ahi, k as! u32);
                v128_set_byte(lo, hi, k as! u32, eval_i8_lane_binary(u, sh, sub));
            }
        },
        OP_SIMD_I8X16_LT_S, OP_SIMD_I8X16_LT_U, OP_SIMD_I8X16_GT_S, OP_SIMD_I8X16_GT_U,
        OP_SIMD_I8X16_LE_S, OP_SIMD_I8X16_LE_U, OP_SIMD_I8X16_GE_S, OP_SIMD_I8X16_GE_U,
        OP_SIMD_I8X16_ADD_SAT_S, OP_SIMD_I8X16_ADD_SAT_U, OP_SIMD_I8X16_SUB_SAT_S, OP_SIMD_I8X16_SUB_SAT_U,
        OP_SIMD_I8X16_MIN_S, OP_SIMD_I8X16_MIN_U, OP_SIMD_I8X16_MAX_S, OP_SIMD_I8X16_MAX_U,
        OP_SIMD_I8X16_AVGR_U => {
            for k in 16 {
                let ua = v128_get_byte(alo, ahi, k as! u32);
                let ub = v128_get_byte(blo, bhi, k as! u32);
                v128_set_byte(lo, hi, k as! u32, eval_i8_lane_binary(ua, ub, sub));
            }
        },
        OP_SIMD_I16X8_ABS, OP_SIMD_I16X8_NEG => {
            for k in 8 {
                let u = v128_get_u16(alo, ahi, k as! u32);
                v128_set_u16(lo, hi, k as! u32, eval_i16_lane_unary(u, sub));
            }
        },
        OP_SIMD_I16X8_SHL, OP_SIMD_I16X8_SHR_S, OP_SIMD_I16X8_SHR_U => {
            let sh = (blo & 15) as! u16;
            for k in 8 {
                let u = v128_get_u16(alo, ahi, k as! u32);
                v128_set_u16(lo, hi, k as! u32, eval_i16_lane_binary(u, sh, sub));
            }
        },
        OP_SIMD_I16X8_EQ, OP_SIMD_I16X8_NE, OP_SIMD_I16X8_LT_S, OP_SIMD_I16X8_LT_U,
        OP_SIMD_I16X8_GT_S, OP_SIMD_I16X8_GT_U, OP_SIMD_I16X8_LE_S, OP_SIMD_I16X8_LE_U,
        OP_SIMD_I16X8_GE_S, OP_SIMD_I16X8_GE_U,
        OP_SIMD_I16X8_ADD, OP_SIMD_I16X8_SUB, OP_SIMD_I16X8_MUL,
        OP_SIMD_I16X8_ADD_SAT_S, OP_SIMD_I16X8_ADD_SAT_U, OP_SIMD_I16X8_SUB_SAT_S, OP_SIMD_I16X8_SUB_SAT_U,
        OP_SIMD_I16X8_MIN_S, OP_SIMD_I16X8_MIN_U, OP_SIMD_I16X8_MAX_S, OP_SIMD_I16X8_MAX_U,
        OP_SIMD_I16X8_Q15MULR_SAT_S, OP_SIMD_I16X8_AVGR_U => {
            for k in 8 {
                let ua = v128_get_u16(alo, ahi, k as! u32);
                let ub = v128_get_u16(blo, bhi, k as! u32);
                v128_set_u16(lo, hi, k as! u32, eval_i16_lane_binary(ua, ub, sub));
            }
        },
        OP_SIMD_I32X4_ABS, OP_SIMD_I32X4_NEG,
        OP_SIMD_F32X4_ABS, OP_SIMD_F32X4_NEG, OP_SIMD_F32X4_SQRT,
        OP_SIMD_F32X4_CEIL, OP_SIMD_F32X4_FLOOR, OP_SIMD_F32X4_TRUNC, OP_SIMD_F32X4_NEAREST,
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
        OP_SIMD_F32X4_MIN, OP_SIMD_F32X4_MAX, OP_SIMD_F32X4_PMIN, OP_SIMD_F32X4_PMAX => {
            lo = pack_u32_pair(
                eval_i32_lane_binary(alo as! u32, blo as! u32, sub),
                eval_i32_lane_binary((alo >> 32) as! u32, (blo >> 32) as! u32, sub),
            );
            hi = pack_u32_pair(
                eval_i32_lane_binary(ahi as! u32, bhi as! u32, sub),
                eval_i32_lane_binary((ahi >> 32) as! u32, (bhi >> 32) as! u32, sub),
            );
        },
        OP_SIMD_I64X2_ABS, OP_SIMD_I64X2_NEG,
        OP_SIMD_F64X2_ABS, OP_SIMD_F64X2_NEG, OP_SIMD_F64X2_SQRT,
        OP_SIMD_F64X2_CEIL, OP_SIMD_F64X2_FLOOR, OP_SIMD_F64X2_TRUNC, OP_SIMD_F64X2_NEAREST => {
            lo = eval_i64_lane_unary(alo, sub);
            hi = eval_i64_lane_unary(ahi, sub);
        },
        OP_SIMD_I64X2_SHL, OP_SIMD_I64X2_SHR_S, OP_SIMD_I64X2_SHR_U => {
            let sh: u64 = blo & 63;
            lo = eval_i64_lane_binary(alo, sh, sub);
            hi = eval_i64_lane_binary(ahi, sh, sub);
        },
        OP_SIMD_I64X2_ADD, OP_SIMD_I64X2_SUB, OP_SIMD_I64X2_MUL,
        OP_SIMD_I64X2_EQ, OP_SIMD_I64X2_NE, OP_SIMD_I64X2_LT_S,
        OP_SIMD_I64X2_GT_S, OP_SIMD_I64X2_LE_S, OP_SIMD_I64X2_GE_S,
        OP_SIMD_F64X2_EQ, OP_SIMD_F64X2_NE, OP_SIMD_F64X2_LT, OP_SIMD_F64X2_GT, OP_SIMD_F64X2_LE, OP_SIMD_F64X2_GE,
        OP_SIMD_F64X2_ADD, OP_SIMD_F64X2_SUB, OP_SIMD_F64X2_MUL, OP_SIMD_F64X2_DIV,
        OP_SIMD_F64X2_MIN, OP_SIMD_F64X2_MAX, OP_SIMD_F64X2_PMIN, OP_SIMD_F64X2_PMAX => {
            lo = eval_i64_lane_binary(alo, blo, sub);
            hi = eval_i64_lane_binary(ahi, bhi, sub);
        },
        _ => {
            let olo, ohi, ok = eval_simd_cross_width(alo, ahi, blo, bhi, sub);
            guard ok else { return TrapCode.UnsupportedOpcode; }
            lo = olo;
            hi = ohi;
        },
    }
    fregs[ins.r0] = lo;
    fhi[ins.r0] = hi;
    return TrapCode.None;
}

// Executes Wasm 3.0 Relaxed SIMD unary & binary opcodes (`0xFD 0x100..0x112`).
fn exec_simd_relaxed_op(alo: u64, ahi: u64, blo: u64, bhi: u64, sub: u32) -> u64, u64, bool {
    match sub {
        OP_SIMD_I8X16_RELAXED_SWIZZLE => {
            let olo, ohi = v128_swizzle(alo, ahi, blo, bhi);
            return olo, ohi, true;
        },
        OP_SIMD_I32X4_RELAXED_TRUNC_F32_S, OP_SIMD_I32X4_RELAXED_TRUNC_F32_U => {
            let base_op = if sub == OP_SIMD_I32X4_RELAXED_TRUNC_F32_S {
                OP_SIMD_I32X4_TRUNC_SAT_F_S
            } else {
                OP_SIMD_I32X4_TRUNC_SAT_F_U
            };
            let lo = pack_u32_pair(
                eval_i32_lane_unary(alo as! u32, base_op),
                eval_i32_lane_unary((alo >> 32) as! u32, base_op),
            );
            let hi = pack_u32_pair(
                eval_i32_lane_unary(ahi as! u32, base_op),
                eval_i32_lane_unary((ahi >> 32) as! u32, base_op),
            );
            return lo, hi, true;
        },
        OP_SIMD_I32X4_RELAXED_TRUNC_F64_SZ, OP_SIMD_I32X4_RELAXED_TRUNC_F64_UZ => {
            let base_op = if sub == OP_SIMD_I32X4_RELAXED_TRUNC_F64_SZ {
                OP_SIMD_I32X4_TRUNC_SAT_F64_SZ
            } else {
                OP_SIMD_I32X4_TRUNC_SAT_F64_UZ
            };
            return eval_simd_cross_width(alo, ahi, blo, bhi, base_op);
        },
        OP_SIMD_F32X4_RELAXED_MIN, OP_SIMD_F32X4_RELAXED_MAX => {
            let base_op = if sub == OP_SIMD_F32X4_RELAXED_MIN { OP_SIMD_F32X4_PMIN } else { OP_SIMD_F32X4_PMAX };
            let lo = pack_u32_pair(
                eval_i32_lane_binary(alo as! u32, blo as! u32, base_op),
                eval_i32_lane_binary((alo >> 32) as! u32, (blo >> 32) as! u32, base_op),
            );
            let hi = pack_u32_pair(
                eval_i32_lane_binary(ahi as! u32, bhi as! u32, base_op),
                eval_i32_lane_binary((ahi >> 32) as! u32, (bhi >> 32) as! u32, base_op),
            );
            return lo, hi, true;
        },
        OP_SIMD_F64X2_RELAXED_MIN, OP_SIMD_F64X2_RELAXED_MAX => {
            let base_op = if sub == OP_SIMD_F64X2_RELAXED_MIN { OP_SIMD_F64X2_PMIN } else { OP_SIMD_F64X2_PMAX };
            return eval_i64_lane_binary(alo, blo, base_op), eval_i64_lane_binary(ahi, bhi, base_op), true;
        },
        OP_SIMD_I16X8_RELAXED_Q15MULR_S => {
            var lo: u64 = 0;
            var hi: u64 = 0;
            for k in 8 {
                let ua = v128_get_u16(alo, ahi, k as! u32);
                let ub = v128_get_u16(blo, bhi, k as! u32);
                v128_set_u16(lo, hi, k as! u32, eval_i16_lane_binary(ua, ub, OP_SIMD_I16X8_Q15MULR_SAT_S));
            }
            return lo, hi, true;
        },
        OP_SIMD_I16X8_RELAXED_DOT_I8_I7_S => {
            var lo: u64 = 0;
            var hi: u64 = 0;
            for k in 8 {
                let b0 = (k * 2) as! u32;
                let a0 = (v128_get_byte(alo, ahi, b0) as! i8) as i32;
                let c0 = (v128_get_byte(blo, bhi, b0) as! i8) as i32;
                let a1 = (v128_get_byte(alo, ahi, b0 + 1) as! i8) as i32;
                let c1 = (v128_get_byte(blo, bhi, b0 + 1) as! i8) as i32;
                v128_set_u16(lo, hi, k as! u32, sat_i16(a0 * c0 + a1 * c1));
            }
            return lo, hi, true;
        },
        _ => { return 0, 0, false; },
    }
}

// Executes Wasm 3.0 Relaxed SIMD ternary opcodes (madd/nmadd, laneselect, i32x4.dot_add).
fn exec_simd_ternary(fregs: u64[:], fhi: u64[:], ins: IrInstr) -> TrapCode {
    guard fregs.len == MAX_FRAME_SLOTS && fhi.len == MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let sub = ins.imm >> 8;
    let rc = (ins.imm & 0xFF) as! u8;
    let alo = fregs[ins.r1];
    let ahi = fhi[ins.r1];
    let blo = fregs[ins.r2];
    let bhi = fhi[ins.r2];
    let clo = fregs[rc];
    let chi = fhi[rc];
    var lo: u64 = 0;
    var hi: u64 = 0;

    match sub {
        OP_SIMD_F32X4_RELAXED_MADD, OP_SIMD_F32X4_RELAXED_NMADD => {
            let neg = sub == OP_SIMD_F32X4_RELAXED_NMADD;
            for k in 4 {
                let fa = binary::f32_of_bits(v128_get_u32(alo, ahi, k as! u32));
                let fb = binary::f32_of_bits(v128_get_u32(blo, bhi, k as! u32));
                let fc = binary::f32_of_bits(v128_get_u32(clo, chi, k as! u32));
                let prod = fa * fb;
                let res = if neg { native_f32_neg(prod) + fc } else { prod + fc };
                v128_set_u32(lo, hi, k as! u32, binary::bits_of_f32(res));
            }
        },
        OP_SIMD_F64X2_RELAXED_MADD, OP_SIMD_F64X2_RELAXED_NMADD => {
            let neg = sub == OP_SIMD_F64X2_RELAXED_NMADD;
            let p0 = binary::f64_of_bits(alo) * binary::f64_of_bits(blo);
            let r0 = if neg { native_f64_neg(p0) + binary::f64_of_bits(clo) } else { p0 + binary::f64_of_bits(clo) };
            let p1 = binary::f64_of_bits(ahi) * binary::f64_of_bits(bhi);
            let r1 = if neg { native_f64_neg(p1) + binary::f64_of_bits(chi) } else { p1 + binary::f64_of_bits(chi) };
            lo = binary::bits_of_f64(r0);
            hi = binary::bits_of_f64(r1);
        },
        OP_SIMD_I8X16_RELAXED_LANESELECT => {
            for k in 16 {
                let m = v128_get_byte(clo, chi, k as! u32);
                let v = if (m & 0x80) != 0 { v128_get_byte(alo, ahi, k as! u32) } else { v128_get_byte(blo, bhi, k as! u32) };
                v128_set_byte(lo, hi, k as! u32, v);
            }
        },
        OP_SIMD_I16X8_RELAXED_LANESELECT => {
            for k in 8 {
                let m = v128_get_u16(clo, chi, k as! u32);
                let v = if (m & 0x8000) != 0 { v128_get_u16(alo, ahi, k as! u32) } else { v128_get_u16(blo, bhi, k as! u32) };
                v128_set_u16(lo, hi, k as! u32, v);
            }
        },
        OP_SIMD_I32X4_RELAXED_LANESELECT => {
            for k in 4 {
                let m = v128_get_u32(clo, chi, k as! u32);
                let v = if (m & 0x80000000) != 0 { v128_get_u32(alo, ahi, k as! u32) } else { v128_get_u32(blo, bhi, k as! u32) };
                v128_set_u32(lo, hi, k as! u32, v);
            }
        },
        OP_SIMD_I64X2_RELAXED_LANESELECT => {
            lo = if (clo & 0x8000000000000000) != 0 { alo } else { blo };
            hi = if (chi & 0x8000000000000000) != 0 { ahi } else { bhi };
        },
        OP_SIMD_I32X4_RELAXED_DOT_I8_I7_ADD => {
            for k in 4 {
                var acc: i32 = 0;
                for j in 4 {
                    let b = (k * 4 + j) as! u32;
                    let a_s = (v128_get_byte(alo, ahi, b) as! i8) as i32;
                    let b_s = (v128_get_byte(blo, bhi, b) as! i8) as i32;
                    acc += a_s * b_s;
                }
                let sum = (acc as! u32) + v128_get_u32(clo, chi, k as! u32);
                v128_set_u32(lo, hi, k as! u32, sum);
            }
        },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
    fregs[ins.r0] = lo;
    fhi[ins.r0] = hi;
    return TrapCode.None;
}
