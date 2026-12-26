// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Direct x86-64 XMM lowering for hot 128-bit Wasm SIMD (`v128`) IR instructions.
// Uses only volatile `xmm0..xmm5` (safe on both Win64 and SysV without expanding prologue saves)
// and SSE2 + CPUID-guarded SSSE3/SSE4.1 (no AVX2/AVX-512 assumptions).
// Unlowered sub-opcodes fall back cleanly to `RUN_COLD` for bit-exact interpreter parity.
namespace gosling;

import std;
import .opcodes;
import .ir;
import .jit_x64;
import .jit_regcache;
import .jit_emit;
import .jit_ops;

// Computes `&v128_hi[fp]` into `rdx` (preserves `rax`, `rcx`, and all `RegCache` GPRs).
// Requires `CTX_V128_HI != NULL` (verified once at prologue for `mod.uses_v128` modules).
inline fn jit_emit_v128_hi_ptr(c: u8[>..]&, dst: u8) {
    x64_mov_rr(c, true, dst, R12);
    x64_alu_rm_disp(c, true, 0x2B, dst, RBX, CTX_REGS);
    x64_alu_rm_disp(c, true, 0x03, dst, RBX, CTX_V128_HI);
}

// Loads 128-bit `vreg` from `[r12 + vreg*8]` (lo) and `[v128_hi + fp + vreg*8]` (hi) into `xmm`.
// Clobbers `rdx`; preserves `rax`, `rcx`, and all `RegCache` GPRs.
inline fn jit_simd_load_v128(c: u8[>..]&, xmm: u8, vreg: u8) {
    let off = jit_reg_off(vreg);
    x64_xmm_load_disp(c, true, xmm, R12, off);
    jit_emit_v128_hi_ptr(c, RDX);
    x64_movhpd_load_disp(c, xmm, RDX, off);
}

// Stores 128-bit `xmm` into `[r12 + vreg*8]` (lo) and `[v128_hi + fp + vreg*8]` (hi).
// Clobbers `rdx`; preserves `rax`, `rcx`, and all `RegCache` GPRs.
inline fn jit_simd_store_v128(c: u8[>..]&, vreg: u8, xmm: u8) {
    let off = jit_reg_off(vreg);
    x64_movlpd_store_disp(c, R12, off, xmm);
    jit_emit_v128_hi_ptr(c, RDX);
    x64_movhpd_store_disp(c, RDX, off, xmm);
}

// Flushes and clears scalar XMM cache slots before SIMD ops touch `xmm0..xmm5`.
inline fn jit_simd_flush_rc_xmm(c: u8[>..]&, rc: RegCache&) {
    if rc.x_valid == 0 { return; }
    rc_flush_masks(c, rc, 0, rc.x_valid & rc.x_dirty);
    var xv = rc.x_valid;
    while xv != 0 {
        let s = rc_ctz_slot(xv);
        if s >= 0 && s < RC_XMM_COUNT {
            rc.x_slot[rc.x_vreg[s]] = RC_NO_SLOT;
        }
        xv &= xv - 1;
    }
    rc.x_valid = 0;
    rc.x_dirty = 0;
    rc.x_pinned = 0;
}

// Drops a stale cached GPR slot for `vreg` without emitting a dead store before a 128-bit overwrite.
inline fn jit_simd_drop_gpr_vreg(rc: RegCache&, vreg: u8) {
    rc_invalidate_mchk(rc, vreg);
    let raw: i64 = rc.g_slot[vreg];
    if raw > 0 && raw <= RC_GPR_COUNT {
        let b = rc_bit(raw - 1);
        rc.g_slot[vreg] = RC_NO_SLOT;
        rc.g_valid &= ~b;
        rc.g_dirty &= ~b;
        rc.g_pinned &= ~b;
    }
}

inline fn jit_simd_sub_is_hot(sub: u32, cpu_feats: i32) -> bool {
    return match sub {
        OP_SIMD_V128_NOT, OP_SIMD_V128_AND, OP_SIMD_V128_ANDNOT, OP_SIMD_V128_OR, OP_SIMD_V128_XOR,
        OP_SIMD_I8X16_SPLAT, OP_SIMD_I16X8_SPLAT, OP_SIMD_I32X4_SPLAT, OP_SIMD_I64X2_SPLAT,
        OP_SIMD_F32X4_SPLAT, OP_SIMD_F64X2_SPLAT,
        OP_SIMD_V128_ANY_TRUE,
        OP_SIMD_I8X16_ALL_TRUE, OP_SIMD_I16X8_ALL_TRUE, OP_SIMD_I32X4_ALL_TRUE, OP_SIMD_I64X2_ALL_TRUE,
        OP_SIMD_I8X16_BITMASK, OP_SIMD_I16X8_BITMASK, OP_SIMD_I32X4_BITMASK, OP_SIMD_I64X2_BITMASK,
        OP_SIMD_I8X16_EXTRACT_S, OP_SIMD_I8X16_EXTRACT_U,
        OP_SIMD_I16X8_EXTRACT_S, OP_SIMD_I16X8_EXTRACT_U,
        OP_SIMD_I32X4_EXTRACT, OP_SIMD_F32X4_EXTRACT, OP_SIMD_I64X2_EXTRACT, OP_SIMD_F64X2_EXTRACT,
        OP_SIMD_I8X16_ADD, OP_SIMD_I8X16_SUB, OP_SIMD_I8X16_NEG, OP_SIMD_I8X16_ABS,
        OP_SIMD_I8X16_MIN_S, OP_SIMD_I8X16_MIN_U, OP_SIMD_I8X16_MAX_S, OP_SIMD_I8X16_MAX_U,
        OP_SIMD_I8X16_EQ, OP_SIMD_I8X16_NE, OP_SIMD_I8X16_LT_S, OP_SIMD_I8X16_LT_U,
        OP_SIMD_I8X16_GT_S, OP_SIMD_I8X16_GT_U, OP_SIMD_I8X16_LE_S, OP_SIMD_I8X16_LE_U,
        OP_SIMD_I8X16_GE_S, OP_SIMD_I8X16_GE_U,
        OP_SIMD_I16X8_ADD, OP_SIMD_I16X8_SUB, OP_SIMD_I16X8_MUL, OP_SIMD_I16X8_NEG, OP_SIMD_I16X8_ABS,
        OP_SIMD_I16X8_MIN_S, OP_SIMD_I16X8_MIN_U, OP_SIMD_I16X8_MAX_S, OP_SIMD_I16X8_MAX_U,
        OP_SIMD_I16X8_EQ, OP_SIMD_I16X8_NE, OP_SIMD_I16X8_LT_S, OP_SIMD_I16X8_LT_U,
        OP_SIMD_I16X8_GT_S, OP_SIMD_I16X8_GT_U, OP_SIMD_I16X8_LE_S, OP_SIMD_I16X8_LE_U,
        OP_SIMD_I16X8_GE_S, OP_SIMD_I16X8_GE_U,
        OP_SIMD_I32X4_ADD, OP_SIMD_I32X4_SUB, OP_SIMD_I32X4_MUL, OP_SIMD_I32X4_NEG, OP_SIMD_I32X4_ABS,
        OP_SIMD_I32X4_MIN_S, OP_SIMD_I32X4_MIN_U, OP_SIMD_I32X4_MAX_S, OP_SIMD_I32X4_MAX_U,
        OP_SIMD_I32X4_EQ, OP_SIMD_I32X4_NE, OP_SIMD_I32X4_LT_S, OP_SIMD_I32X4_LT_U,
        OP_SIMD_I32X4_GT_S, OP_SIMD_I32X4_GT_U, OP_SIMD_I32X4_LE_S, OP_SIMD_I32X4_LE_U,
        OP_SIMD_I32X4_GE_S, OP_SIMD_I32X4_GE_U,
        OP_SIMD_I64X2_ADD, OP_SIMD_I64X2_SUB, OP_SIMD_I64X2_MUL, OP_SIMD_I64X2_NEG, OP_SIMD_I64X2_ABS,
        OP_SIMD_I64X2_EQ, OP_SIMD_I64X2_NE, OP_SIMD_I64X2_LT_S, OP_SIMD_I64X2_GT_S,
        OP_SIMD_I64X2_LE_S, OP_SIMD_I64X2_GE_S,
        OP_SIMD_F32X4_ADD, OP_SIMD_F32X4_SUB, OP_SIMD_F32X4_MUL, OP_SIMD_F32X4_DIV,
        OP_SIMD_F32X4_NEG, OP_SIMD_F32X4_ABS, OP_SIMD_F32X4_SQRT,
        OP_SIMD_F32X4_MIN, OP_SIMD_F32X4_MAX, OP_SIMD_F32X4_PMIN, OP_SIMD_F32X4_PMAX,
        OP_SIMD_F32X4_EQ, OP_SIMD_F32X4_NE, OP_SIMD_F32X4_LT, OP_SIMD_F32X4_GT,
        OP_SIMD_F32X4_LE, OP_SIMD_F32X4_GE,
        OP_SIMD_F64X2_ADD, OP_SIMD_F64X2_SUB, OP_SIMD_F64X2_MUL, OP_SIMD_F64X2_DIV,
        OP_SIMD_F64X2_NEG, OP_SIMD_F64X2_ABS, OP_SIMD_F64X2_SQRT,
        OP_SIMD_F64X2_MIN, OP_SIMD_F64X2_MAX, OP_SIMD_F64X2_PMIN, OP_SIMD_F64X2_PMAX,
        OP_SIMD_F64X2_EQ, OP_SIMD_F64X2_NE, OP_SIMD_F64X2_LT, OP_SIMD_F64X2_GT,
        OP_SIMD_F64X2_LE, OP_SIMD_F64X2_GE => true,
        OP_SIMD_I8X16_SWIZZLE => (cpu_feats & CPU_FEAT_SSSE3) != 0,
        _ => false,
    };
}

// Returns true when `ins` is a SIMD IR op lowered directly to x86-64 XMM registers (not `RUN_COLD`).
fn jit_simd_is_hot_op(ins: IrInstr, const64: const u64[:], cpu_feats: i32) -> bool {
    return match ins.op {
        V128Load, V128Store, MovV128, SelectV128, SimdBitselect => true,
        V128Const => {
            let ci: i64 = ins.imm;
            ci >= 0 && ci <= const64.len - 2
        },
        SimdShuffle => {
            let ci: i64 = ins.imm;
            (cpu_feats & CPU_FEAT_SSSE3) != 0 && ci >= 0 && ci <= const64.len - 2
        },
        SimdMem => {
            let ci: i64 = ins.imm;
            if ci < 0 || ci >= const64.len {
                false
            } else {
                let meta = const64[ci];
                let is_m64 = (meta >> 63) != 0;
                let mem_idx = ((meta >> 40) & 0xFF) as! u32;
                let sub = ((meta >> 48) & 0x7FFF) as! u32;
                !is_m64 && mem_idx == 0 && (sub == OP_SIMD_V128_LOAD || sub == OP_SIMD_V128_STORE)
            }
        },
        SimdOp => jit_simd_sub_is_hot(ins.imm & 0xFFFF, cpu_feats),
        _ => false,
    };
}

inline fn jit_simd_invert_xmm(c: u8[>..]&, dst: u8, tmp: u8) {
    x64_xmm_pcmpeqd(c, tmp, tmp);
    x64_xmm_op_rr(c, 0xEF, dst, tmp);
}

inline fn jit_simd_load_16b_imm(c: u8[>..]&, dst: u8, tmp: u8, lo: u64, hi: u64) {
    x64_mov_ri64(c, RAX, lo);
    x64_movd_to_xmm(c, true, dst, RAX);
    x64_mov_ri64(c, RAX, hi);
    x64_movd_to_xmm(c, true, tmp, RAX);
    x64_xmm_op_rr(c, 0x6C, dst, tmp);
}

// Emits `xmm0 = (a >s b)` for 64-bit signed lanes using pure SSE2 (`xmm0..xmm5`).
fn jit_simd_i64x2_gt_s(c: u8[>..]&, xa: u8, xb: u8) {
    x64_xmm_mov_rr(c, 2, xa);
    x64_xmm_op_rr(c, 0x76, 2, xb); // pcmpeqd: hi_eq in odd dwords
    x64_xmm_mov_rr(c, 3, xa);
    x64_xmm_op_rr(c, 0x66, 3, xb); // pcmpgtd: hi_gt in odd dwords
    x64_xmm_splat_imm32(c, 4, 0x80000000);
    x64_xmm_mov_rr(c, 5, xa);
    x64_xmm_op_rr(c, 0xEF, 5, 4); // a ^ 0x80000000
    x64_xmm_op_rr(c, 0xEF, 4, xb); // b ^ 0x80000000
    x64_xmm_op_rr(c, 0x66, 5, 4); // even dwords: a_lo >u b_lo
    x64_xmm_pshift_imm(c, true, true, 5, 32);
    x64_xmm_op_rr(c, 0xDB, 5, 2); // odd dwords: hi_eq & lo_gt_u
    x64_xmm_op_rr(c, 0xEB, 3, 5); // odd dwords: a >s b
    x64_xmm_pshufd(c, 0, 3, 0xF5);
}

// Emits exact Wasm IEEE-754 `f32x4`/`f64x2` `min`/`max` (canonical NaN + signed-zero ordering).
// Input operands in `xmm0` (`a`), `xmm1` (`b`); result left in `xmm4`.
fn jit_simd_fp_minmax(c: u8[>..]&, is_f64: bool, is_max: bool) {
    let op: u8 = if is_max { 0x5F } else { 0x5D };
    x64_xmm_mov_rr(c, 2, 0);
    x64_xmm_packed_fp(c, is_f64, op, 2, 1); // m1 = op(a, b)
    x64_xmm_mov_rr(c, 3, 1);
    x64_xmm_packed_fp(c, is_f64, op, 3, 0); // m2 = op(b, a)
    x64_xmm_packed_fp(c, is_f64, if is_max { 0x54 } else { 0x56 }, 2, 3);
    x64_xmm_mov_rr(c, 4, 0);
    x64_xmm_cmp_fp(c, is_f64, 4, 1, 3); // UNORD mask: all-1s if isnan(a) || isnan(b)
    if is_f64 {
        x64_xmm_splat_imm64(c, 5, 0x7FF8000000000000);
    } else {
        x64_xmm_splat_imm32(c, 5, 0x7FC00000);
    }
    x64_xmm_packed_fp(c, is_f64, 0x54, 5, 4); // nan_mask & canon_nan
    x64_xmm_packed_fp(c, is_f64, 0x55, 4, 2); // (~nan_mask) & m
    x64_xmm_packed_fp(c, is_f64, 0x56, 4, 5);
}

// Emits `i8x16`/`i16x8`/`i32x4` min/max using SSE4.1 when available or exact SSE2 fallback.
fn jit_simd_int_minmax(c: u8[>..]&, sub: u32, cpu_feats: i32) {
    let has_sse41 = (cpu_feats & CPU_FEAT_SSE41) != 0;
    match sub {
        OP_SIMD_I8X16_MIN_U => { x64_xmm_op_rr(c, 0xDA, 0, 1); },
        OP_SIMD_I8X16_MAX_U => { x64_xmm_op_rr(c, 0xDE, 0, 1); },
        OP_SIMD_I8X16_MIN_S, OP_SIMD_I8X16_MAX_S => {
            let is_max = sub == OP_SIMD_I8X16_MAX_S;
            if has_sse41 {
                x64_xmm_op38_rr(c, if is_max { 0x3C } else { 0x38 }, 0, 1);
            } else {
                x64_xmm_splat_imm32(c, 2, 0x80808080);
                x64_xmm_op_rr(c, 0xEF, 0, 2);
                x64_xmm_op_rr(c, 0xEF, 1, 2);
                x64_xmm_op_rr(c, if is_max { 0xDE } else { 0xDA }, 0, 1);
                x64_xmm_op_rr(c, 0xEF, 0, 2);
            }
        },
        OP_SIMD_I16X8_MIN_S => { x64_xmm_op_rr(c, 0xEA, 0, 1); },
        OP_SIMD_I16X8_MAX_S => { x64_xmm_op_rr(c, 0xEE, 0, 1); },
        OP_SIMD_I16X8_MIN_U, OP_SIMD_I16X8_MAX_U => {
            let is_max = sub == OP_SIMD_I16X8_MAX_U;
            if has_sse41 {
                x64_xmm_op38_rr(c, if is_max { 0x3E } else { 0x3A }, 0, 1);
            } else {
                x64_xmm_splat_imm32(c, 2, 0x80008000);
                x64_xmm_op_rr(c, 0xEF, 0, 2);
                x64_xmm_op_rr(c, 0xEF, 1, 2);
                x64_xmm_op_rr(c, if is_max { 0xEE } else { 0xEA }, 0, 1);
                x64_xmm_op_rr(c, 0xEF, 0, 2);
            }
        },
        OP_SIMD_I32X4_MIN_S, OP_SIMD_I32X4_MAX_S,
        OP_SIMD_I32X4_MIN_U, OP_SIMD_I32X4_MAX_U => {
            let is_u = sub == OP_SIMD_I32X4_MIN_U || sub == OP_SIMD_I32X4_MAX_U;
            let is_max = sub == OP_SIMD_I32X4_MAX_S || sub == OP_SIMD_I32X4_MAX_U;
            if has_sse41 {
                let op38: u8 = if is_u {
                    if is_max { 0x3F } else { 0x3B }
                } else {
                    if is_max { 0x3D } else { 0x39 }
                };
                x64_xmm_op38_rr(c, op38, 0, 1);
            } else {
                x64_xmm_mov_rr(c, 2, 0);
                x64_xmm_mov_rr(c, 3, 1);
                if is_u {
                    x64_xmm_splat_imm32(c, 4, 0x80000000);
                    x64_xmm_op_rr(c, 0xEF, 2, 4);
                    x64_xmm_op_rr(c, 0xEF, 3, 4);
                }
                x64_xmm_op_rr(c, 0x66, 2, 3); // m = (a > b)
                if is_max {
                    x64_xmm_op_rr(c, 0xDB, 0, 2); // a & m
                    x64_xmm_op_rr(c, 0xDF, 2, 1); // (~m) & b
                } else {
                    x64_xmm_op_rr(c, 0xDB, 1, 2); // b & m
                    x64_xmm_op_rr(c, 0xDF, 2, 0); // (~m) & a
                    x64_xmm_mov_rr(c, 0, 1);
                }
                x64_xmm_op_rr(c, 0xEB, 0, 2);
            }
        },
        _ => {},
    }
}

fn jit_simd_emit_extract(c: u8[>..]&, rc: RegCache&, ins: IrInstr, sub: u32, lane: u32) {
    rc_evict_gpr_vreg(c, rc, ins.r1);
    let r1_off = jit_reg_off(ins.r1);
    match sub {
        OP_SIMD_I8X16_EXTRACT_S, OP_SIMD_I8X16_EXTRACT_U => {
            if lane >= 8 {
                jit_emit_v128_hi_ptr(c, RDX);
                x64_load_disp(c, true, RAX, RDX, r1_off);
            } else {
                x64_load_disp(c, true, RAX, R12, r1_off);
            }
            let sh = ((lane & 7) * 8) as! u8;
            if sh > 0 { x64_shift_imm(c, true, 5, RAX, sh); }
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            if sub == OP_SIMD_I8X16_EXTRACT_S {
                x64_movsx_r_r8(c, false, rd, RAX);
            } else {
                x64_movzx_r_r8(c, rd, RAX);
            }
        },
        OP_SIMD_I16X8_EXTRACT_S, OP_SIMD_I16X8_EXTRACT_U => {
            if lane >= 4 {
                jit_emit_v128_hi_ptr(c, RDX);
                x64_load_disp(c, true, RAX, RDX, r1_off);
            } else {
                x64_load_disp(c, true, RAX, R12, r1_off);
            }
            let sh = ((lane & 3) * 16) as! u8;
            if sh > 0 { x64_shift_imm(c, true, 5, RAX, sh); }
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            if sub == OP_SIMD_I16X8_EXTRACT_S {
                x64_movsx_r_r16(c, false, rd, RAX);
            } else {
                x64_mov_rr(c, false, rd, RAX);
                x64_alu_ri(c, false, 4, rd, 0xFFFF);
            }
        },
        OP_SIMD_I32X4_EXTRACT, OP_SIMD_F32X4_EXTRACT => {
            if lane >= 2 {
                jit_emit_v128_hi_ptr(c, RDX);
                x64_load_disp(c, true, RAX, RDX, r1_off);
            } else {
                x64_load_disp(c, true, RAX, R12, r1_off);
            }
            if (lane & 1) != 0 {
                x64_shift_imm(c, true, 5, RAX, 32);
            } else {
                x64_mov_rr(c, false, RAX, RAX);
            }
            if sub == OP_SIMD_I32X4_EXTRACT {
                let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
                x64_mov_rr(c, true, rd, RAX);
            } else {
                jit_simd_drop_gpr_vreg(rc, ins.r0);
                x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            }
        },
        _ => {
            if lane != 0 {
                jit_emit_v128_hi_ptr(c, RDX);
                x64_load_disp(c, true, RAX, RDX, r1_off);
            } else {
                x64_load_disp(c, true, RAX, R12, r1_off);
            }
            if sub == OP_SIMD_I64X2_EXTRACT {
                let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
                x64_mov_rr(c, true, rd, RAX);
            } else {
                jit_simd_drop_gpr_vreg(rc, ins.r0);
                x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            }
        },
    }
}

fn jit_simd_emit_splat(c: u8[>..]&, rc: RegCache&, ins: IrInstr, sub: u32) {
    let p1 = rc_get_gpr(c, rc, ins.r1);
    match sub {
        OP_SIMD_I8X16_SPLAT => {
            x64_movzx_r_r8(c, RAX, p1);
            x64_imul_ri(c, false, RAX, RAX, 0x01010101);
            x64_movd_to_xmm(c, false, 0, RAX);
            x64_xmm_pshufd(c, 0, 0, 0);
        },
        OP_SIMD_I16X8_SPLAT => {
            x64_movd_to_xmm(c, false, 0, p1);
            x64_xmm_pshuflw(c, 0, 0, 0);
            x64_xmm_pshufd(c, 0, 0, 0);
        },
        OP_SIMD_I32X4_SPLAT, OP_SIMD_F32X4_SPLAT => {
            x64_movd_to_xmm(c, false, 0, p1);
            x64_xmm_pshufd(c, 0, 0, 0);
        },
        _ => {
            x64_movd_to_xmm(c, true, 0, p1);
            x64_xmm_pshufd(c, 0, 0, 0x44);
        },
    }
    jit_simd_drop_gpr_vreg(rc, ins.r0);
    jit_simd_store_v128(c, ins.r0, 0);
}

fn jit_simd_emit_predicate(c: u8[>..]&, rc: RegCache&, ins: IrInstr, sub: u32) {
    rc_evict_gpr_vreg(c, rc, ins.r1);
    jit_simd_load_v128(c, 0, ins.r1);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
    match sub {
        OP_SIMD_V128_ANY_TRUE => {
            x64_xmm_op_rr(c, 0xEF, 1, 1);
            x64_xmm_op_rr(c, 0x76, 0, 1);
            x64_xmm_pmovmskb(c, RAX, 0);
            x64_alu_ri(c, false, 7, RAX, 0xFFFF);
            x64_setcc(c, CC_NE, rd);
            x64_movzx_r_r8(c, rd, rd);
        },
        OP_SIMD_I8X16_ALL_TRUE, OP_SIMD_I16X8_ALL_TRUE, OP_SIMD_I32X4_ALL_TRUE => {
            x64_xmm_op_rr(c, 0xEF, 1, 1);
            let cmp_op: u8 = if sub == OP_SIMD_I8X16_ALL_TRUE {
                0x74
            } else if sub == OP_SIMD_I16X8_ALL_TRUE {
                0x75
            } else {
                0x76
            };
            x64_xmm_op_rr(c, cmp_op, 0, 1);
            x64_xmm_pmovmskb(c, RAX, 0);
            x64_test_rr(c, false, RAX, RAX);
            x64_setcc(c, CC_E, rd);
            x64_movzx_r_r8(c, rd, rd);
        },
        OP_SIMD_I64X2_ALL_TRUE => {
            x64_movd_from_xmm(c, true, RAX, 0);
            x64_xmm_pshufd(c, 0, 0, 0xEE);
            x64_movd_from_xmm(c, true, RCX, 0);
            x64_test_rr(c, true, RAX, RAX);
            x64_setcc(c, CC_NE, RAX);
            x64_test_rr(c, true, RCX, RCX);
            x64_setcc(c, CC_NE, RCX);
            x64_alu_rr(c, false, 0x21, RAX, RCX);
            x64_movzx_r_r8(c, rd, RAX);
        },
        OP_SIMD_I8X16_BITMASK => {
            x64_xmm_pmovmskb(c, rd, 0);
        },
        OP_SIMD_I16X8_BITMASK => {
            x64_xmm_op_rr(c, 0x63, 0, 0); // packsswb preserves sign bit of every i16 lane
            x64_xmm_pmovmskb(c, rd, 0);
            x64_alu_ri(c, false, 4, rd, 0xFF);
        },
        OP_SIMD_I32X4_BITMASK => {
            x64_xmm_movmsk(c, false, rd, 0);
        },
        _ => {
            x64_xmm_movmsk(c, true, rd, 0);
        },
    }
}

fn jit_simd_emit_int_cmp(c: u8[>..]&, sub: u32) {
    let is_i8 = sub >= OP_SIMD_I8X16_EQ && sub <= OP_SIMD_I8X16_GE_U;
    let is_i16 = sub >= OP_SIMD_I16X8_EQ && sub <= OP_SIMD_I16X8_GE_U;
    let eq_op: u8 = if is_i8 { 0x74 } else if is_i16 { 0x75 } else { 0x76 };
    let gt_op: u8 = if is_i8 { 0x64 } else if is_i16 { 0x65 } else { 0x66 };
    let kind = if is_i8 {
        sub - OP_SIMD_I8X16_EQ
    } else if is_i16 {
        sub - OP_SIMD_I16X8_EQ
    } else {
        sub - OP_SIMD_I32X4_EQ
    };
    // kind: 0=eq, 1=ne, 2=lt_s, 3=lt_u, 4=gt_s, 5=gt_u, 6=le_s, 7=le_u, 8=ge_s, 9=ge_u
    if kind == 0 {
        x64_xmm_op_rr(c, eq_op, 0, 1);
        return;
    }
    if kind == 1 {
        x64_xmm_op_rr(c, eq_op, 0, 1);
        jit_simd_invert_xmm(c, 0, 2);
        return;
    }
    let is_u = (kind & 1) != 0;
    if is_u {
        let bias: u32 = if is_i8 { 0x80808080 } else if is_i16 { 0x80008000 } else { 0x80000000 };
        x64_xmm_splat_imm32(c, 2, bias);
        x64_xmm_op_rr(c, 0xEF, 0, 2);
        x64_xmm_op_rr(c, 0xEF, 1, 2);
    }
    if kind == 2 || kind == 3 || kind == 8 || kind == 9 {
        x64_xmm_op_rr(c, gt_op, 1, 0); // b > a <=> a < b
        x64_xmm_mov_rr(c, 0, 1);
    } else {
        x64_xmm_op_rr(c, gt_op, 0, 1); // a > b
    }
    if kind >= 6 {
        jit_simd_invert_xmm(c, 0, 2);
    }
}

fn jit_simd_emit_sub_op(c: u8[>..]&, rc: RegCache&, ins: IrInstr, sub: u32, lane: u32, cpu_feats: i32) -> bool {
    if !jit_simd_sub_is_hot(sub, cpu_feats) { return false; }
    if sub >= OP_SIMD_I8X16_EXTRACT_S && sub <= OP_SIMD_F64X2_EXTRACT {
        jit_simd_emit_extract(c, rc, ins, sub, lane);
        return true;
    }
    if sub >= OP_SIMD_I8X16_SPLAT && sub <= OP_SIMD_F64X2_SPLAT {
        jit_simd_emit_splat(c, rc, ins, sub);
        return true;
    }
    if sub == OP_SIMD_V128_ANY_TRUE
        || sub == OP_SIMD_I8X16_ALL_TRUE || sub == OP_SIMD_I8X16_BITMASK
        || sub == OP_SIMD_I16X8_ALL_TRUE || sub == OP_SIMD_I16X8_BITMASK
        || sub == OP_SIMD_I32X4_ALL_TRUE || sub == OP_SIMD_I32X4_BITMASK
        || sub == OP_SIMD_I64X2_ALL_TRUE || sub == OP_SIMD_I64X2_BITMASK
    {
        jit_simd_emit_predicate(c, rc, ins, sub);
        return true;
    }

    let is_unary = sub == OP_SIMD_V128_NOT
        || sub == OP_SIMD_I8X16_NEG || sub == OP_SIMD_I8X16_ABS
        || sub == OP_SIMD_I16X8_NEG || sub == OP_SIMD_I16X8_ABS
        || sub == OP_SIMD_I32X4_NEG || sub == OP_SIMD_I32X4_ABS
        || sub == OP_SIMD_I64X2_NEG || sub == OP_SIMD_I64X2_ABS
        || sub == OP_SIMD_F32X4_NEG || sub == OP_SIMD_F32X4_ABS || sub == OP_SIMD_F32X4_SQRT
        || sub == OP_SIMD_F64X2_NEG || sub == OP_SIMD_F64X2_ABS || sub == OP_SIMD_F64X2_SQRT;

    rc_evict_gpr_vreg(c, rc, ins.r1);
    jit_simd_load_v128(c, 0, ins.r1);
    if !is_unary {
        rc_evict_gpr_vreg(c, rc, ins.r2);
        jit_simd_load_v128(c, 1, ins.r2);
    }

    var out_xmm: u8 = 0;
    let has_ssse3 = (cpu_feats & CPU_FEAT_SSSE3) != 0;
    let has_sse41 = (cpu_feats & CPU_FEAT_SSE41) != 0;
    match sub {
        OP_SIMD_V128_NOT => { jit_simd_invert_xmm(c, 0, 2); },
        OP_SIMD_V128_AND => { x64_xmm_op_rr(c, 0xDB, 0, 1); },
        OP_SIMD_V128_ANDNOT => { x64_xmm_op_rr(c, 0xDF, 1, 0); out_xmm = 1; }, // (~b) & a
        OP_SIMD_V128_OR => { x64_xmm_op_rr(c, 0xEB, 0, 1); },
        OP_SIMD_V128_XOR => { x64_xmm_op_rr(c, 0xEF, 0, 1); },
        OP_SIMD_I8X16_SWIZZLE => {
            // W3C spec: indices >= 16 yield 0. Saturating add 0x70 sets bit 7 for 16..255 while keeping low nibbles of 0..15.
            x64_xmm_splat_imm32(c, 2, 0x70707070);
            x64_xmm_op_rr(c, 0xDC, 1, 2);
            x64_xmm_op38_rr(c, 0x00, 0, 1);
        },
        OP_SIMD_I8X16_ADD => { x64_xmm_op_rr(c, 0xFC, 0, 1); },
        OP_SIMD_I8X16_SUB => { x64_xmm_op_rr(c, 0xF8, 0, 1); },
        OP_SIMD_I16X8_ADD => { x64_xmm_op_rr(c, 0xFD, 0, 1); },
        OP_SIMD_I16X8_SUB => { x64_xmm_op_rr(c, 0xF9, 0, 1); },
        OP_SIMD_I16X8_MUL => { x64_xmm_op_rr(c, 0xD5, 0, 1); },
        OP_SIMD_I32X4_ADD => { x64_xmm_op_rr(c, 0xFE, 0, 1); },
        OP_SIMD_I32X4_SUB => { x64_xmm_op_rr(c, 0xFA, 0, 1); },
        OP_SIMD_I32X4_MUL => {
            if has_sse41 {
                x64_xmm_op38_rr(c, 0x40, 0, 1);
            } else {
                x64_xmm_mov_rr(c, 2, 0);
                x64_xmm_mov_rr(c, 3, 1);
                x64_xmm_op_rr(c, 0xF4, 0, 1);
                x64_xmm_pshift_imm(c, true, false, 2, 32);
                x64_xmm_pshift_imm(c, true, false, 3, 32);
                x64_xmm_op_rr(c, 0xF4, 2, 3);
                x64_xmm_pshufd(c, 0, 0, 0x08);
                x64_xmm_pshufd(c, 2, 2, 0x08);
                x64_xmm_op_rr(c, 0x62, 0, 2);
            }
        },
        OP_SIMD_I64X2_ADD => { x64_xmm_op_rr(c, 0xD4, 0, 1); },
        OP_SIMD_I64X2_SUB => { x64_xmm_op_rr(c, 0xFB, 0, 1); },
        OP_SIMD_I64X2_MUL => {
            x64_xmm_mov_rr(c, 2, 0);
            x64_xmm_mov_rr(c, 3, 1);
            x64_xmm_pshift_imm(c, true, false, 2, 32);
            x64_xmm_pshift_imm(c, true, false, 3, 32);
            x64_xmm_op_rr(c, 0xF4, 2, 1);
            x64_xmm_op_rr(c, 0xF4, 3, 0);
            x64_xmm_op_rr(c, 0xD4, 2, 3);
            x64_xmm_pshift_imm(c, true, true, 2, 32);
            x64_xmm_op_rr(c, 0xF4, 0, 1);
            x64_xmm_op_rr(c, 0xD4, 0, 2);
        },
        OP_SIMD_I8X16_NEG, OP_SIMD_I16X8_NEG, OP_SIMD_I32X4_NEG, OP_SIMD_I64X2_NEG => {
            let sub_op: u8 = match sub {
                OP_SIMD_I8X16_NEG => 0xF8,
                OP_SIMD_I16X8_NEG => 0xF9,
                OP_SIMD_I32X4_NEG => 0xFA,
                _ => 0xFB,
            };
            x64_xmm_op_rr(c, 0xEF, 2, 2);
            x64_xmm_op_rr(c, sub_op, 2, 0);
            out_xmm = 2;
        },
        OP_SIMD_I8X16_ABS => {
            if has_ssse3 {
                x64_xmm_op38_rr(c, 0x1C, 0, 0);
            } else {
                x64_xmm_op_rr(c, 0xEF, 2, 2);
                x64_xmm_op_rr(c, 0xF8, 2, 0);
                x64_xmm_op_rr(c, 0xDA, 0, 2);
            }
        },
        OP_SIMD_I16X8_ABS => {
            if has_ssse3 {
                x64_xmm_op38_rr(c, 0x1D, 0, 0);
            } else {
                x64_xmm_op_rr(c, 0xEF, 2, 2);
                x64_xmm_op_rr(c, 0xF9, 2, 0);
                x64_xmm_op_rr(c, 0xEE, 0, 2);
            }
        },
        OP_SIMD_I32X4_ABS => {
            if has_ssse3 {
                x64_xmm_op38_rr(c, 0x1E, 0, 0);
            } else {
                x64_xmm_mov_rr(c, 2, 0);
                x64_xmm_psrad_imm(c, 2, 31);
                x64_xmm_op_rr(c, 0xEF, 0, 2);
                x64_xmm_op_rr(c, 0xFA, 0, 2);
            }
        },
        OP_SIMD_I64X2_ABS => {
            x64_xmm_pshufd(c, 2, 0, 0xF5);
            x64_xmm_psrad_imm(c, 2, 31);
            x64_xmm_op_rr(c, 0xEF, 0, 2);
            x64_xmm_op_rr(c, 0xFB, 0, 2);
        },
        OP_SIMD_I8X16_MIN_S, OP_SIMD_I8X16_MIN_U, OP_SIMD_I8X16_MAX_S, OP_SIMD_I8X16_MAX_U,
        OP_SIMD_I16X8_MIN_S, OP_SIMD_I16X8_MIN_U, OP_SIMD_I16X8_MAX_S, OP_SIMD_I16X8_MAX_U,
        OP_SIMD_I32X4_MIN_S, OP_SIMD_I32X4_MIN_U, OP_SIMD_I32X4_MAX_S, OP_SIMD_I32X4_MAX_U => {
            jit_simd_int_minmax(c, sub, cpu_feats);
        },
        OP_SIMD_I64X2_EQ, OP_SIMD_I64X2_NE => {
            if has_sse41 {
                x64_xmm_op38_rr(c, 0x29, 0, 1);
            } else {
                x64_xmm_op_rr(c, 0x76, 0, 1);
                x64_xmm_pshufd(c, 2, 0, 0xB1);
                x64_xmm_op_rr(c, 0xDB, 0, 2);
            }
            if sub == OP_SIMD_I64X2_NE { jit_simd_invert_xmm(c, 0, 2); }
        },
        OP_SIMD_I64X2_GT_S => { jit_simd_i64x2_gt_s(c, 0, 1); },
        OP_SIMD_I64X2_LT_S => { jit_simd_i64x2_gt_s(c, 1, 0); },
        OP_SIMD_I64X2_LE_S => { jit_simd_i64x2_gt_s(c, 0, 1); jit_simd_invert_xmm(c, 0, 2); },
        OP_SIMD_I64X2_GE_S => { jit_simd_i64x2_gt_s(c, 1, 0); jit_simd_invert_xmm(c, 0, 2); },
        OP_SIMD_F32X4_ADD => { x64_xmm_packed_fp(c, false, 0x58, 0, 1); },
        OP_SIMD_F32X4_SUB => { x64_xmm_packed_fp(c, false, 0x5C, 0, 1); },
        OP_SIMD_F32X4_MUL => { x64_xmm_packed_fp(c, false, 0x59, 0, 1); },
        OP_SIMD_F32X4_DIV => { x64_xmm_packed_fp(c, false, 0x5E, 0, 1); },
        OP_SIMD_F32X4_SQRT => { x64_xmm_packed_fp(c, false, 0x51, 0, 0); },
        OP_SIMD_F32X4_NEG => { x64_xmm_splat_imm32(c, 2, 0x80000000); x64_xmm_packed_fp(c, false, 0x57, 0, 2); },
        OP_SIMD_F32X4_ABS => { x64_xmm_splat_imm32(c, 2, 0x7FFFFFFF); x64_xmm_packed_fp(c, false, 0x54, 0, 2); },
        OP_SIMD_F32X4_MIN => { jit_simd_fp_minmax(c, false, false); out_xmm = 4; },
        OP_SIMD_F32X4_MAX => { jit_simd_fp_minmax(c, false, true); out_xmm = 4; },
        OP_SIMD_F32X4_PMIN => { x64_xmm_packed_fp(c, false, 0x5D, 1, 0); out_xmm = 1; },
        OP_SIMD_F32X4_PMAX => { x64_xmm_packed_fp(c, false, 0x5F, 1, 0); out_xmm = 1; },
        OP_SIMD_F32X4_EQ => { x64_xmm_cmp_fp(c, false, 0, 1, 0); },
        OP_SIMD_F32X4_NE => { x64_xmm_cmp_fp(c, false, 0, 1, 4); },
        OP_SIMD_F32X4_LT => { x64_xmm_cmp_fp(c, false, 0, 1, 1); },
        OP_SIMD_F32X4_LE => { x64_xmm_cmp_fp(c, false, 0, 1, 2); },
        OP_SIMD_F32X4_GT => { x64_xmm_cmp_fp(c, false, 1, 0, 1); out_xmm = 1; },
        OP_SIMD_F32X4_GE => { x64_xmm_cmp_fp(c, false, 1, 0, 2); out_xmm = 1; },
        OP_SIMD_F64X2_ADD => { x64_xmm_packed_fp(c, true, 0x58, 0, 1); },
        OP_SIMD_F64X2_SUB => { x64_xmm_packed_fp(c, true, 0x5C, 0, 1); },
        OP_SIMD_F64X2_MUL => { x64_xmm_packed_fp(c, true, 0x59, 0, 1); },
        OP_SIMD_F64X2_DIV => { x64_xmm_packed_fp(c, true, 0x5E, 0, 1); },
        OP_SIMD_F64X2_SQRT => { x64_xmm_packed_fp(c, true, 0x51, 0, 0); },
        OP_SIMD_F64X2_NEG => { x64_xmm_splat_imm64(c, 2, 0x8000000000000000); x64_xmm_packed_fp(c, true, 0x57, 0, 2); },
        OP_SIMD_F64X2_ABS => { x64_xmm_splat_imm64(c, 2, 0x7FFFFFFFFFFFFFFF); x64_xmm_packed_fp(c, true, 0x54, 0, 2); },
        OP_SIMD_F64X2_MIN => { jit_simd_fp_minmax(c, true, false); out_xmm = 4; },
        OP_SIMD_F64X2_MAX => { jit_simd_fp_minmax(c, true, true); out_xmm = 4; },
        OP_SIMD_F64X2_PMIN => { x64_xmm_packed_fp(c, true, 0x5D, 1, 0); out_xmm = 1; },
        OP_SIMD_F64X2_PMAX => { x64_xmm_packed_fp(c, true, 0x5F, 1, 0); out_xmm = 1; },
        OP_SIMD_F64X2_EQ => { x64_xmm_cmp_fp(c, true, 0, 1, 0); },
        OP_SIMD_F64X2_NE => { x64_xmm_cmp_fp(c, true, 0, 1, 4); },
        OP_SIMD_F64X2_LT => { x64_xmm_cmp_fp(c, true, 0, 1, 1); },
        OP_SIMD_F64X2_LE => { x64_xmm_cmp_fp(c, true, 0, 1, 2); },
        OP_SIMD_F64X2_GT => { x64_xmm_cmp_fp(c, true, 1, 0, 1); out_xmm = 1; },
        OP_SIMD_F64X2_GE => { x64_xmm_cmp_fp(c, true, 1, 0, 2); out_xmm = 1; },
        _ => { jit_simd_emit_int_cmp(c, sub); },
    }
    jit_simd_drop_gpr_vreg(rc, ins.r0);
    jit_simd_store_v128(c, ins.r0, out_xmm);
    return true;
}

// Lowers a hot 128-bit SIMD IR op directly to x86-64 XMM code. Returns false to emit `RUN_COLD`.
fn jit_emit_simd_op(
    b:       JitBuilder&,
    rc:      RegCache&,
    const64: const u64[:],
    cur_pc:  u32,
    ins:     IrInstr,
) -> bool {
    let c .= b.code;
    match ins.op {
        V128Load => {
            jit_simd_flush_rc_xmm(c, rc);
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 16, false);
            x64_movdqu_load_sib(c, 0, R13, RAX);
            jit_simd_drop_gpr_vreg(rc, ins.r0);
            jit_simd_store_v128(c, ins.r0, 0);
            return true;
        },
        V128Store => {
            jit_simd_flush_rc_xmm(c, rc);
            rc_evict_gpr_vreg(c, rc, ins.r2);
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 16, false);
            jit_simd_load_v128(c, 0, ins.r2);
            x64_movdqu_store_sib(c, R13, RAX, 0);
            return true;
        },
        SimdMem => {
            let ci: i64 = ins.imm;
            guard ci >= 0 && ci < const64.len else { return false; }
            let meta = const64[ci];
            let is_m64 = (meta >> 63) != 0;
            let mem_idx = ((meta >> 40) & 0xFF) as! u32;
            let sub = ((meta >> 48) & 0x7FFF) as! u32;
            guard !is_m64 && mem_idx == 0 else { return false; }
            let off = (meta & 0xFFFFFFFF) as! u32;
            if sub == OP_SIMD_V128_LOAD {
                jit_simd_flush_rc_xmm(c, rc);
                jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, off, 16, false);
                x64_movdqu_load_sib(c, 0, R13, RAX);
                jit_simd_drop_gpr_vreg(rc, ins.r0);
                jit_simd_store_v128(c, ins.r0, 0);
                return true;
            }
            if sub == OP_SIMD_V128_STORE {
                jit_simd_flush_rc_xmm(c, rc);
                rc_evict_gpr_vreg(c, rc, ins.r2);
                jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, off, 16, false);
                jit_simd_load_v128(c, 0, ins.r2);
                x64_movdqu_store_sib(c, R13, RAX, 0);
                return true;
            }
            return false;
        },
        V128Const => {
            let ci: i64 = ins.imm;
            guard ci >= 0 && ci <= const64.len - 2 else { return false; }
            jit_simd_flush_rc_xmm(c, rc);
            x64_load_disp(c, true, RDX, RBX, CTX_CONSTS);
            x64_movdqu_load_disp(c, 0, RDX, (ci as! i32) * 8);
            jit_simd_drop_gpr_vreg(rc, ins.r0);
            jit_simd_store_v128(c, ins.r0, 0);
            return true;
        },
        MovV128 => {
            if ins.r0 == ins.r1 { return true; }
            jit_simd_flush_rc_xmm(c, rc);
            rc_evict_gpr_vreg(c, rc, ins.r1);
            jit_simd_load_v128(c, 0, ins.r1);
            jit_simd_drop_gpr_vreg(rc, ins.r0);
            jit_simd_store_v128(c, ins.r0, 0);
            return true;
        },
        SelectV128 => {
            jit_simd_flush_rc_xmm(c, rc);
            let cond = rc_get_gpr(c, rc, ins.imm as! u8);
            rc_evict_gpr_vreg(c, rc, ins.r1);
            rc_evict_gpr_vreg(c, rc, ins.r2);
            jit_simd_load_v128(c, 0, ins.r1);
            x64_test_rr(c, false, cond, cond);
            let keep_a = x64_jcc_rel8(c, CC_NE);
            jit_simd_load_v128(c, 0, ins.r2);
            patch_rel8(c, keep_a, c.len);
            jit_simd_drop_gpr_vreg(rc, ins.r0);
            jit_simd_store_v128(c, ins.r0, 0);
            return true;
        },
        SimdBitselect => {
            jit_simd_flush_rc_xmm(c, rc);
            let c_slot = ins.imm as! u8;
            rc_evict_gpr_vreg(c, rc, ins.r1);
            rc_evict_gpr_vreg(c, rc, ins.r2);
            rc_evict_gpr_vreg(c, rc, c_slot);
            jit_simd_load_v128(c, 0, ins.r1);
            jit_simd_load_v128(c, 1, ins.r2);
            jit_simd_load_v128(c, 2, c_slot);
            x64_xmm_op_rr(c, 0xDB, 0, 2); // a & c
            x64_xmm_op_rr(c, 0xDF, 2, 1); // (~c) & b
            x64_xmm_op_rr(c, 0xEB, 0, 2);
            jit_simd_drop_gpr_vreg(rc, ins.r0);
            jit_simd_store_v128(c, ins.r0, 0);
            return true;
        },
        SimdShuffle => {
            guard (b.cpu_feats & CPU_FEAT_SSSE3) != 0 else { return false; }
            let ci: i64 = ins.imm;
            guard ci >= 0 && ci <= const64.len - 2 else { return false; }
            let mlo = const64[ci];
            let mhi = const64[ci + 1];
            var ma_lo: u64 = 0;
            var ma_hi: u64 = 0;
            var mb_lo: u64 = 0;
            var mb_hi: u64 = 0;
            var uses_a = false;
            var uses_b = false;
            for i in 16 {
                let word = if i < 8 { mlo } else { mhi };
                let sh = ((i & 7) as u64) * 8;
                let sel = ((word >> sh) & 0xFF) as! u8;
                var ba: u8 = 0x80;
                var bb: u8 = 0x80;
                if sel < 16 {
                    ba = sel;
                    uses_a = true;
                } else {
                    bb = (sel - 16) & 0x0F;
                    uses_b = true;
                }
                if i < 8 {
                    ma_lo |= (ba as u64) << sh;
                    mb_lo |= (bb as u64) << sh;
                } else {
                    ma_hi |= (ba as u64) << sh;
                    mb_hi |= (bb as u64) << sh;
                }
            }
            jit_simd_flush_rc_xmm(c, rc);
            if uses_a {
                rc_evict_gpr_vreg(c, rc, ins.r1);
                jit_simd_load_v128(c, 0, ins.r1);
                jit_simd_load_16b_imm(c, 2, 4, ma_lo, ma_hi);
                x64_xmm_op38_rr(c, 0x00, 0, 2);
            }
            if uses_b {
                rc_evict_gpr_vreg(c, rc, ins.r2);
                jit_simd_load_v128(c, 1, ins.r2);
                jit_simd_load_16b_imm(c, 3, 4, mb_lo, mb_hi);
                x64_xmm_op38_rr(c, 0x00, 1, 3);
            }
            var out_xmm: u8 = 1;
            if uses_a && uses_b {
                x64_xmm_op_rr(c, 0xEB, 0, 1);
                out_xmm = 0;
            } else if uses_a {
                out_xmm = 0;
            }
            jit_simd_drop_gpr_vreg(rc, ins.r0);
            jit_simd_store_v128(c, ins.r0, out_xmm);
            return true;
        },
        SimdOp => {
            jit_simd_flush_rc_xmm(c, rc);
            return jit_simd_emit_sub_op(c, rc, ins, ins.imm & 0xFFFF, ins.imm >> 16, b.cpu_feats);
        },
        _ => { return false; },
    }
}
