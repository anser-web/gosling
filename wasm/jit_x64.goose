// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Compact x86-64 SSE2 machine-code assembler for the gosling baseline JIT.
// Emits pure baseline x86-64 (no AVX/BMI assumptions) into a flat `u8[>..]` buffer.
namespace gosling;

import std;

// x86-64 general-purpose register encodings (0..15).
const RAX: u8 = 0;
const RCX: u8 = 1;
const RDX: u8 = 2;
const RBX: u8 = 3;
const RSP: u8 = 4;
const RBP: u8 = 5;
const RSI: u8 = 6;
const RDI: u8 = 7;
const R8:  u8 = 8;
const R9:  u8 = 9;
const R10: u8 = 10;
const R11: u8 = 11;
const R12: u8 = 12;
const R13: u8 = 13;
const R14: u8 = 14;
const R15: u8 = 15;

// x86-64 condition codes for `jcc rel32` (0x0F 0x80+cc) and `setcc` (0x0F 0x90+cc).
const CC_B:  u8 = 0x2; // unsigned <  (CF=1)
const CC_AE: u8 = 0x3; // unsigned >= (CF=0)
const CC_E:  u8 = 0x4; // ==          (ZF=1)
const CC_NE: u8 = 0x5; // !=          (ZF=0)
const CC_BE: u8 = 0x6; // unsigned <= (CF=1 || ZF=1)
const CC_A:  u8 = 0x7; // unsigned >  (CF=0 && ZF=0)
const CC_S:  u8 = 0x8; // sign        (SF=1, negative)
const CC_P:  u8 = 0xA; // parity      (PF=1, NaN after ucomis*)
const CC_NP: u8 = 0xB; // no parity   (PF=0, ordered)
const CC_L:  u8 = 0xC; // signed <
const CC_GE: u8 = 0xD; // signed >=
const CC_LE: u8 = 0xE; // signed <=
const CC_G:  u8 = 0xF; // signed >

inline fn emit_u32_le(c: u8[>..]&, v: u32) {
    c.push((v & 0xFF) as! u8);
    c.push(((v >> 8) & 0xFF) as! u8);
    c.push(((v >> 16) & 0xFF) as! u8);
    c.push(((v >> 24) & 0xFF) as! u8);
}

// Pads `c` with canonical x86-64 multi-byte NOPs (Intel SDM Table 4-12) up to `align` bytes (power of 2).
fn x64_align_nops(c: u8[>..]&, align: i64) {
    guard align > 1 && (align & (align - 1)) == 0 else { return; }
    var rem = (align - (c.len & (align - 1))) & (align - 1);
    while rem > 0 {
        let step = min(rem, 9);
        match step {
            1 => { c.push(0x90); },
            2 => { c.push(0x66); c.push(0x90); },
            3 => { c.push(0x0F); c.push(0x1F); c.push(0x00); },
            4 => { c.push(0x0F); c.push(0x1F); c.push(0x40); c.push(0x00); },
            5 => { c.push(0x0F); c.push(0x1F); c.push(0x44); c.push(0x00); c.push(0x00); },
            6 => { c.push(0x66); c.push(0x0F); c.push(0x1F); c.push(0x44); c.push(0x00); c.push(0x00); },
            7 => { c.push(0x0F); c.push(0x1F); c.push(0x80); emit_u32_le(c, 0); },
            8 => { c.push(0x0F); c.push(0x1F); c.push(0x84); c.push(0x00); emit_u32_le(c, 0); },
            _ => { c.push(0x66); c.push(0x0F); c.push(0x1F); c.push(0x84); c.push(0x00); emit_u32_le(c, 0); },
        }
        rem -= step;
    }
}

inline fn emit_i32_le(c: u8[>..]&, v: i32) { emit_u32_le(c, v as! u32); }
inline fn emit_u64_le(c: u8[>..]&, v: u64) { emit_u32_le(c, v as! u32); emit_u32_le(c, (v >> 32) as! u32); }

checkfree inline fn patch_rel32(c: u8[>..]&, disp_off: i64, target_off: i64) {
    let end = disp_off + 4;
    guard disp_off >= 0 && disp_off <= end && end <= c.len else { return; }
    let rel = (target_off - end) as! u32;
    let dst = c[disp_off..end];
    guard dst.len == 4 else { return; }
    dst[0] = (rel & 0xFF) as! u8;
    dst[1] = ((rel >> 8) & 0xFF) as! u8;
    dst[2] = ((rel >> 16) & 0xFF) as! u8;
    dst[3] = ((rel >> 24) & 0xFF) as! u8;
}

checkfree inline fn patch_rel8(c: u8[>..]&, disp_off: i64, target_off: i64) {
    let end = disp_off + 1;
    guard disp_off >= 0 && disp_off <= end && end <= c.len else { return; }
    let rel = target_off - end;
    guard rel >= -128 && rel <= 127 else { return; }
    let dst = c[disp_off..end];
    guard dst.len == 1 else { return; }
    dst[0] = (rel as! i8) as! u8;
}

inline fn emit_rex(c: u8[>..]&, w: bool, reg: u8, idx: u8, rm: u8) {
    var rex: u8 = 0x40;
    if w { rex |= 0x08; }
    if (reg & 8) != 0 { rex |= 0x04; }
    if (idx & 8) != 0 { rex |= 0x02; }
    if (rm & 8) != 0 { rex |= 0x01; }
    if rex != 0x40 { c.push(rex); }
}

inline fn emit_modrm_reg(c: u8[>..]&, reg: u8, rm: u8) {
    c.push(0xC0 | ((reg & 7) << 3) | (rm & 7));
}

// Emits ModRM (+ SIB if rsp/r12) + disp0/disp8/disp32 for `[base + disp]`.
inline fn emit_modrm_disp(c: u8[>..]&, reg: u8, base: u8, disp: i32) {
    let b3 = base & 7;
    let r3 = (reg & 7) << 3;
    if disp == 0 && b3 != 5 {
        c.push(r3 | b3);
        if b3 == 4 { c.push(0x24); }
    } else if disp >= -128 && disp <= 127 {
        c.push(0x40 | r3 | b3);
        if b3 == 4 { c.push(0x24); }
        c.push((disp as! i8) as! u8);
    } else {
        c.push(0x80 | r3 | b3);
        if b3 == 4 { c.push(0x24); }
        emit_i32_le(c, disp);
    }
}

// Emits ModRM + SIB + disp32 for `[base + index + disp32]` (scale = 1).
inline fn emit_modrm_sib_disp32(c: u8[>..]&, reg: u8, base: u8, index: u8, disp: i32) {
    let b3 = base & 7;
    let i3 = index & 7;
    let r3 = (reg & 7) << 3;
    c.push(0x80 | r3 | 4);
    c.push((i3 << 3) | b3);
    emit_i32_le(c, disp);
}

// Emits ModRM + SIB for `[base + index * scale]` (`scale_log2` in 0..3).
inline fn emit_modrm_sib(c: u8[>..]&, reg: u8, base: u8, index: u8, scale_log2: u8) {
    let b3 = base & 7;
    let i3 = index & 7;
    let r3 = (reg & 7) << 3;
    if b3 == 5 {
        c.push(0x40 | r3 | 4);
        c.push((scale_log2 << 6) | (i3 << 3) | b3);
        c.push(0);
    } else {
        c.push(r3 | 4);
        c.push((scale_log2 << 6) | (i3 << 3) | b3);
    }
}

// ---- Stack & basic moves ---------------------------------------------------

inline fn x64_push(c: u8[>..]&, r: u8) { if (r & 8) != 0 { c.push(0x41); } c.push(0x50 | (r & 7)); }
inline fn x64_pop(c: u8[>..]&, r: u8) { if (r & 8) != 0 { c.push(0x41); } c.push(0x58 | (r & 7)); }
inline fn x64_push_imm32(c: u8[>..]&, imm: i32) { c.push(0x68); emit_i32_le(c, imm); }
inline fn x64_ret(c: u8[>..]&) { c.push(0xC3); }
inline fn x64_jmp_to(c: u8[>..]&, target_off: i64) {
    let rel8 = target_off - (c.len + 2);
    if rel8 >= -128 && rel8 <= 127 {
        c.push(0xEB);
        c.push((rel8 as! i8) as! u8);
    } else {
        c.push(0xE9);
        let d = c.len;
        emit_u32_le(c, 0);
        patch_rel32(c, d, target_off);
    }
}
inline fn x64_mov_rr(c: u8[>..]&, w: bool, dst: u8, src: u8) { emit_rex(c, w, src, 0, dst); c.push(0x89); emit_modrm_reg(c, src, dst); }

inline fn x64_mov_ri32(c: u8[>..]&, dst: u8, imm: u32) {
    if imm == 0 {
        emit_rex(c, false, dst, 0, dst);
        c.push(0x31);
        emit_modrm_reg(c, dst, dst);
        return;
    }
    if (dst & 8) != 0 { c.push(0x41); }
    c.push(0xB8 | (dst & 7));
    emit_u32_le(c, imm);
}

inline fn x64_mov_ri64(c: u8[>..]&, dst: u8, imm: u64) {
    if imm <= 0xFFFFFFFF {
        x64_mov_ri32(c, dst, imm as! u32);
        return;
    }
    emit_rex(c, true, 0, 0, dst);
    c.push(0xB8 | (dst & 7));
    emit_u64_le(c, imm);
}

// `mov dst, [base + disp]` (`w=true` -> 64-bit, `w=false` -> 32-bit zero-extended)
inline fn x64_load_disp(c: u8[>..]&, w: bool, dst: u8, base: u8, disp: i32) {
    emit_rex(c, w, dst, 0, base);
    c.push(0x8B);
    emit_modrm_disp(c, dst, base, disp);
}

// `mov [base + disp], src`
inline fn x64_store_disp(c: u8[>..]&, w: bool, base: u8, disp: i32, src: u8) {
    emit_rex(c, w, src, 0, base);
    c.push(0x89);
    emit_modrm_disp(c, src, base, disp);
}

// `mov byte [base + disp], src_low8`
inline fn x64_store8_disp(c: u8[>..]&, base: u8, disp: i32, src: u8) {
    if (src & 8) != 0 || (base & 8) != 0 || src >= 4 {
        var rex: u8 = 0x40;
        if (src & 8) != 0 { rex |= 0x04; }
        if (base & 8) != 0 { rex |= 0x01; }
        c.push(rex);
    }
    c.push(0x88);
    emit_modrm_disp(c, src, base, disp);
}

// `movzx dst, byte [base + disp]`
inline fn x64_load8u_disp(c: u8[>..]&, dst: u8, base: u8, disp: i32) {
    emit_rex(c, false, dst, 0, base);
    c.push(0x0F); c.push(0xB6);
    emit_modrm_disp(c, dst, base, disp);
}

// `mov dword/qword [base + disp], imm32` (sign-extended to 64-bit when `w=true`)
inline fn x64_store_imm_disp(c: u8[>..]&, w: bool, base: u8, disp: i32, imm: i32) {
    emit_rex(c, w, 0, 0, base);
    c.push(0xC7);
    emit_modrm_disp(c, 0, base, disp);
    emit_i32_le(c, imm);
}

// `lea dst, [base + disp]` (64-bit)
inline fn x64_lea_disp(c: u8[>..]&, dst: u8, base: u8, disp: i32) {
    emit_rex(c, true, dst, 0, base);
    c.push(0x8D);
    emit_modrm_disp(c, dst, base, disp);
}

// `lea dst32, [base + disp]` (32-bit result zero-extended to 64-bit)
inline fn x64_lea_disp32(c: u8[>..]&, dst: u8, base: u8, disp: i32) {
    emit_rex(c, false, dst, 0, base);
    c.push(0x8D);
    emit_modrm_disp(c, dst, base, disp);
}

// `lea dst, [base + index * scale]` (`scale_log2` in 0..3; 64-bit)
inline fn x64_lea_sib(c: u8[>..]&, dst: u8, base: u8, index: u8, scale_log2: u8) {
    emit_rex(c, true, dst, index, base);
    c.push(0x8D);
    emit_modrm_sib(c, dst, base, index, scale_log2);
}

// `lea dst32, [base + index * scale]` (32-bit result zero-extended to 64-bit)
inline fn x64_lea_sib32(c: u8[>..]&, dst: u8, base: u8, index: u8, scale_log2: u8) {
    emit_rex(c, false, dst, index, base);
    c.push(0x8D);
    emit_modrm_sib(c, dst, base, index, scale_log2);
}

// `mov dst, [base + index * scale]`
inline fn x64_load_sib(c: u8[>..]&, w: bool, dst: u8, base: u8, index: u8, scale_log2: u8) {
    emit_rex(c, w, dst, index, base);
    c.push(0x8B);
    emit_modrm_sib(c, dst, base, index, scale_log2);
}

// `mov [base + index * scale], src`
inline fn x64_store_sib(c: u8[>..]&, w: bool, base: u8, index: u8, scale_log2: u8, src: u8) {
    emit_rex(c, w, src, index, base);
    c.push(0x89);
    emit_modrm_sib(c, src, base, index, scale_log2);
}

// Byte/word/dword indexed loads & stores for linear memory `[r13 + idx]`
inline fn x64_load8u_sib(c: u8[>..]&, dst: u8, base: u8, idx: u8) { emit_rex(c, false, dst, idx, base); c.push(0x0F); c.push(0xB6); emit_modrm_sib(c, dst, base, idx, 0); }
inline fn x64_load8u_sib_disp32(c: u8[>..]&, dst: u8, base: u8, idx: u8, disp: i32) { emit_rex(c, false, dst, idx, base); c.push(0x0F); c.push(0xB6); emit_modrm_sib_disp32(c, dst, base, idx, disp); }
inline fn x64_load8s_sib(c: u8[>..]&, w: bool, dst: u8, base: u8, idx: u8) { emit_rex(c, w, dst, idx, base); c.push(0x0F); c.push(0xBE); emit_modrm_sib(c, dst, base, idx, 0); }
inline fn x64_load16u_sib(c: u8[>..]&, dst: u8, base: u8, idx: u8) { emit_rex(c, false, dst, idx, base); c.push(0x0F); c.push(0xB7); emit_modrm_sib(c, dst, base, idx, 0); }
inline fn x64_load16s_sib(c: u8[>..]&, w: bool, dst: u8, base: u8, idx: u8) { emit_rex(c, w, dst, idx, base); c.push(0x0F); c.push(0xBF); emit_modrm_sib(c, dst, base, idx, 0); }
inline fn x64_load32s_sib(c: u8[>..]&, dst: u8, base: u8, idx: u8) { emit_rex(c, true, dst, idx, base); c.push(0x63); emit_modrm_sib(c, dst, base, idx, 0); }

inline fn x64_store8_sib(c: u8[>..]&, base: u8, idx: u8, src: u8) {
    var rex: u8 = 0x40;
    if (src & 8) != 0 { rex |= 0x04; }
    if (idx & 8) != 0 { rex |= 0x02; }
    if (base & 8) != 0 { rex |= 0x01; }
    if rex != 0x40 || src >= 4 { c.push(rex); }
    c.push(0x88);
    emit_modrm_sib(c, src, base, idx, 0);
}

inline fn x64_store8_imm_sib(c: u8[>..]&, base: u8, idx: u8, imm: u8) {
    emit_rex(c, false, 0, idx, base);
    c.push(0xC6);
    emit_modrm_sib(c, 0, base, idx, 0);
    c.push(imm);
}

inline fn x64_store8_imm_sib_disp32(c: u8[>..]&, base: u8, idx: u8, disp: i32, imm: u8) {
    emit_rex(c, false, 0, idx, base);
    c.push(0xC6);
    emit_modrm_sib_disp32(c, 0, base, idx, disp);
    c.push(imm);
}

inline fn x64_store16_sib(c: u8[>..]&, base: u8, idx: u8, src: u8) {
    c.push(0x66);
    emit_rex(c, false, src, idx, base);
    c.push(0x89);
    emit_modrm_sib(c, src, base, idx, 0);
}

// ---- Integer ALU, shifts, rotates, comparisons -----------------------------

// Standard ALU opcodes (`op_rr` = 0x01 add, 0x09 or, 0x21 and, 0x29 sub, 0x31 xor, 0x39 cmp)
inline fn x64_alu_rr(c: u8[>..]&, w: bool, op_rr: u8, dst: u8, src: u8) {
    emit_rex(c, w, src, 0, dst);
    c.push(op_rr);
    emit_modrm_reg(c, src, dst);
}

// `alu dst, imm32` (`ext`: 0=add, 1=or, 4=and, 5=sub, 6=xor, 7=cmp)
inline fn x64_alu_ri(c: u8[>..]&, w: bool, ext: u8, dst: u8, imm: i32) {
    emit_rex(c, w, 0, 0, dst);
    if imm >= -128 && imm <= 127 {
        c.push(0x83);
        emit_modrm_reg(c, ext, dst);
        c.push((imm as! i8) as! u8);
    } else {
        c.push(0x81);
        emit_modrm_reg(c, ext, dst);
        emit_i32_le(c, imm);
    }
}

// `alu reg, [base + disp]` (`op_rm` = 0x03 add, 0x0B or, 0x23 and, 0x2B sub, 0x33 xor, 0x3B cmp)
inline fn x64_alu_rm_disp(c: u8[>..]&, w: bool, op_rm: u8, reg: u8, base: u8, disp: i32) {
    emit_rex(c, w, reg, 0, base);
    c.push(op_rm);
    emit_modrm_disp(c, reg, base, disp);
}

inline fn x64_cmp_rm_disp(c: u8[>..]&, w: bool, reg: u8, base: u8, disp: i32) {
    x64_alu_rm_disp(c, w, 0x3B, reg, base, disp);
}

inline fn x64_cmovcc(c: u8[>..]&, w: bool, cc: u8, dst: u8, src: u8) {
    emit_rex(c, w, dst, 0, src);
    c.push(0x0F);
    c.push(0x40 | cc);
    emit_modrm_reg(c, dst, src);
}

inline fn x64_test_rr(c: u8[>..]&, w: bool, a: u8, b: u8) {
    emit_rex(c, w, b, 0, a);
    c.push(0x85);
    emit_modrm_reg(c, b, a);
}

inline fn x64_imul_rr(c: u8[>..]&, w: bool, dst: u8, src: u8) {
    emit_rex(c, w, dst, 0, src);
    c.push(0x0F); c.push(0xAF);
    emit_modrm_reg(c, dst, src);
}

inline fn x64_imul_ri(c: u8[>..]&, w: bool, dst: u8, src: u8, imm: i32) {
    emit_rex(c, w, dst, 0, src);
    c.push(0x69);
    emit_modrm_reg(c, dst, src);
    emit_i32_le(c, imm);
}

// Shift/rotate by `cl` (`ext`: 0=rol, 1=ror, 4=shl, 5=shr, 7=sar)
inline fn x64_shift_cl(c: u8[>..]&, w: bool, ext: u8, dst: u8) {
    emit_rex(c, w, 0, 0, dst);
    c.push(0xD3);
    emit_modrm_reg(c, ext, dst);
}

// Shift/rotate by imm8 (`ext`: 0=rol, 1=ror, 4=shl, 5=shr, 7=sar)
inline fn x64_shift_imm(c: u8[>..]&, w: bool, ext: u8, dst: u8, imm: u8) {
    emit_rex(c, w, 0, 0, dst);
    c.push(0xC1);
    emit_modrm_reg(c, ext, dst);
    c.push(imm);
}

inline fn x64_cdq(c: u8[>..]&, w: bool) {
    if w { c.push(0x48); }
    c.push(0x99);
}

inline fn x64_div_r(c: u8[>..]&, w: bool, signed_div: bool, divisor: u8) {
    emit_rex(c, w, 0, 0, divisor);
    c.push(0xF7);
    emit_modrm_reg(c, if signed_div { 7 } else { 6 }, divisor);
}

inline fn x64_bsr(c: u8[>..]&, w: bool, dst: u8, src: u8) {
    emit_rex(c, w, dst, 0, src);
    c.push(0x0F); c.push(0xBD);
    emit_modrm_reg(c, dst, src);
}

inline fn x64_bsf(c: u8[>..]&, w: bool, dst: u8, src: u8) {
    emit_rex(c, w, dst, 0, src);
    c.push(0x0F); c.push(0xBC);
    emit_modrm_reg(c, dst, src);
}

inline fn x64_popcnt(c: u8[>..]&, w: bool, dst: u8, src: u8) {
    if dst != src { x64_mov_ri32(c, dst, 0); }
    c.push(0xF3);
    emit_rex(c, w, dst, 0, src);
    c.push(0x0F); c.push(0xB8);
    emit_modrm_reg(c, dst, src);
}

// `lea dst, [rip + rel32]`; returns offset of 4-byte displacement to patch via `patch_rel32`.
inline fn x64_lea_rip_rel32(c: u8[>..]&, dst: u8) -> i64 {
    emit_rex(c, true, dst, 0, 0);
    c.push(0x8D);
    c.push(((dst & 7) << 3) | 0x05);
    let disp_off = c.len;
    emit_u32_le(c, 0);
    return disp_off;
}

inline fn x64_setcc(c: u8[>..]&, cc: u8, dst: u8) {
    if (dst & 8) != 0 || dst >= 4 {
        c.push(if (dst & 8) != 0 { 0x41 } else { 0x40 });
    }
    c.push(0x0F);
    c.push(0x90 | cc);
    emit_modrm_reg(c, 0, dst);
}

inline fn x64_movzx_r_r8(c: u8[>..]&, dst: u8, src: u8) {
    emit_rex(c, false, dst, 0, src);
    if (dst & 8) == 0 && (src & 8) == 0 && src >= 4 { c.push(0x40); }
    c.push(0x0F); c.push(0xB6);
    emit_modrm_reg(c, dst, src);
}

inline fn x64_movsx_r_r8(c: u8[>..]&, w: bool, dst: u8, src: u8) {
    emit_rex(c, w, dst, 0, src);
    if !w && (dst & 8) == 0 && (src & 8) == 0 && src >= 4 { c.push(0x40); }
    c.push(0x0F); c.push(0xBE);
    emit_modrm_reg(c, dst, src);
}

inline fn x64_movsx_r_r16(c: u8[>..]&, w: bool, dst: u8, src: u8) {
    emit_rex(c, w, dst, 0, src);
    c.push(0x0F); c.push(0xBF);
    emit_modrm_reg(c, dst, src);
}

inline fn x64_movsxd(c: u8[>..]&, dst: u8, src: u8) {
    emit_rex(c, true, dst, 0, src);
    c.push(0x63);
    emit_modrm_reg(c, dst, src);
}

// ---- Branches --------------------------------------------------------------

// Emits `call rel32` and returns the offset of the 4-byte displacement to patch.
inline fn x64_call_rel32(c: u8[>..]&) -> i64 {
    c.push(0xE8);
    let disp_off = c.len;
    emit_u32_le(c, 0);
    return disp_off;
}

// Emits `jcc rel8` and returns the offset of the 1-byte displacement to patch.
inline fn x64_jcc_rel8(c: u8[>..]&, cc: u8) -> i64 {
    c.push(0x70 | cc);
    let disp_off = c.len;
    c.push(0);
    return disp_off;
}

// Emits `jmp rel32` and returns the offset of the 4-byte displacement to patch.
inline fn x64_jmp_rel32(c: u8[>..]&) -> i64 {
    c.push(0xE9);
    let disp_off = c.len;
    emit_u32_le(c, 0);
    return disp_off;
}

// Emits `jcc rel32` and returns the offset of the 4-byte displacement to patch.
inline fn x64_jcc_rel32(c: u8[>..]&, cc: u8) -> i64 {
    c.push(0x0F);
    c.push(0x80 | cc);
    let disp_off = c.len;
    emit_u32_le(c, 0);
    return disp_off;
}

inline fn x64_jmp_reg(c: u8[>..]&, r: u8) {
    if (r & 8) != 0 { c.push(0x41); }
    c.push(0xFF);
    emit_modrm_reg(c, 4, r);
}

// ---- SSE2 floating-point (`xmm0..xmm7`; xmm6..xmm7 saved on Win64) ---------

// `movapd dst, src` (register-to-register XMM copy, zero-cycle move elimination)
inline fn x64_xmm_mov_rr(c: u8[>..]&, dst: u8, src: u8) {
    if dst == src { return; }
    c.push(0x66);
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(0x28);
    emit_modrm_reg(c, dst, src);
}

// `movdqu xmm, [base + disp]` (128-bit unaligned load)
inline fn x64_movdqu_load_disp(c: u8[>..]&, xmm: u8, base: u8, disp: i32) {
    c.push(0xF3);
    emit_rex(c, false, xmm, 0, base);
    c.push(0x0F); c.push(0x6F);
    emit_modrm_disp(c, xmm, base, disp);
}

// `movdqu [base + disp], xmm` (128-bit unaligned store)
inline fn x64_movdqu_store_disp(c: u8[>..]&, base: u8, disp: i32, xmm: u8) {
    c.push(0xF3);
    emit_rex(c, false, xmm, 0, base);
    c.push(0x0F); c.push(0x7F);
    emit_modrm_disp(c, xmm, base, disp);
}

// `movsd xmm, [base + disp]` (`is_f64=true`) or `movss` (`is_f64=false`)
inline fn x64_xmm_load_disp(c: u8[>..]&, is_f64: bool, xmm: u8, base: u8, disp: i32) {
    c.push(if is_f64 { 0xF2 } else { 0xF3 });
    emit_rex(c, false, xmm, 0, base);
    c.push(0x0F); c.push(0x10);
    emit_modrm_disp(c, xmm, base, disp);
}

// `movsd [base + disp], xmm` or `movss`
inline fn x64_xmm_store_disp(c: u8[>..]&, is_f64: bool, base: u8, disp: i32, xmm: u8) {
    c.push(if is_f64 { 0xF2 } else { 0xF3 });
    emit_rex(c, false, xmm, 0, base);
    c.push(0x0F); c.push(0x11);
    emit_modrm_disp(c, xmm, base, disp);
}

// `addsd/subsd/mulsd/divsd` (`op` = 0x58 add, 0x5C sub, 0x59 mul, 0x5E div)
inline fn x64_xmm_alu(c: u8[>..]&, is_f64: bool, op: u8, dst: u8, src: u8) {
    c.push(if is_f64 { 0xF2 } else { 0xF3 });
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(op);
    emit_modrm_reg(c, dst, src);
}

// `addsd/subsd/mulsd/divsd dst, [base + disp]` (or `ss`)
inline fn x64_xmm_alu_mem(c: u8[>..]&, is_f64: bool, op: u8, dst: u8, base: u8, disp: i32) {
    c.push(if is_f64 { 0xF2 } else { 0xF3 });
    emit_rex(c, false, dst, 0, base);
    c.push(0x0F); c.push(op);
    emit_modrm_disp(c, dst, base, disp);
}

// `ucomisd xmm_a, xmm_b` (`is_f64=true`) or `ucomiss` (`is_f64=false`)
inline fn x64_ucomi(c: u8[>..]&, is_f64: bool, a: u8, b: u8) {
    if is_f64 { c.push(0x66); }
    emit_rex(c, false, a, 0, b);
    c.push(0x0F); c.push(0x2E);
    emit_modrm_reg(c, a, b);
}

// `ucomisd xmm_a, [base + disp]` (`is_f64=true`) or `ucomiss`
inline fn x64_ucomi_mem(c: u8[>..]&, is_f64: bool, a: u8, base: u8, disp: i32) {
    if is_f64 { c.push(0x66); }
    emit_rex(c, false, a, 0, base);
    c.push(0x0F); c.push(0x2E);
    emit_modrm_disp(c, a, base, disp);
}

// `cvtsi2sd` / `cvtsi2ss` (`w=true` uses 64-bit integer source)
inline fn x64_cvtsi2fp(c: u8[>..]&, is_f64: bool, w: bool, xmm_dst: u8, gpr_src: u8) {
    c.push(if is_f64 { 0xF2 } else { 0xF3 });
    emit_rex(c, w, xmm_dst, 0, gpr_src);
    c.push(0x0F); c.push(0x2A);
    emit_modrm_reg(c, xmm_dst, gpr_src);
}

// `cvtss2sd` (`f32 -> f64`) or `cvtsd2ss` (`f64 -> f32`)
inline fn x64_cvtfp2fp(c: u8[>..]&, f32_to_f64: bool, dst: u8, src: u8) {
    c.push(if f32_to_f64 { 0xF3 } else { 0xF2 });
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(0x5A);
    emit_modrm_reg(c, dst, src);
}

// `pcmpeqd dst, src` (sets all 128 bits to 1 when `dst == src`)
inline fn x64_xmm_pcmpeqd(c: u8[>..]&, dst: u8, src: u8) {
    c.push(0x66);
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(0x76);
    emit_modrm_reg(c, dst, src);
}

// `psrlq`/`psllq` (`is_q=true`) or `psrld`/`pslld` (`is_q=false`) by `imm8`
inline fn x64_xmm_pshift_imm(c: u8[>..]&, is_q: bool, is_left: bool, xmm: u8, imm: u8) {
    c.push(0x66);
    emit_rex(c, false, 0, 0, xmm);
    c.push(0x0F);
    c.push(if is_q { 0x73 } else { 0x72 });
    emit_modrm_reg(c, if is_left { 6 } else { 2 }, xmm);
    c.push(imm);
}

// `andpd`/`andnpd`/`orpd`/`xorpd` (`op` = 0x54 and, 0x55 andn, 0x56 or, 0x57 xor)
inline fn x64_xmm_bitwise(c: u8[>..]&, is_f64: bool, op: u8, dst: u8, src: u8) {
    if is_f64 { c.push(0x66); }
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(op);
    emit_modrm_reg(c, dst, src);
}

// SSE4.1 `roundsd`/`roundss dst, src, mode` (`0x08` nearest, `0x09` floor, `0x0A` ceil, `0x0B` trunc)
inline fn x64_xmm_round(c: u8[>..]&, is_f64: bool, dst: u8, src: u8, mode: u8) {
    c.push(0x66);
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(0x3A);
    c.push(if is_f64 { 0x0B } else { 0x0A });
    emit_modrm_reg(c, dst, src);
    c.push(mode);
}

// ---- AVX VEX-128 3-operand scalar FP (gated by CPUID AVX + OSXSAVE) --------

inline fn x64_vzeroupper(c: u8[>..]&) {
    c.push(0xC5); c.push(0xF8); c.push(0x77);
}

// `v{add,sub,mul,div,sqrt}{sd,ss} dst, src1, src2` (non-destructive 3-operand)
inline fn x64_vex_xmm_rr(c: u8[>..]&, is_f64: bool, op: u8, dst: u8, src1: u8, src2: u8) {
    c.push(0xC4);
    var b1: u8 = 0x41;
    if (dst & 8) == 0 { b1 |= 0x80; }
    if (src2 & 8) == 0 { b1 |= 0x20; }
    c.push(b1);
    let vvvv = (~src1) & 0x0F;
    let pp: u8 = if is_f64 { 0x03 } else { 0x02 };
    c.push((vvvv << 3) | pp);
    c.push(op);
    emit_modrm_reg(c, dst, src2);
}

// `v{add,sub,mul,div}{sd,ss} dst, src1, [base + disp]`
inline fn x64_vex_xmm_rm(c: u8[>..]&, is_f64: bool, op: u8, dst: u8, src1: u8, base: u8, disp: i32) {
    c.push(0xC4);
    var b1: u8 = 0x41;
    if (dst & 8) == 0 { b1 |= 0x80; }
    if (base & 8) == 0 { b1 |= 0x20; }
    c.push(b1);
    let vvvv = (~src1) & 0x0F;
    let pp: u8 = if is_f64 { 0x03 } else { 0x02 };
    c.push((vvvv << 3) | pp);
    c.push(op);
    emit_modrm_disp(c, dst, base, disp);
}

// `vucomisd`/`vucomiss xmm_a, [base + disp]`
inline fn x64_vex_ucomi_mem(c: u8[>..]&, is_f64: bool, a: u8, base: u8, disp: i32) {
    c.push(0xC4);
    var b1: u8 = 0x41;
    if (a & 8) == 0 { b1 |= 0x80; }
    if (base & 8) == 0 { b1 |= 0x20; }
    c.push(b1);
    c.push(if is_f64 { 0x79 } else { 0x78 });
    c.push(0x2E);
    emit_modrm_disp(c, a, base, disp);
}

// ---- SSE2 / SSSE3 / SSE4.1 128-bit vector instructions (`xmm0..xmm5`) ------

// `movdqu xmm, [base + idx]` (128-bit unaligned indexed load)
inline fn x64_movdqu_load_sib(c: u8[>..]&, xmm: u8, base: u8, idx: u8) {
    c.push(0xF3);
    emit_rex(c, false, xmm, idx, base);
    c.push(0x0F); c.push(0x6F);
    emit_modrm_sib(c, xmm, base, idx, 0);
}

// `movdqu [base + idx], xmm` (128-bit unaligned indexed store)
inline fn x64_movdqu_store_sib(c: u8[>..]&, base: u8, idx: u8, xmm: u8) {
    c.push(0xF3);
    emit_rex(c, false, xmm, idx, base);
    c.push(0x0F); c.push(0x7F);
    emit_modrm_sib(c, xmm, base, idx, 0);
}

// `movhpd xmm, [base + disp]` (loads upper 64 bits; preserves bits 0..63)
inline fn x64_movhpd_load_disp(c: u8[>..]&, xmm: u8, base: u8, disp: i32) {
    c.push(0x66);
    emit_rex(c, false, xmm, 0, base);
    c.push(0x0F); c.push(0x16);
    emit_modrm_disp(c, xmm, base, disp);
}

// `movlpd [base + disp], xmm` (stores lower 64 bits)
inline fn x64_movlpd_store_disp(c: u8[>..]&, base: u8, disp: i32, xmm: u8) {
    c.push(0x66);
    emit_rex(c, false, xmm, 0, base);
    c.push(0x0F); c.push(0x13);
    emit_modrm_disp(c, xmm, base, disp);
}

// `movhpd [base + disp], xmm` (stores upper 64 bits)
inline fn x64_movhpd_store_disp(c: u8[>..]&, base: u8, disp: i32, xmm: u8) {
    c.push(0x66);
    emit_rex(c, false, xmm, 0, base);
    c.push(0x0F); c.push(0x17);
    emit_modrm_disp(c, xmm, base, disp);
}

// `movd`/`movq xmm, gpr` (zero-extends to 128 bits)
inline fn x64_movd_to_xmm(c: u8[>..]&, w: bool, xmm: u8, gpr: u8) {
    c.push(0x66);
    emit_rex(c, w, xmm, 0, gpr);
    c.push(0x0F); c.push(0x6E);
    emit_modrm_reg(c, xmm, gpr);
}

// `movd`/`movq gpr, xmm` (extracts low 32/64 bits; `w=false` zero-extends into 64-bit GPR)
inline fn x64_movd_from_xmm(c: u8[>..]&, w: bool, gpr: u8, xmm: u8) {
    c.push(0x66);
    emit_rex(c, w, xmm, 0, gpr);
    c.push(0x0F); c.push(0x7E);
    emit_modrm_reg(c, xmm, gpr);
}

// `66 0F <op> dst, src` (SSE2 packed integer/bitwise/compare ops: padd*, psub*, pmullw, pmuludq,
// pminub/pmaxub/pminsw/pmaxsw, paddusb, packsswb, pand/pandn/por/pxor, pcmpeq*, pcmpgt*, punpck*)
inline fn x64_xmm_op_rr(c: u8[>..]&, op: u8, dst: u8, src: u8) {
    c.push(0x66);
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(op);
    emit_modrm_reg(c, dst, src);
}

// Packed `f32x4` (`is_f64=false`) or `f64x2` (`is_f64=true`) op:
// 0x51 sqrt, 0x54 and, 0x55 andn, 0x56 or, 0x57 xor, 0x58 add, 0x59 mul, 0x5C sub, 0x5D min, 0x5E div, 0x5F max
inline fn x64_xmm_packed_fp(c: u8[>..]&, is_f64: bool, op: u8, dst: u8, src: u8) {
    if is_f64 { c.push(0x66); }
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(op);
    emit_modrm_reg(c, dst, src);
}

// `cmpps`/`cmppd dst, src, pred` (0=eq, 1=lt, 2=le, 3=unord, 4=neq)
inline fn x64_xmm_cmp_fp(c: u8[>..]&, is_f64: bool, dst: u8, src: u8, pred: u8) {
    if is_f64 { c.push(0x66); }
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(0xC2);
    emit_modrm_reg(c, dst, src);
    c.push(pred);
}

// `pshufd dst, src, imm8`
inline fn x64_xmm_pshufd(c: u8[>..]&, dst: u8, src: u8, imm: u8) {
    c.push(0x66);
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(0x70);
    emit_modrm_reg(c, dst, src);
    c.push(imm);
}

// `pshuflw dst, src, imm8`
inline fn x64_xmm_pshuflw(c: u8[>..]&, dst: u8, src: u8, imm: u8) {
    c.push(0xF2);
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(0x70);
    emit_modrm_reg(c, dst, src);
    c.push(imm);
}

// `psrad xmm, imm8` (arithmetic shift right of 32-bit lanes)
inline fn x64_xmm_psrad_imm(c: u8[>..]&, xmm: u8, imm: u8) {
    c.push(0x66);
    emit_rex(c, false, 0, 0, xmm);
    c.push(0x0F); c.push(0x72);
    emit_modrm_reg(c, 4, xmm);
    c.push(imm);
}

// `pmovmskb gpr, xmm` (extracts 16 byte sign bits into low 16 bits of gpr, zero-extended)
inline fn x64_xmm_pmovmskb(c: u8[>..]&, gpr: u8, xmm: u8) {
    c.push(0x66);
    emit_rex(c, false, gpr, 0, xmm);
    c.push(0x0F); c.push(0xD7);
    emit_modrm_reg(c, gpr, xmm);
}

// `movmskps`/`movmskpd gpr, xmm`
inline fn x64_xmm_movmsk(c: u8[>..]&, is_f64: bool, gpr: u8, xmm: u8) {
    if is_f64 { c.push(0x66); }
    emit_rex(c, false, gpr, 0, xmm);
    c.push(0x0F); c.push(0x50);
    emit_modrm_reg(c, gpr, xmm);
}

// `66 0F 38 <op38> dst, src` (SSSE3: 0x00 pshufb, 0x1C..1E pabs*; SSE4.1: 0x29 pcmpeqq, 0x38..3F pmin/max, 0x40 pmulld)
inline fn x64_xmm_op38_rr(c: u8[>..]&, op38: u8, dst: u8, src: u8) {
    c.push(0x66);
    emit_rex(c, false, dst, 0, src);
    c.push(0x0F); c.push(0x38); c.push(op38);
    emit_modrm_reg(c, dst, src);
}

// Loads a repeated 32-bit immediate across all 4 lanes of `xmm` (clobbers `rax`).
inline fn x64_xmm_splat_imm32(c: u8[>..]&, xmm: u8, imm: u32) {
    x64_mov_ri32(c, RAX, imm);
    x64_movd_to_xmm(c, false, xmm, RAX);
    x64_xmm_pshufd(c, xmm, xmm, 0);
}

// Loads a repeated 64-bit immediate across both lanes of `xmm` (clobbers `rax`).
inline fn x64_xmm_splat_imm64(c: u8[>..]&, xmm: u8, imm: u64) {
    x64_mov_ri64(c, RAX, imm);
    x64_movd_to_xmm(c, true, xmm, RAX);
    x64_xmm_pshufd(c, xmm, xmm, 0x44);
}
