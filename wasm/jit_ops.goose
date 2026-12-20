// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Register-cached x86-64 + SSE2 code generation for scalar integer, floating-point,
// conversion, and linear memory IR ops.
namespace gosling;

import std;
import .ir;
import .module;
import .jit_x64;
import .jit_regcache;
import .jit_emit;
import .jit_branch;

inline fn jit_emit_alu_rr(c: u8[>..]&, rc: RegCache&, w: bool, op: u8, comm: bool, ins: IrInstr) {
    if ins.r1 == ins.r2 && (op == 0x29 || op == 0x31) {
        let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
        x64_mov_ri32(c, rd, 0);
        return;
    }
    let p1 = rc_get_gpr(c, rc, ins.r1);
    if ins.r1 == ins.r2 {
        let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
        if rd != p1 { x64_mov_rr(c, w, rd, p1); }
        x64_alu_rr(c, w, op, rd, rd);
        return;
    }
    let p2 = rc_get_gpr(c, rc, ins.r2, p1);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1, p2);
    if rd == p1 {
        x64_alu_rr(c, w, op, rd, p2);
    } else if rd == p2 && comm {
        x64_alu_rr(c, w, op, rd, p1);
    } else if rd == p2 {
        x64_mov_rr(c, w, RAX, p1);
        x64_alu_rr(c, w, op, RAX, p2);
        x64_mov_rr(c, w, rd, RAX);
    } else if op == 0x01 {
        if w {
            x64_lea_sib(c, rd, p1, p2, 0);
        } else {
            x64_lea_sib32(c, rd, p1, p2, 0);
        }
    } else {
        x64_mov_rr(c, w, rd, p1);
        x64_alu_rr(c, w, op, rd, p2);
    }
}

inline fn jit_emit_alu_ri32(c: u8[>..]&, rc: RegCache&, ext: u8, ins: IrInstr) {
    let p1 = rc_get_gpr(c, rc, ins.r1);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
    let imm = ins.imm as! i32;
    if rd == p1 {
        x64_alu_ri(c, false, ext, rd, imm);
    } else if ext == 0 {
        x64_lea_disp32(c, rd, p1, imm);
        // Defense(int32-min-neg): Falls back to mov+sub when ext == 5 and imm equals INT32_MIN instead of negating imm for LEA displacement.
        // Cost: signed 32-bit overflow abort in debug builds or wrong negated displacement.
    } else if ext == 5 && imm != -2147483647 - 1 {
        x64_lea_disp32(c, rd, p1, -imm);
    } else {
        x64_mov_rr(c, false, rd, p1);
        x64_alu_ri(c, false, ext, rd, imm);
    }
}

inline fn jit_emit_imul_rr(c: u8[>..]&, rc: RegCache&, w: bool, ins: IrInstr) {
    let p1 = rc_get_gpr(c, rc, ins.r1);
    if ins.r1 == ins.r2 {
        let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
        if rd != p1 { x64_mov_rr(c, w, rd, p1); }
        x64_imul_rr(c, w, rd, rd);
        return;
    }
    let p2 = rc_get_gpr(c, rc, ins.r2, p1);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1, p2);
    if rd == p1 {
        x64_imul_rr(c, w, rd, p2);
    } else if rd == p2 {
        x64_imul_rr(c, w, rd, p1);
    } else {
        x64_mov_rr(c, w, rd, p1);
        x64_imul_rr(c, w, rd, p2);
    }
}

inline fn jit_emit_shift_cl(c: u8[>..]&, rc: RegCache&, w: bool, ext: u8, ins: IrInstr) {
    let p1 = rc_get_gpr(c, rc, ins.r1);
    let p2 = rc_get_gpr(c, rc, ins.r2, p1);
    x64_mov_rr(c, false, RCX, p2);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
    if rd != p1 { x64_mov_rr(c, w, rd, p1); }
    x64_shift_cl(c, w, ext, rd);
}

inline fn jit_emit_shift_imm32(c: u8[>..]&, rc: RegCache&, ext: u8, ins: IrInstr) {
    let p1 = rc_get_gpr(c, rc, ins.r1);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
    if rd != p1 { x64_mov_rr(c, false, rd, p1); }
    x64_shift_imm(c, false, ext, rd, (ins.imm & 31) as! u8);
}

inline fn jit_emit_int_cmp(c: u8[>..]&, rc: RegCache&, w: bool, cc: u8, ins: IrInstr) {
    let p1 = rc_get_gpr(c, rc, ins.r1);
    let p2 = rc_get_gpr(c, rc, ins.r2, p1);
    x64_alu_rr(c, w, 0x39, p1, p2);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
    x64_setcc(c, cc, rd);
    x64_movzx_r_r8(c, rd, rd);
}

inline fn jit_emit_i32_cmp_imm(c: u8[>..]&, rc: RegCache&, cc: u8, ins: IrInstr) {
    let p1 = rc_get_gpr(c, rc, ins.r1);
    x64_alu_ri(c, false, 7, p1, ins.imm as! i32);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
    x64_setcc(c, cc, rd);
    x64_movzx_r_r8(c, rd, rd);
}

inline fn jit_emit_xmm_bin(c: u8[>..]&, rc: RegCache&, is_f64: bool, op: u8, ins: IrInstr, has_avx: bool) {
    let x1 = rc_get_xmm(c, rc, ins.r1, is_f64);
    if ins.r1 == ins.r2 {
        let xd = rc_alloc_xmm_dst(c, rc, ins.r0, is_f64, x1);
        if has_avx {
            x64_vex_xmm_rr(c, is_f64, op, xd, x1, x1);
        } else {
            if xd != x1 { x64_xmm_mov_rr(c, xd, x1); }
            x64_xmm_alu(c, is_f64, op, xd, xd);
        }
        return;
    }
    let x2 = rc_get_xmm(c, rc, ins.r2, is_f64, x1);
    let xd = rc_alloc_xmm_dst(c, rc, ins.r0, is_f64, x1, x2);
    if has_avx {
        x64_vex_xmm_rr(c, is_f64, op, xd, x1, x2);
    } else if xd == x1 {
        x64_xmm_alu(c, is_f64, op, xd, x2);
    } else if xd == x2 && (op == 0x58 || op == 0x59) {
        x64_xmm_alu(c, is_f64, op, xd, x1);
        // Defense(sse-noncomm-alias): Uses xmm0 scratch when SSE2 destination equals x2 on non-commutative ops (sub, div) because SSE2 overwrites its first operand.
        // Cost: wrong operand order (x2 - x1 or x2 / x1) whenever the allocator aliases xd with x2.
    } else if xd == x2 {
        x64_xmm_mov_rr(c, 0, x1);
        x64_xmm_alu(c, is_f64, op, 0, x2);
        x64_xmm_mov_rr(c, xd, 0);
    } else {
        x64_xmm_mov_rr(c, xd, x1);
        x64_xmm_alu(c, is_f64, op, xd, x2);
    }
}

inline fn jit_emit_f64_const_bin(c: u8[>..]&, rc: RegCache&, op: u8, ins: IrInstr, has_avx: bool) {
    let x1 = rc_get_xmm(c, rc, ins.r1, true);
    let xd = rc_alloc_xmm_dst(c, rc, ins.r0, true, x1);
    let base = if rc.consts_gpr != RC_NO_PROTECT {
        rc.consts_gpr
    } else {
        x64_load_disp(c, true, RDX, RBX, CTX_CONSTS);
        RDX
    };
    let disp = (ins.imm as! i32) * 8;
    if has_avx {
        x64_vex_xmm_rm(c, true, op, xd, x1, base, disp);
    } else {
        if xd != x1 { x64_xmm_mov_rr(c, xd, x1); }
        x64_xmm_alu_mem(c, true, op, xd, base, disp);
    }
}

inline fn jit_emit_fp_unary(
    c:         u8[>..]&,
    rc:        RegCache&,
    is_f64:    bool,
    ins:       IrInstr,
    has_avx:   bool,
    has_sse41: bool,
) -> bool {
    let kind = ins.imm;
    if kind >= FOP_CEIL && kind <= FOP_NEAREST && !has_sse41 {
        return false;
    }
    let x1 = rc_get_xmm(c, rc, ins.r1, is_f64);
    let xd = rc_alloc_xmm_dst(c, rc, ins.r0, is_f64, x1);
    if kind == FOP_ABS {
        x64_xmm_pcmpeqd(c, 0, 0);
        x64_xmm_pshift_imm(c, is_f64, false, 0, 1);
        if xd != x1 { x64_xmm_mov_rr(c, xd, x1); }
        x64_xmm_bitwise(c, is_f64, 0x54, xd, 0);
    } else if kind == FOP_NEG {
        x64_xmm_pcmpeqd(c, 0, 0);
        x64_xmm_pshift_imm(c, is_f64, true, 0, if is_f64 { 63 } else { 31 });
        if xd != x1 { x64_xmm_mov_rr(c, xd, x1); }
        x64_xmm_bitwise(c, is_f64, 0x57, xd, 0);
    } else if kind == FOP_SQRT {
        if has_avx {
            x64_vex_xmm_rr(c, is_f64, 0x51, xd, x1, x1);
        } else {
            x64_xmm_alu(c, is_f64, 0x51, xd, x1);
        }
    } else if kind == FOP_CEIL {
        x64_xmm_round(c, is_f64, xd, x1, 0x0A);
    } else if kind == FOP_FLOOR {
        x64_xmm_round(c, is_f64, xd, x1, 0x09);
    } else if kind == FOP_TRUNC {
        x64_xmm_round(c, is_f64, xd, x1, 0x0B);
    } else if kind == FOP_NEAREST {
        x64_xmm_round(c, is_f64, xd, x1, 0x08);
    } else {
        return false;
    }
    return true;
}

// Computes effective address in `rax` and verifies `rax + width <= r14` (unsigned).
// Elides duplicate checks on identical `(r_base, off, wrap32, width)` within the same basic block
// and uses single-op `cmp rax, r14; jae` for 1-byte loads/stores.
fn jit_emit_mem_addr_check(b: JitBuilder&, rc: RegCache&, cur_pc: u32, r_base: u8, off: u32, width: i32, wrap32: bool) {
    let c .= b.code;
    let rb = rc_get_gpr(c, rc, r_base);
    if off == 0 {
        x64_mov_rr(c, false, RAX, rb); // zero-extended u32 base
    } else if wrap32 {
        x64_lea_disp32(c, RAX, rb, off as! i32); // 32-bit wrap, zero-extended into rax
        // Defense(imm32-sign-ext): Loads offsets > 0x7FFFFFFF via mov edx, off; add rax, rdx instead of add rax, imm32 so high-bit offsets stay unsigned.
        // Cost: x86-64 imm32 sign extension turns large unsigned offsets into negative 64-bit addresses bypassing bounds checks.
    } else if off <= 0x7FFFFFFF {
        x64_mov_rr(c, false, RAX, rb);
        x64_alu_ri(c, true, 0, RAX, off as! i32);
    } else {
        x64_mov_rr(c, false, RAX, rb);
        x64_mov_ri32(c, RDX, off);
        x64_alu_rr(c, true, 0x01, RAX, RDX);
    }
    if rc.mchk_hoist_active && rc.mchk_hoist_vreg == r_base {
        return;
    }
    let w8 = width as! u8;
    // Invariant(mchk-block-cse): Reuses a basic-block memory bounds proof only for matching vreg, offset, wrap32 flag, and width <= rc.mchk_width.
    // Cost: skipping a check after a narrower access or different wrap mode allows out-of-bounds reads or writes.
    if rc.mchk_valid && rc.mchk_vreg == r_base && rc.mchk_off == off && rc.mchk_wrap32 == wrap32 && w8 <= rc.mchk_width {
        return;
    }
    if width == 1 {
        x64_alu_rr(c, true, 0x39, RAX, R14); // cmp rax, r14 (rax >= mem_len <=> rax + 1 > mem_len)
        let oob = x64_jcc_rel32(c, CC_AE);
        jit_add_bail(b, oob, cur_pc + 1, JIT_TRAP_MEM_OOB, RUN_TRAP);
    } else {
        x64_lea_disp(c, RCX, RAX, width);
        x64_alu_rr(c, true, 0x39, RCX, R14); // cmp rcx, r14 (end vs mem_len)
        let oob = x64_jcc_rel32(c, CC_A);
        jit_add_bail(b, oob, cur_pc + 1, JIT_TRAP_MEM_OOB, RUN_TRAP);
    }
    rc.mchk_valid = true;
    rc.mchk_vreg = r_base;
    rc.mchk_off = off;
    rc.mchk_wrap32 = wrap32;
    rc.mchk_width = w8;
}

// Emits all linear memory load/store/size IR instructions. Returns true if handled.
fn jit_emit_mem_op(b: JitBuilder&, rc: RegCache&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        I32Load, F32Load, I64Load32U => {
            if rc.mchk_hoist_active && rc.mchk_hoist_vreg == ins.r1 && ins.imm == 0 {
                let rb = rc_get_gpr(c, rc, ins.r1);
                let rd = rc_alloc_gpr_dst(c, rc, ins.r0, rb);
                x64_load_sib(c, false, rd, R13, rb, 0);
            } else {
                jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 4, false);
                let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
                x64_load_sib(c, false, rd, R13, RAX, 0);
            }
        },
        I32LoadAdd => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 4, true);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_load_sib(c, false, rd, R13, RAX, 0);
        },
        I64Load, F64Load => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 8, false);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_load_sib(c, true, rd, R13, RAX, 0);
        },
        I32Load8S, I64Load8S => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 1, false);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_load8s_sib(c, ins.op == IrOp.I64Load8S, rd, R13, RAX);
        },
        I32Load8U, I64Load8U => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 1, false);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_load8u_sib(c, rd, R13, RAX);
        },
        I32Load8UAdd => {
            if rc.mchk_hoist_active && rc.mchk_hoist_vreg == ins.r1 && ins.imm <= 0x7FFFFFFF {
                let rb = rc_get_gpr(c, rc, ins.r1);
                let rd = rc_alloc_gpr_dst(c, rc, ins.r0, rb);
                if ins.imm == 0 {
                    x64_load8u_sib(c, rd, R13, rb);
                } else {
                    x64_load8u_sib_disp32(c, rd, R13, rb, ins.imm as! i32);
                }
            } else {
                jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 1, true);
                let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
                x64_load8u_sib(c, rd, R13, RAX);
            }
        },
        I32Load16S, I64Load16S => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 2, false);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_load16s_sib(c, ins.op == IrOp.I64Load16S, rd, R13, RAX);
        },
        I32Load16U, I64Load16U => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 2, false);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_load16u_sib(c, rd, R13, RAX);
        },
        I64Load32S => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 4, false);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_load32s_sib(c, rd, R13, RAX);
        },
        I32Store, I64Store32 => {
            if rc.mchk_hoist_active && rc.mchk_hoist_vreg == ins.r1 && ins.imm == 0 {
                let rb = rc_get_gpr(c, rc, ins.r1);
                let rv = rc_get_gpr(c, rc, ins.r2, rb);
                x64_store_sib(c, false, R13, rb, 0, rv);
            } else {
                jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 4, false);
                let rv = rc_get_gpr(c, rc, ins.r2);
                x64_store_sib(c, false, R13, RAX, 0, rv);
            }
        },
        I32StoreAdd => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 4, true);
            let rv = rc_get_gpr(c, rc, ins.r2);
            x64_store_sib(c, false, R13, RAX, 0, rv);
        },
        I64Store => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 8, false);
            let rv = rc_get_gpr(c, rc, ins.r2);
            x64_store_sib(c, true, R13, RAX, 0, rv);
        },
        I32Store8, I64Store8 => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 1, false);
            let rv = rc_get_gpr(c, rc, ins.r2);
            x64_store8_sib(c, R13, RAX, rv);
        },
        I32Store8Imm, I32Store8ImmAdd => {
            if rc.mchk_hoist_active && rc.mchk_hoist_vreg == ins.r1 && ins.imm <= 0x7FFFFFFF {
                let rb = rc_get_gpr(c, rc, ins.r1);
                if ins.imm == 0 {
                    x64_store8_imm_sib(c, R13, rb, ins.r0);
                } else {
                    x64_store8_imm_sib_disp32(c, R13, rb, ins.imm as! i32, ins.r0);
                }
            } else {
                jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 1, ins.op == IrOp.I32Store8ImmAdd);
                x64_store8_imm_sib(c, R13, RAX, ins.r0);
            }
        },
        I32Store16, I64Store16 => {
            jit_emit_mem_addr_check(b, rc, cur_pc, ins.r1, ins.imm, 2, false);
            let rv = rc_get_gpr(c, rc, ins.r2);
            x64_store16_sib(c, R13, RAX, rv);
        },
        MemorySize => {
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_mov_rr(c, true, rd, R14);
            x64_shift_imm(c, true, 5, rd, 16);
        },
        _ => { return false; },
    }
    return true;
}

fn jit_emit_i32_op(b: JitBuilder&, rc: RegCache&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        I32Add => { jit_emit_alu_rr(c, rc, false, 0x01, true, ins); },
        I32Sub => { jit_emit_alu_rr(c, rc, false, 0x29, false, ins); },
        I32And => { jit_emit_alu_rr(c, rc, false, 0x21, true, ins); },
        I32Or => { jit_emit_alu_rr(c, rc, false, 0x09, true, ins); },
        I32Xor => { jit_emit_alu_rr(c, rc, false, 0x31, true, ins); },
        I32Mul => { jit_emit_imul_rr(c, rc, false, ins); },
        I32DivS => { jit_emit_div_rem(b, rc, cur_pc, ins, false, true, false); },
        I32DivU => { jit_emit_div_rem(b, rc, cur_pc, ins, false, false, false); },
        I32RemS => { jit_emit_div_rem(b, rc, cur_pc, ins, false, true, true); },
        I32RemU => { jit_emit_div_rem(b, rc, cur_pc, ins, false, false, true); },
        I32Shl => { jit_emit_shift_cl(c, rc, false, 4, ins); },
        I32ShrS => { jit_emit_shift_cl(c, rc, false, 7, ins); },
        I32ShrU => { jit_emit_shift_cl(c, rc, false, 5, ins); },
        I32Rotl => { jit_emit_shift_cl(c, rc, false, 0, ins); },
        I32Rotr => { jit_emit_shift_cl(c, rc, false, 1, ins); },
        I32AddImm => { jit_emit_alu_ri32(c, rc, 0, ins); },
        I32SubImm => { jit_emit_alu_ri32(c, rc, 5, ins); },
        I32AndImm => { jit_emit_alu_ri32(c, rc, 4, ins); },
        I32OrImm => { jit_emit_alu_ri32(c, rc, 1, ins); },
        I32XorImm => { jit_emit_alu_ri32(c, rc, 6, ins); },
        I32MulImm => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            x64_imul_ri(c, false, rd, p1, ins.imm as! i32);
        },
        I32ShlImm => { jit_emit_shift_imm32(c, rc, 4, ins); },
        I32ShrSImm => { jit_emit_shift_imm32(c, rc, 7, ins); },
        I32ShrUImm => { jit_emit_shift_imm32(c, rc, 5, ins); },
        I32RotlImm => { jit_emit_shift_imm32(c, rc, 0, ins); },
        I32RotrImm => { jit_emit_shift_imm32(c, rc, 1, ins); },
        I32XorRotlImm, I32AddRotlImm => {
            let op: u8 = if ins.op == IrOp.I32XorRotlImm { 0x31 } else { 0x01 };
            jit_emit_alu_rr(c, rc, false, op, true, ins);
            let rd = rc_get_gpr(c, rc, ins.r0);
            x64_shift_imm(c, false, 0, rd, (ins.imm & 31) as! u8);
            rc_mark_gpr_dirty(rc, ins.r0);
        },
        I32XorShrUImm => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let p2 = rc_get_gpr(c, rc, ins.r2, p1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1, p2);
            let sh = (ins.imm & 31) as! u8;
            if rd != p1 && rd != p2 {
                x64_mov_rr(c, false, rd, p2);
                x64_shift_imm(c, false, 5, rd, sh);
                x64_alu_rr(c, false, 0x31, rd, p1);
            } else if rd == p2 && rd != p1 {
                x64_shift_imm(c, false, 5, rd, sh);
                x64_alu_rr(c, false, 0x31, rd, p1);
            } else {
                x64_mov_rr(c, false, RAX, p2);
                x64_shift_imm(c, false, 5, RAX, sh);
                x64_alu_rr(c, false, 0x31, rd, RAX);
            }
        },
        I32Eqz => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            x64_test_rr(c, false, p1, p1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_setcc(c, CC_E, rd);
            x64_movzx_r_r8(c, rd, rd);
        },
        I32Clz => { jit_emit_bit_scan(c, rc, ins, false, true); },
        I32Ctz => { jit_emit_bit_scan(c, rc, ins, false, false); },
        I32Popcnt => {
            if (b.cpu_feats & CPU_FEAT_POPCNT) == 0 { return false; }
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            x64_popcnt(c, false, rd, p1);
        },
        I32Eq => { jit_emit_int_cmp(c, rc, false, CC_E, ins); },
        I32Ne => { jit_emit_int_cmp(c, rc, false, CC_NE, ins); },
        I32LtS => { jit_emit_int_cmp(c, rc, false, CC_L, ins); },
        I32LtU => { jit_emit_int_cmp(c, rc, false, CC_B, ins); },
        I32GtS => { jit_emit_int_cmp(c, rc, false, CC_G, ins); },
        I32GtU => { jit_emit_int_cmp(c, rc, false, CC_A, ins); },
        I32LeS => { jit_emit_int_cmp(c, rc, false, CC_LE, ins); },
        I32LeU => { jit_emit_int_cmp(c, rc, false, CC_BE, ins); },
        I32GeS => { jit_emit_int_cmp(c, rc, false, CC_GE, ins); },
        I32GeU => { jit_emit_int_cmp(c, rc, false, CC_AE, ins); },
        I32EqImm => { jit_emit_i32_cmp_imm(c, rc, CC_E, ins); },
        I32NeImm => { jit_emit_i32_cmp_imm(c, rc, CC_NE, ins); },
        I32LtSImm => { jit_emit_i32_cmp_imm(c, rc, CC_L, ins); },
        I32LtUImm => { jit_emit_i32_cmp_imm(c, rc, CC_B, ins); },
        I32GtSImm => { jit_emit_i32_cmp_imm(c, rc, CC_G, ins); },
        I32GtUImm => { jit_emit_i32_cmp_imm(c, rc, CC_A, ins); },
        I32LeSImm => { jit_emit_i32_cmp_imm(c, rc, CC_LE, ins); },
        I32LeUImm => { jit_emit_i32_cmp_imm(c, rc, CC_BE, ins); },
        I32GeSImm => { jit_emit_i32_cmp_imm(c, rc, CC_GE, ins); },
        I32GeUImm => { jit_emit_i32_cmp_imm(c, rc, CC_AE, ins); },
        _ => { return false; },
    }
    return true;
}

fn jit_emit_i64_op(b: JitBuilder&, rc: RegCache&, const64: const u64[:], cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        I64Add => { jit_emit_alu_rr(c, rc, true, 0x01, true, ins); },
        I64Sub => { jit_emit_alu_rr(c, rc, true, 0x29, false, ins); },
        I64And => { jit_emit_alu_rr(c, rc, true, 0x21, true, ins); },
        I64Or => { jit_emit_alu_rr(c, rc, true, 0x09, true, ins); },
        I64Xor => { jit_emit_alu_rr(c, rc, true, 0x31, true, ins); },
        I64Mul => { jit_emit_imul_rr(c, rc, true, ins); },
        I64MulConst => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            let ci: i64 = ins.imm;
            if ci >= 0 && ci < const64.len {
                let cv = const64[ci] as! i64;
                if cv >= -2147483648 && cv <= 2147483647 {
                    x64_imul_ri(c, true, rd, p1, cv as! i32);
                } else {
                    if rd != p1 { x64_mov_rr(c, true, rd, p1); }
                    x64_mov_ri64(c, RCX, const64[ci]);
                    x64_imul_rr(c, true, rd, RCX);
                }
            } else {
                if rd != p1 { x64_mov_rr(c, true, rd, p1); }
                jit_load_const64(c, RCX, ins.imm);
                x64_imul_rr(c, true, rd, RCX);
            }
        },
        I64XorMulConst => {
            jit_emit_alu_rr(c, rc, true, 0x31, true, ins);
            let rd = rc_get_gpr(c, rc, ins.r0);
            let ci: i64 = ins.imm;
            if ci >= 0 && ci < const64.len {
                let cv = const64[ci] as! i64;
                if cv >= -2147483648 && cv <= 2147483647 {
                    x64_imul_ri(c, true, rd, rd, cv as! i32);
                } else {
                    x64_mov_ri64(c, RCX, const64[ci]);
                    x64_imul_rr(c, true, rd, RCX);
                }
            } else {
                jit_load_const64(c, RCX, ins.imm);
                x64_imul_rr(c, true, rd, RCX);
            }
            rc_mark_gpr_dirty(rc, ins.r0);
        },
        I64DivS => { jit_emit_div_rem(b, rc, cur_pc, ins, true, true, false); },
        I64DivU => { jit_emit_div_rem(b, rc, cur_pc, ins, true, false, false); },
        I64RemS => { jit_emit_div_rem(b, rc, cur_pc, ins, true, true, true); },
        I64RemU => { jit_emit_div_rem(b, rc, cur_pc, ins, true, false, true); },
        I64Shl => { jit_emit_shift_cl(c, rc, true, 4, ins); },
        I64ShrS => { jit_emit_shift_cl(c, rc, true, 7, ins); },
        I64ShrU => { jit_emit_shift_cl(c, rc, true, 5, ins); },
        I64Rotl => { jit_emit_shift_cl(c, rc, true, 0, ins); },
        I64Rotr => { jit_emit_shift_cl(c, rc, true, 1, ins); },
        I64ShrUImm => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            if rd != p1 { x64_mov_rr(c, true, rd, p1); }
            x64_shift_imm(c, true, 5, rd, (ins.imm & 63) as! u8);
        },
        I64Eqz => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            x64_test_rr(c, true, p1, p1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_setcc(c, CC_E, rd);
            x64_movzx_r_r8(c, rd, rd);
        },
        I64Clz => { jit_emit_bit_scan(c, rc, ins, true, true); },
        I64Ctz => { jit_emit_bit_scan(c, rc, ins, true, false); },
        I64Popcnt => {
            if (b.cpu_feats & CPU_FEAT_POPCNT) == 0 { return false; }
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            x64_popcnt(c, true, rd, p1);
        },
        I64Eq => { jit_emit_int_cmp(c, rc, true, CC_E, ins); },
        I64Ne => { jit_emit_int_cmp(c, rc, true, CC_NE, ins); },
        I64LtS => { jit_emit_int_cmp(c, rc, true, CC_L, ins); },
        I64LtU => { jit_emit_int_cmp(c, rc, true, CC_B, ins); },
        I64GtS => { jit_emit_int_cmp(c, rc, true, CC_G, ins); },
        I64GtU => { jit_emit_int_cmp(c, rc, true, CC_A, ins); },
        I64LeS => { jit_emit_int_cmp(c, rc, true, CC_LE, ins); },
        I64LeU => { jit_emit_int_cmp(c, rc, true, CC_BE, ins); },
        I64GeS => { jit_emit_int_cmp(c, rc, true, CC_GE, ins); },
        I64GeU => { jit_emit_int_cmp(c, rc, true, CC_AE, ins); },
        _ => { return false; },
    }
    return true;
}

// Emits all `f32`/`f64` arithmetic, comparisons, and fast conversions. Returns true if handled.
fn jit_emit_float_and_conv(c: u8[>..]&, rc: RegCache&, ins: IrInstr, cpu_feats: i32) -> bool {
    let has_avx = (cpu_feats & CPU_FEAT_AVX) != 0;
    let has_sse41 = (cpu_feats & CPU_FEAT_SSE41) != 0;
    match ins.op {
        F32Add => { jit_emit_xmm_bin(c, rc, false, 0x58, ins, has_avx); },
        F32Sub => { jit_emit_xmm_bin(c, rc, false, 0x5C, ins, has_avx); },
        F32Mul => { jit_emit_xmm_bin(c, rc, false, 0x59, ins, has_avx); },
        F32Div => { jit_emit_xmm_bin(c, rc, false, 0x5E, ins, has_avx); },
        F32Unary => { return jit_emit_fp_unary(c, rc, false, ins, has_avx, has_sse41); },
        F64Unary => { return jit_emit_fp_unary(c, rc, true, ins, has_avx, has_sse41); },
        F32MinMax, F64MinMax => {
            // Quirk(ieee754-minmax-nan): Delegates f32/f64 min and max to cold helpers instead of x86 minss/minsd, emitting only copysign inline.
            // Cost: x86 minss/minsd return the second operand on NaN or -0.0 mismatches, violating Wasm IEEE-754 semantics.
            if ins.imm != FMM_COPYSIGN { return false; }
            let is_f64 = ins.op == IrOp.F64MinMax;
            let x1 = rc_get_xmm(c, rc, ins.r1, is_f64);
            let x2 = rc_get_xmm(c, rc, ins.r2, is_f64, x1);
            let xd = rc_alloc_xmm_dst(c, rc, ins.r0, is_f64, x1, x2);
            x64_xmm_pcmpeqd(c, 0, 0);
            x64_xmm_pshift_imm(c, is_f64, true, 0, if is_f64 { 63 } else { 31 });
            x64_xmm_mov_rr(c, 1, x2);
            x64_xmm_bitwise(c, is_f64, 0x54, 1, 0);
            x64_xmm_bitwise(c, is_f64, 0x55, 0, x1);
            x64_xmm_bitwise(c, is_f64, 0x56, 0, 1);
            x64_xmm_mov_rr(c, xd, 0);
        },
        F32Cmp => {
            let x1 = rc_get_xmm(c, rc, ins.r1, false);
            let x2 = rc_get_xmm(c, rc, ins.r2, false, x1);
            jit_emit_fp_cmp(c, rc, false, ins.imm, ins.r0, x1, x2);
        },
        F64Add => { jit_emit_xmm_bin(c, rc, true, 0x58, ins, has_avx); },
        F64Sub => { jit_emit_xmm_bin(c, rc, true, 0x5C, ins, has_avx); },
        F64Mul => { jit_emit_xmm_bin(c, rc, true, 0x59, ins, has_avx); },
        F64Div => { jit_emit_xmm_bin(c, rc, true, 0x5E, ins, has_avx); },
        F64AddConst => { jit_emit_f64_const_bin(c, rc, 0x58, ins, has_avx); },
        F64SubConst => { jit_emit_f64_const_bin(c, rc, 0x5C, ins, has_avx); },
        F64MulConst => { jit_emit_f64_const_bin(c, rc, 0x59, ins, has_avx); },
        F64MulAdd, F64SubAdd => {
            let x1 = rc_get_xmm(c, rc, ins.r1, true);
            let x2 = rc_get_xmm(c, rc, ins.r2, true, x1);
            let x3 = rc_get_xmm(c, rc, ins.imm as! u8, true, x1, x2);
            let xd = rc_alloc_xmm_dst(c, rc, ins.r0, true, x2, x3);
            let op1: u8 = if ins.op == IrOp.F64MulAdd { 0x59 } else { 0x5C };
            if has_avx {
                if xd != x3 {
                    x64_vex_xmm_rr(c, true, op1, xd, x1, x2);
                    x64_vex_xmm_rr(c, true, 0x58, xd, xd, x3);
                } else {
                    x64_vex_xmm_rr(c, true, op1, 0, x1, x2);
                    x64_vex_xmm_rr(c, true, 0x58, xd, 0, x3);
                }
            } else if xd != x2 && xd != x3 {
                if xd != x1 { x64_xmm_mov_rr(c, xd, x1); }
                x64_xmm_alu(c, true, op1, xd, x2);
                x64_xmm_alu(c, true, 0x58, xd, x3);
            } else if ins.op == IrOp.F64MulAdd && xd == x2 && xd != x3 {
                x64_xmm_alu(c, true, 0x59, xd, x1);
                x64_xmm_alu(c, true, 0x58, xd, x3);
            } else if xd == x3 && xd != x1 && xd != x2 {
                x64_xmm_mov_rr(c, 0, x1);
                x64_xmm_alu(c, true, op1, 0, x2);
                x64_xmm_alu(c, true, 0x58, xd, 0);
            } else {
                x64_xmm_mov_rr(c, 0, x1);
                x64_xmm_alu(c, true, op1, 0, x2);
                x64_xmm_alu(c, true, 0x58, 0, x3);
                x64_xmm_mov_rr(c, xd, 0);
            }
        },
        F64Cmp => {
            let x1 = rc_get_xmm(c, rc, ins.r1, true);
            let x2 = rc_get_xmm(c, rc, ins.r2, true, x1);
            jit_emit_fp_cmp(c, rc, true, ins.imm, ins.r0, x1, x2);
        },
        F64CmpConst => {
            // `ins.imm` = const64 table index, `ins.r2` = FCMP_* comparison code
            let x1 = rc_get_xmm(c, rc, ins.r1, true);
            jit_load_const_f64(c, 1, ins.imm);
            jit_emit_fp_cmp(c, rc, true, ins.r2, ins.r0, x1, 1);
        },
        I32WrapI64, I64ExtendI32U => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            x64_mov_rr(c, false, rd, p1);
        },
        I64ExtendI32S, I64Extend32S => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            x64_movsxd(c, rd, p1);
        },
        F64ConvertI32S, F64ConvertI32U => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let is_u = ins.op == IrOp.F64ConvertI32U;
            if is_u { x64_mov_rr(c, false, RAX, p1); }
            let xd = rc_alloc_xmm_dst(c, rc, ins.r0, true);
            x64_cvtsi2fp(c, true, is_u, xd, if is_u { RAX } else { p1 });
        },
        F32ConvertI32S, F32ConvertI32U => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let is_u = ins.op == IrOp.F32ConvertI32U;
            if is_u { x64_mov_rr(c, false, RAX, p1); }
            let xd = rc_alloc_xmm_dst(c, rc, ins.r0, false);
            x64_cvtsi2fp(c, false, is_u, xd, if is_u { RAX } else { p1 });
        },
        F64PromoteF32 => {
            let x1 = rc_get_xmm(c, rc, ins.r1, false);
            let xd = rc_alloc_xmm_dst(c, rc, ins.r0, true, x1);
            x64_cvtfp2fp(c, true, xd, x1);
        },
        F32DemoteF64 => {
            let x1 = rc_get_xmm(c, rc, ins.r1, true);
            let xd = rc_alloc_xmm_dst(c, rc, ins.r0, false, x1);
            x64_cvtfp2fp(c, false, xd, x1);
        },
        I32Extend8S, I64Extend8S => {
            let w = ins.op == IrOp.I64Extend8S;
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            x64_movsx_r_r8(c, w, rd, p1);
        },
        I32Extend16S, I64Extend16S => {
            let w = ins.op == IrOp.I64Extend16S;
            let p1 = rc_get_gpr(c, rc, ins.r1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
            x64_movsx_r_r16(c, w, rd, p1);
        },
        _ => { return false; },
    }
    return true;
}
