// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// x86-64 + SSE2 code generation for scalar integer, floating-point, conversion, and linear memory IR ops.
namespace gosling;

import std;
import .ir;
import .jit_x64;
import .jit_emit;

inline fn jit_emit_alu_rr(c: u8[>..]&, w: bool, op: u8, ins: IrInstr) {
    x64_load_disp(c, w, RAX, R12, jit_reg_off(ins.r1));
    x64_load_disp(c, w, RCX, R12, jit_reg_off(ins.r2));
    x64_alu_rr(c, w, op, RAX, RCX);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
}

inline fn jit_emit_alu_ri32(c: u8[>..]&, ext: u8, ins: IrInstr) {
    x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
    x64_alu_ri(c, false, ext, RAX, ins.imm as! i32);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
}

inline fn jit_emit_shift_cl(c: u8[>..]&, w: bool, ext: u8, ins: IrInstr) {
    x64_load_disp(c, w, RAX, R12, jit_reg_off(ins.r1));
    x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
    x64_shift_cl(c, w, ext, RAX);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
}

inline fn jit_emit_shift_imm32(c: u8[>..]&, ext: u8, ins: IrInstr) {
    x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
    x64_shift_imm(c, false, ext, RAX, (ins.imm & 31) as! u8);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
}

inline fn jit_emit_int_cmp(c: u8[>..]&, w: bool, cc: u8, ins: IrInstr) {
    x64_load_disp(c, w, RAX, R12, jit_reg_off(ins.r1));
    x64_cmp_rm_disp(c, w, RAX, R12, jit_reg_off(ins.r2));
    x64_setcc(c, cc, RAX);
    x64_movzx_r_r8(c, RAX, RAX);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
}

inline fn jit_emit_i32_cmp_imm(c: u8[>..]&, cc: u8, ins: IrInstr) {
    x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
    x64_alu_ri(c, false, 7, RAX, ins.imm as! i32);
    x64_setcc(c, cc, RAX);
    x64_movzx_r_r8(c, RAX, RAX);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
}

inline fn jit_emit_xmm_bin(c: u8[>..]&, is_f64: bool, op: u8, ins: IrInstr) {
    x64_xmm_load_disp(c, is_f64, 0, R12, jit_reg_off(ins.r1));
    x64_xmm_load_disp(c, is_f64, 1, R12, jit_reg_off(ins.r2));
    x64_xmm_alu(c, is_f64, op, 0, 1);
    if !is_f64 { x64_store_imm_disp(c, true, R12, jit_reg_off(ins.r0), 0); }
    x64_xmm_store_disp(c, is_f64, R12, jit_reg_off(ins.r0), 0);
}

inline fn jit_emit_f64_const_bin(c: u8[>..]&, op: u8, ins: IrInstr) {
    x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
    jit_load_const_f64(c, 1, ins.imm);
    x64_xmm_alu(c, true, op, 0, 1);
    x64_xmm_store_disp(c, true, R12, jit_reg_off(ins.r0), 0);
}

// Computes effective address in `rax` and verifies `rax + width <= r14` (unsigned).
fn jit_emit_mem_addr_check(b: JitBuilder&, cur_pc: u32, r_base: u8, off: u32, width: i32, wrap32: bool) {
    let c .= b.code;
    x64_load_disp(c, false, RAX, R12, jit_reg_off(r_base)); // zero-extended u32 base
    if off != 0 {
        if wrap32 {
            x64_alu_ri(c, false, 0, RAX, off as! i32); // 32-bit wrap, zero-extended into rax
        } else if off <= 0x7FFFFFFF {
            x64_alu_ri(c, true, 0, RAX, off as! i32);
        } else {
            x64_mov_ri32(c, RDX, off);
            x64_alu_rr(c, true, 0x01, RAX, RDX);
        }
    }
    x64_lea_disp(c, RCX, RAX, width);
    x64_alu_rr(c, true, 0x39, RCX, R14); // cmp rcx, r14 (end vs mem_len)
    let oob = x64_jcc_rel32(c, CC_A);
    jit_add_bail(b, oob, cur_pc + 1, JIT_TRAP_MEM_OOB, RUN_TRAP);
}

// Emits all linear memory load/store/size IR instructions. Returns true if handled.
fn jit_emit_mem_op(b: JitBuilder&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        I32Load, F32Load, I64Load32U => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 4, false);
            x64_load_sib(c, false, RAX, R13, RAX, 0);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32LoadAdd => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 4, true);
            x64_load_sib(c, false, RAX, R13, RAX, 0);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Load, F64Load => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 8, false);
            x64_load_sib(c, true, RAX, R13, RAX, 0);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Load8S, I64Load8S => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 1, false);
            x64_load8s_sib(c, ins.op == IrOp.I64Load8S, RAX, R13, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Load8U, I64Load8U => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 1, false);
            x64_load8u_sib(c, RAX, R13, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Load8UAdd => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 1, true);
            x64_load8u_sib(c, RAX, R13, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Load16S, I64Load16S => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 2, false);
            x64_load16s_sib(c, ins.op == IrOp.I64Load16S, RAX, R13, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Load16U, I64Load16U => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 2, false);
            x64_load16u_sib(c, RAX, R13, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Load32S => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 4, false);
            x64_load32s_sib(c, RAX, R13, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Store, I64Store32 => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 4, false);
            x64_load_disp(c, false, RDX, R12, jit_reg_off(ins.r2));
            x64_store_sib(c, false, R13, RAX, 0, RDX);
        },
        I32StoreAdd => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 4, true);
            x64_load_disp(c, false, RDX, R12, jit_reg_off(ins.r2));
            x64_store_sib(c, false, R13, RAX, 0, RDX);
        },
        I64Store => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 8, false);
            x64_load_disp(c, true, RDX, R12, jit_reg_off(ins.r2));
            x64_store_sib(c, true, R13, RAX, 0, RDX);
        },
        I32Store8, I64Store8 => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 1, false);
            x64_load_disp(c, false, RDX, R12, jit_reg_off(ins.r2));
            x64_store8_sib(c, R13, RAX, RDX);
        },
        I32Store8Imm, I32Store8ImmAdd => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 1, ins.op == IrOp.I32Store8ImmAdd);
            x64_mov_ri32(c, RDX, ins.r0);
            x64_store8_sib(c, R13, RAX, RDX);
        },
        I32Store16, I64Store16 => {
            jit_emit_mem_addr_check(b, cur_pc, ins.r1, ins.imm, 2, false);
            x64_load_disp(c, false, RDX, R12, jit_reg_off(ins.r2));
            x64_store16_sib(c, R13, RAX, RDX);
        },
        MemorySize => {
            x64_mov_rr(c, true, RAX, R14);
            x64_shift_imm(c, true, 5, RAX, 16);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        _ => { return false; },
    }
    return true;
}

fn jit_emit_i32_op(b: JitBuilder&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        I32Add => { jit_emit_alu_rr(c, false, 0x01, ins); },
        I32Sub => { jit_emit_alu_rr(c, false, 0x29, ins); },
        I32And => { jit_emit_alu_rr(c, false, 0x21, ins); },
        I32Or => { jit_emit_alu_rr(c, false, 0x09, ins); },
        I32Xor => { jit_emit_alu_rr(c, false, 0x31, ins); },
        I32Mul => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_imul_rr(c, false, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32DivS => { jit_emit_div_rem(b, cur_pc, ins, false, true, false); },
        I32DivU => { jit_emit_div_rem(b, cur_pc, ins, false, false, false); },
        I32RemS => { jit_emit_div_rem(b, cur_pc, ins, false, true, true); },
        I32RemU => { jit_emit_div_rem(b, cur_pc, ins, false, false, true); },
        I32Shl => { jit_emit_shift_cl(c, false, 4, ins); },
        I32ShrS => { jit_emit_shift_cl(c, false, 7, ins); },
        I32ShrU => { jit_emit_shift_cl(c, false, 5, ins); },
        I32Rotl => { jit_emit_shift_cl(c, false, 0, ins); },
        I32Rotr => { jit_emit_shift_cl(c, false, 1, ins); },
        I32AddImm => { jit_emit_alu_ri32(c, 0, ins); },
        I32SubImm => { jit_emit_alu_ri32(c, 5, ins); },
        I32AndImm => { jit_emit_alu_ri32(c, 4, ins); },
        I32OrImm => { jit_emit_alu_ri32(c, 1, ins); },
        I32XorImm => { jit_emit_alu_ri32(c, 6, ins); },
        I32MulImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_imul_ri(c, false, RAX, RAX, ins.imm as! i32);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32ShlImm => { jit_emit_shift_imm32(c, 4, ins); },
        I32ShrSImm => { jit_emit_shift_imm32(c, 7, ins); },
        I32ShrUImm => { jit_emit_shift_imm32(c, 5, ins); },
        I32RotlImm => { jit_emit_shift_imm32(c, 0, ins); },
        I32RotrImm => { jit_emit_shift_imm32(c, 1, ins); },
        I32XorRotlImm, I32AddRotlImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, false, if ins.op == IrOp.I32XorRotlImm { 0x31 } else { 0x01 }, RAX, RCX);
            x64_shift_imm(c, false, 0, RAX, (ins.imm & 31) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32XorShrUImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            x64_shift_imm(c, false, 5, RAX, (ins.imm & 31) as! u8);
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r1));
            x64_alu_rr(c, false, 0x31, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Eqz => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_test_rr(c, false, RAX, RAX);
            x64_setcc(c, CC_E, RAX);
            x64_movzx_r_r8(c, RAX, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Clz => { jit_emit_bit_scan(c, ins, false, true); },
        I32Ctz => { jit_emit_bit_scan(c, ins, false, false); },
        I32Eq => { jit_emit_int_cmp(c, false, CC_E, ins); },
        I32Ne => { jit_emit_int_cmp(c, false, CC_NE, ins); },
        I32LtS => { jit_emit_int_cmp(c, false, CC_L, ins); },
        I32LtU => { jit_emit_int_cmp(c, false, CC_B, ins); },
        I32GtS => { jit_emit_int_cmp(c, false, CC_G, ins); },
        I32GtU => { jit_emit_int_cmp(c, false, CC_A, ins); },
        I32LeS => { jit_emit_int_cmp(c, false, CC_LE, ins); },
        I32LeU => { jit_emit_int_cmp(c, false, CC_BE, ins); },
        I32GeS => { jit_emit_int_cmp(c, false, CC_GE, ins); },
        I32GeU => { jit_emit_int_cmp(c, false, CC_AE, ins); },
        I32EqImm => { jit_emit_i32_cmp_imm(c, CC_E, ins); },
        I32NeImm => { jit_emit_i32_cmp_imm(c, CC_NE, ins); },
        I32LtSImm => { jit_emit_i32_cmp_imm(c, CC_L, ins); },
        I32LtUImm => { jit_emit_i32_cmp_imm(c, CC_B, ins); },
        I32GtSImm => { jit_emit_i32_cmp_imm(c, CC_G, ins); },
        I32GtUImm => { jit_emit_i32_cmp_imm(c, CC_A, ins); },
        I32LeSImm => { jit_emit_i32_cmp_imm(c, CC_LE, ins); },
        I32LeUImm => { jit_emit_i32_cmp_imm(c, CC_BE, ins); },
        I32GeSImm => { jit_emit_i32_cmp_imm(c, CC_GE, ins); },
        I32GeUImm => { jit_emit_i32_cmp_imm(c, CC_AE, ins); },
        _ => { return false; },
    }
    return true;
}

fn jit_emit_i64_op(b: JitBuilder&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        I64Add => { jit_emit_alu_rr(c, true, 0x01, ins); },
        I64Sub => { jit_emit_alu_rr(c, true, 0x29, ins); },
        I64And => { jit_emit_alu_rr(c, true, 0x21, ins); },
        I64Or => { jit_emit_alu_rr(c, true, 0x09, ins); },
        I64Xor => { jit_emit_alu_rr(c, true, 0x31, ins); },
        I64Mul => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, true, RCX, R12, jit_reg_off(ins.r2));
            x64_imul_rr(c, true, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64MulConst => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            jit_load_const64(c, RCX, ins.imm);
            x64_imul_rr(c, true, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64XorMulConst => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, true, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, true, 0x31, RAX, RCX);
            jit_load_const64(c, RCX, ins.imm);
            x64_imul_rr(c, true, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64DivS => { jit_emit_div_rem(b, cur_pc, ins, true, true, false); },
        I64DivU => { jit_emit_div_rem(b, cur_pc, ins, true, false, false); },
        I64RemS => { jit_emit_div_rem(b, cur_pc, ins, true, true, true); },
        I64RemU => { jit_emit_div_rem(b, cur_pc, ins, true, false, true); },
        I64Shl => { jit_emit_shift_cl(c, true, 4, ins); },
        I64ShrS => { jit_emit_shift_cl(c, true, 7, ins); },
        I64ShrU => { jit_emit_shift_cl(c, true, 5, ins); },
        I64Rotl => { jit_emit_shift_cl(c, true, 0, ins); },
        I64Rotr => { jit_emit_shift_cl(c, true, 1, ins); },
        I64ShrUImm => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_shift_imm(c, true, 5, RAX, (ins.imm & 63) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Eqz => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_test_rr(c, true, RAX, RAX);
            x64_setcc(c, CC_E, RAX);
            x64_movzx_r_r8(c, RAX, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Clz => { jit_emit_bit_scan(c, ins, true, true); },
        I64Ctz => { jit_emit_bit_scan(c, ins, true, false); },
        I64Eq => { jit_emit_int_cmp(c, true, CC_E, ins); },
        I64Ne => { jit_emit_int_cmp(c, true, CC_NE, ins); },
        I64LtS => { jit_emit_int_cmp(c, true, CC_L, ins); },
        I64LtU => { jit_emit_int_cmp(c, true, CC_B, ins); },
        I64GtS => { jit_emit_int_cmp(c, true, CC_G, ins); },
        I64GtU => { jit_emit_int_cmp(c, true, CC_A, ins); },
        I64LeS => { jit_emit_int_cmp(c, true, CC_LE, ins); },
        I64LeU => { jit_emit_int_cmp(c, true, CC_BE, ins); },
        I64GeS => { jit_emit_int_cmp(c, true, CC_GE, ins); },
        I64GeU => { jit_emit_int_cmp(c, true, CC_AE, ins); },
        _ => { return false; },
    }
    return true;
}

// Emits all `f32`/`f64` arithmetic, comparisons, and fast conversions. Returns true if handled.
fn jit_emit_float_and_conv(b: JitBuilder&, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        F32Add => { jit_emit_xmm_bin(c, false, 0x58, ins); },
        F32Sub => { jit_emit_xmm_bin(c, false, 0x5C, ins); },
        F32Mul => { jit_emit_xmm_bin(c, false, 0x59, ins); },
        F32Div => { jit_emit_xmm_bin(c, false, 0x5E, ins); },
        F32Cmp => {
            x64_xmm_load_disp(c, false, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, false, 1, R12, jit_reg_off(ins.r2));
            jit_emit_fp_cmp(c, false, ins.imm, ins.r0);
        },
        F64Add => { jit_emit_xmm_bin(c, true, 0x58, ins); },
        F64Sub => { jit_emit_xmm_bin(c, true, 0x5C, ins); },
        F64Mul => { jit_emit_xmm_bin(c, true, 0x59, ins); },
        F64Div => { jit_emit_xmm_bin(c, true, 0x5E, ins); },
        F64AddConst => { jit_emit_f64_const_bin(c, 0x58, ins); },
        F64SubConst => { jit_emit_f64_const_bin(c, 0x5C, ins); },
        F64MulConst => { jit_emit_f64_const_bin(c, 0x59, ins); },
        F64MulAdd, F64SubAdd => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_xmm_alu(c, true, if ins.op == IrOp.F64MulAdd { 0x59 } else { 0x5C }, 0, 1);
            x64_xmm_load_disp(c, true, 2, R12, jit_reg_off(ins.imm as! u8));
            x64_xmm_alu(c, true, 0x58, 0, 2);
            x64_xmm_store_disp(c, true, R12, jit_reg_off(ins.r0), 0);
        },
        F64Cmp => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            jit_emit_fp_cmp(c, true, ins.imm, ins.r0);
        },
        F64CmpConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            jit_emit_fp_cmp(c, true, ins.imm, ins.r0);
        },
        I32WrapI64, I64ExtendI32U => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64ExtendI32S, I64Extend32S => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_movsxd(c, RAX, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        F64ConvertI32S, F64ConvertI32U => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cvtsi2fp(c, true, ins.op == IrOp.F64ConvertI32U, 0, RAX);
            x64_xmm_store_disp(c, true, R12, jit_reg_off(ins.r0), 0);
        },
        F32ConvertI32S, F32ConvertI32U => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cvtsi2fp(c, false, ins.op == IrOp.F32ConvertI32U, 0, RAX);
            x64_store_imm_disp(c, true, R12, jit_reg_off(ins.r0), 0);
            x64_xmm_store_disp(c, false, R12, jit_reg_off(ins.r0), 0);
        },
        F64PromoteF32 => {
            x64_xmm_load_disp(c, false, 0, R12, jit_reg_off(ins.r1));
            x64_cvtfp2fp(c, true, 0, 0);
            x64_xmm_store_disp(c, true, R12, jit_reg_off(ins.r0), 0);
        },
        F32DemoteF64 => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_cvtfp2fp(c, false, 0, 0);
            x64_store_imm_disp(c, true, R12, jit_reg_off(ins.r0), 0);
            x64_xmm_store_disp(c, false, R12, jit_reg_off(ins.r0), 0);
        },
        I32Extend8S, I64Extend8S => {
            let w = ins.op == IrOp.I64Extend8S;
            x64_load_disp(c, w, RAX, R12, jit_reg_off(ins.r1));
            x64_movsx_r_r8(c, w, RAX, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Extend16S, I64Extend16S => {
            let w = ins.op == IrOp.I64Extend16S;
            x64_load_disp(c, w, RAX, R12, jit_reg_off(ins.r1));
            x64_movsx_r_r16(c, w, RAX, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        _ => { return false; },
    }
    return true;
}
