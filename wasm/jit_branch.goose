// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// x86-64 code generation for branches, fused compare-branch superinstructions,
// `br_table`, globals, moves, select, and reference ops.
namespace gosling;

import std;
import .ir;
import .module;
import .state;
import .jit_x64;
import .jit_emit;

inline fn jit_emit_i32_br(b: JitBuilder&, cur_pc: u32, ins: IrInstr, inv_cc: u8) {
    let c .= b.code;
    x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
    x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
    jit_emit_cond_fuel_branch(b, inv_cc, ins.r0, cur_pc, ins.imm);
}

inline fn jit_emit_i32_br_imm(b: JitBuilder&, cur_pc: u32, ins: IrInstr, inv_cc: u8, signed_imm: bool) {
    let c .= b.code;
    let imm_v: i32 = if signed_imm { ins.r2 as! i8 } else { ins.r2 };
    x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
    x64_alu_ri(c, false, 7, RAX, imm_v);
    jit_emit_cond_fuel_branch(b, inv_cc, ins.r0, cur_pc, ins.imm);
}

inline fn jit_emit_f64_br(b: JitBuilder&, cur_pc: u32, ins: IrInstr, swap: bool, inv_cc: u8, is_const: bool) {
    let c .= b.code;
    x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
    if is_const {
        jit_load_const_f64(c, 1, ins.r2);
    } else {
        x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
    }
    x64_ucomi(c, true, if swap { 1 } else { 0 }, if swap { 0 } else { 1 });
    jit_emit_cond_fuel_branch(b, inv_cc, ins.r0, cur_pc, ins.imm);
}

inline fn jit_emit_add_br(b: JitBuilder&, ins: IrInstr, inv_cc: u8) {
    let c .= b.code;
    x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
    x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r1));
    x64_alu_rr(c, false, 0x01, RAX, RCX);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
    x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
    jit_emit_cond_fuel_branch(b, inv_cc, 4, ins.imm, ins.imm);
}

inline fn jit_emit_inc_br(b: JitBuilder&, ins: IrInstr, inv_cc: u8) {
    let c .= b.code;
    x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
    x64_alu_ri(c, false, 0, RAX, 1);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
    x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
    jit_emit_cond_fuel_branch(b, inv_cc, ins.r2, ins.imm, ins.imm);
}

fn jit_emit_branch_op(b: JitBuilder&, mod: const Module&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        Br => { jit_emit_fuel_jump(b, ins.r0, cur_pc, ins.imm); },
        BrIf, BrIfZero => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_test_rr(c, false, RAX, RAX);
            jit_emit_cond_fuel_branch(b, if ins.op == IrOp.BrIf { CC_E } else { CC_NE }, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32Eq => { jit_emit_i32_br(b, cur_pc, ins, CC_NE); },
        BrIfI32Ne => { jit_emit_i32_br(b, cur_pc, ins, CC_E); },
        BrIfI32LtS => { jit_emit_i32_br(b, cur_pc, ins, CC_GE); },
        BrIfI32LtU => { jit_emit_i32_br(b, cur_pc, ins, CC_AE); },
        BrIfI32GtS => { jit_emit_i32_br(b, cur_pc, ins, CC_LE); },
        BrIfI32GtU => { jit_emit_i32_br(b, cur_pc, ins, CC_BE); },
        BrIfI32LeS => { jit_emit_i32_br(b, cur_pc, ins, CC_G); },
        BrIfI32LeU => { jit_emit_i32_br(b, cur_pc, ins, CC_A); },
        BrIfI32GeS => { jit_emit_i32_br(b, cur_pc, ins, CC_L); },
        BrIfI32GeU => { jit_emit_i32_br(b, cur_pc, ins, CC_B); },
        BrIfI32EqImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_NE, true); },
        BrIfI32NeImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_E, true); },
        BrIfI32LtSImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_GE, true); },
        BrIfI32LtUImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_AE, false); },
        BrIfI32GtSImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_LE, true); },
        BrIfI32GtUImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_BE, false); },
        BrIfI32LeSImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_G, true); },
        BrIfI32LeUImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_A, false); },
        BrIfI32GeSImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_L, true); },
        BrIfI32GeUImm => { jit_emit_i32_br_imm(b, cur_pc, ins, CC_B, false); },
        BrIfF64Lt => { jit_emit_f64_br(b, cur_pc, ins, true, CC_BE, false); },
        BrIfF64Gt => { jit_emit_f64_br(b, cur_pc, ins, false, CC_BE, false); },
        BrIfF64Le => { jit_emit_f64_br(b, cur_pc, ins, true, CC_B, false); },
        BrIfF64Ge => { jit_emit_f64_br(b, cur_pc, ins, false, CC_B, false); },
        BrIfNotF64Lt => { jit_emit_f64_br(b, cur_pc, ins, true, CC_A, false); },
        BrIfNotF64Gt => { jit_emit_f64_br(b, cur_pc, ins, false, CC_A, false); },
        BrIfNotF64Le => { jit_emit_f64_br(b, cur_pc, ins, true, CC_AE, false); },
        BrIfNotF64Ge => { jit_emit_f64_br(b, cur_pc, ins, false, CC_AE, false); },
        BrIfF64LtConst => { jit_emit_f64_br(b, cur_pc, ins, true, CC_BE, true); },
        BrIfF64GtConst => { jit_emit_f64_br(b, cur_pc, ins, false, CC_BE, true); },
        BrIfF64LeConst => { jit_emit_f64_br(b, cur_pc, ins, true, CC_B, true); },
        BrIfF64GeConst => { jit_emit_f64_br(b, cur_pc, ins, false, CC_B, true); },
        BrIfNotF64LtConst => { jit_emit_f64_br(b, cur_pc, ins, true, CC_A, true); },
        BrIfNotF64GtConst => { jit_emit_f64_br(b, cur_pc, ins, false, CC_A, true); },
        BrIfNotF64LeConst => { jit_emit_f64_br(b, cur_pc, ins, true, CC_AE, true); },
        BrIfNotF64GeConst => { jit_emit_f64_br(b, cur_pc, ins, false, CC_AE, true); },
        I32AddBrIfLeS => { jit_emit_add_br(b, ins, CC_G); },
        I32AddBrIfLtS => { jit_emit_add_br(b, ins, CC_GE); },
        I32AddBrIfLeU => { jit_emit_add_br(b, ins, CC_A); },
        I32AddBrIfLtU => { jit_emit_add_br(b, ins, CC_AE); },
        I32AddBrIfNe => { jit_emit_add_br(b, ins, CC_E); },
        I32IncBrIfLtS => { jit_emit_inc_br(b, ins, CC_GE); },
        I32IncBrIfLeS => { jit_emit_inc_br(b, ins, CC_G); },
        I32IncBrIfLtU => { jit_emit_inc_br(b, ins, CC_AE); },
        I32IncBrIfLeU => { jit_emit_inc_br(b, ins, CC_A); },
        I32IncBrIfNe => { jit_emit_inc_br(b, ins, CC_E); },
        I32AddImmBrIfNe => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_alu_ri(c, false, 0, RAX, ins.r2);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            jit_emit_cond_fuel_branch(b, CC_E, 4, ins.imm, ins.imm);
        },
        I32DecBrIf => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_alu_ri(c, false, 5, RAX, 1);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_test_rr(c, false, RAX, RAX);
            jit_emit_cond_fuel_branch(b, CC_E, ins.r1, ins.imm, ins.imm);
        },
        F64AddBrIfGtConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r0));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r1));
            x64_xmm_alu(c, true, 0x58, 0, 1);
            jit_load_const_f64(c, 2, ins.r2);
            x64_ucomi(c, true, 0, 2);
            jit_emit_cond_fuel_branch(b, CC_BE, 2, cur_pc, ins.imm);
        },
        BrTable => {
            let bi: i64 = ins.imm;
            guard bi < mod.br_tables.len else { return false; }
            jit_emit_fuel_check(b, ins.r0, cur_pc);
            let desc = mod.br_tables[bi];
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, desc.count as! i32);
            let in_r = x64_jcc_rel32(c, CC_B);
            x64_mov_ri32(c, RAX, desc.default_pc);
            let go_t = x64_jmp_rel32(c);
            patch_rel32(c, in_r, c.len);
            if desc.start != 0 {
                x64_alu_ri(c, false, 0, RAX, desc.start as! i32);
            }
            patch_rel32(c, go_t, c.len);
            x64_load_disp(c, true, RDX, RBX, CTX_BR_TARGETS);
            x64_load_sib(c, false, RAX, RDX, RAX, 2);
            jit_emit_jmp_pc_eax(c);
        },
        _ => { return false; },
    }
    return true;
}

fn jit_emit_misc_op(b: JitBuilder&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        Nop => {},
        TrapUnreach => { jit_emit_exit_now(b, cur_pc + 1, JIT_TRAP_UNREACH, RUN_TRAP); },
        Mov => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        ConstU32, RefFunc => {
            x64_mov_ri32(c, RAX, ins.imm);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        Const64 => {
            jit_load_const64(c, RAX, ins.imm);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        Select => {
            let rc = ins.imm as! u8;
            x64_load_disp(c, false, RCX, R12, jit_reg_off(rc));
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_test_rr(c, false, RCX, RCX);
            let keep1 = x64_jcc_rel32(c, CC_NE);
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r2));
            patch_rel32(c, keep1, c.len);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        GlobalGet => {
            x64_mov_ri32(c, RAX, ins.imm);
            x64_cmp_rm_disp(c, true, RAX, RBX, CTX_GLOBALS_LEN);
            let bad = x64_jcc_rel32(c, CC_AE);
            jit_add_bail(b, bad, cur_pc + 1, JIT_TRAP_GLOB, RUN_TRAP);
            x64_load_disp(c, true, RDX, RBX, CTX_GLOBALS);
            x64_load_sib(c, true, RAX, RDX, RAX, 3);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        GlobalSet => {
            x64_mov_ri32(c, RAX, ins.imm);
            x64_cmp_rm_disp(c, true, RAX, RBX, CTX_GLOBALS_LEN);
            let bad = x64_jcc_rel32(c, CC_AE);
            jit_add_bail(b, bad, cur_pc + 1, JIT_TRAP_GLOB, RUN_TRAP);
            x64_load_disp(c, true, RCX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, true, RDX, RBX, CTX_GLOBALS);
            x64_store_sib(c, true, RDX, RAX, 3, RCX);
        },
        RefNull => {
            x64_mov_ri32(c, RAX, 0xFFFFFFFF);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        RefIsNull => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, -1); // cmp eax, 0xFFFFFFFF
            x64_setcc(c, CC_E, RAX);
            x64_movzx_r_r8(c, RAX, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        _ => { return false; },
    }
    return true;
}
