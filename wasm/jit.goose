// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Baseline x86-64 JIT compiler and Sans-IO execution bridge for gosling.
// Lowers validated 8-byte register IR (`Module.ir`) into strict W^X RX native code
// while seamlessly falling back to `step_exec()` for cold/host/SIMD/bulk instructions.
namespace gosling;

import std;
import .types;
import .ir;
import .module;
import .state;
import .interp_cold;
import .interp;
import .instance;
import .jit_x64;
import .jit_emit;

extern fn native_jit_is_supported() -> i32 = "gosling_jit_is_supported";
extern fn native_jit_abi() -> i32 = "gosling_jit_abi";
extern fn native_jit_alloc_rx(code: const u8[:]) -> u64 = "gosling_jit_alloc_rx";
extern fn native_jit_free_rx(addr: u64, len: i64) = "gosling_jit_free_rx";

// Owns an immutable W^X RX native code buffer compiled from a validated `Module`.
// Safe to share across multiple `Instance` sandboxes; call `jit_free(jit)` when done.
root struct JitModule {
    code_base:  u64      = 0,
    code_len:   i64      = 0,
    ready:      bool     = false,
    pc_offsets: u32[>..] = [],
}

fn jit_free(jit: JitModule&) {
    if jit.code_base != 0 {
        native_jit_free_rx(jit.code_base, jit.code_len);
        jit.code_base = 0;
        jit.code_len = 0;
    }
    jit.ready = false;
    if jit.pc_offsets.len > 0 { jit.pc_offsets.clear(); }
}

fn jit_emit_branch_op(b: JitBuilder&, mod: const Module&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        Br => {
            jit_emit_fuel_jump(b, ins.r0, cur_pc, ins.imm);
        },
        BrIf => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_test_rr(c, false, RAX, RAX);
            jit_emit_cond_fuel_branch(b, CC_E, ins.r0, cur_pc, ins.imm);
        },
        BrIfZero => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_test_rr(c, false, RAX, RAX);
            jit_emit_cond_fuel_branch(b, CC_NE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32Eq => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_NE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32Ne => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_E, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32LtS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_GE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32LtU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_AE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32GtS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_LE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32GtU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_BE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32LeS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_G, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32LeU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_A, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32GeS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_L, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32GeU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_B, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32EqImm => {
            let imm_s: i32 = ins.r2 as! i8;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_s);
            jit_emit_cond_fuel_branch(b, CC_NE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32NeImm => {
            let imm_s: i32 = ins.r2 as! i8;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_s);
            jit_emit_cond_fuel_branch(b, CC_E, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32LtSImm => {
            let imm_s: i32 = ins.r2 as! i8;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_s);
            jit_emit_cond_fuel_branch(b, CC_GE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32LtUImm => {
            let imm_u: i32 = ins.r2;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_u);
            jit_emit_cond_fuel_branch(b, CC_AE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32GtSImm => {
            let imm_s: i32 = ins.r2 as! i8;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_s);
            jit_emit_cond_fuel_branch(b, CC_LE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32GtUImm => {
            let imm_u: i32 = ins.r2;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_u);
            jit_emit_cond_fuel_branch(b, CC_BE, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32LeSImm => {
            let imm_s: i32 = ins.r2 as! i8;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_s);
            jit_emit_cond_fuel_branch(b, CC_G, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32LeUImm => {
            let imm_u: i32 = ins.r2;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_u);
            jit_emit_cond_fuel_branch(b, CC_A, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32GeSImm => {
            let imm_s: i32 = ins.r2 as! i8;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_s);
            jit_emit_cond_fuel_branch(b, CC_L, ins.r0, cur_pc, ins.imm);
        },
        BrIfI32GeUImm => {
            let imm_u: i32 = ins.r2;
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, imm_u);
            jit_emit_cond_fuel_branch(b, CC_B, ins.r0, cur_pc, ins.imm);
        },
        BrIfF64Lt => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_ucomi(c, true, 1, 0);
            jit_emit_cond_fuel_branch(b, CC_BE, ins.r0, cur_pc, ins.imm);
        },
        BrIfF64Gt => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_ucomi(c, true, 0, 1);
            jit_emit_cond_fuel_branch(b, CC_BE, ins.r0, cur_pc, ins.imm);
        },
        BrIfF64Le => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_ucomi(c, true, 1, 0);
            jit_emit_cond_fuel_branch(b, CC_B, ins.r0, cur_pc, ins.imm);
        },
        BrIfF64Ge => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_ucomi(c, true, 0, 1);
            jit_emit_cond_fuel_branch(b, CC_B, ins.r0, cur_pc, ins.imm);
        },
        BrIfNotF64Lt => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_ucomi(c, true, 1, 0);
            jit_emit_cond_fuel_branch(b, CC_A, ins.r0, cur_pc, ins.imm);
        },
        BrIfNotF64Gt => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_ucomi(c, true, 0, 1);
            jit_emit_cond_fuel_branch(b, CC_A, ins.r0, cur_pc, ins.imm);
        },
        BrIfNotF64Le => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_ucomi(c, true, 1, 0);
            jit_emit_cond_fuel_branch(b, CC_AE, ins.r0, cur_pc, ins.imm);
        },
        BrIfNotF64Ge => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            x64_xmm_load_disp(c, true, 1, R12, jit_reg_off(ins.r2));
            x64_ucomi(c, true, 0, 1);
            jit_emit_cond_fuel_branch(b, CC_AE, ins.r0, cur_pc, ins.imm);
        },
        BrIfF64LtConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 1, 0);
            jit_emit_cond_fuel_branch(b, CC_BE, ins.r0, cur_pc, ins.imm);
        },
        BrIfF64GtConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 0, 1);
            jit_emit_cond_fuel_branch(b, CC_BE, ins.r0, cur_pc, ins.imm);
        },
        BrIfF64LeConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 1, 0);
            jit_emit_cond_fuel_branch(b, CC_B, ins.r0, cur_pc, ins.imm);
        },
        BrIfF64GeConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 0, 1);
            jit_emit_cond_fuel_branch(b, CC_B, ins.r0, cur_pc, ins.imm);
        },
        BrIfNotF64LtConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 1, 0);
            jit_emit_cond_fuel_branch(b, CC_A, ins.r0, cur_pc, ins.imm);
        },
        BrIfNotF64GtConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 0, 1);
            jit_emit_cond_fuel_branch(b, CC_A, ins.r0, cur_pc, ins.imm);
        },
        BrIfNotF64LeConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 1, 0);
            jit_emit_cond_fuel_branch(b, CC_AE, ins.r0, cur_pc, ins.imm);
        },
        BrIfNotF64GeConst => {
            x64_xmm_load_disp(c, true, 0, R12, jit_reg_off(ins.r1));
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 0, 1);
            jit_emit_cond_fuel_branch(b, CC_AE, ins.r0, cur_pc, ins.imm);
        },
        I32AddBrIfLeS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r1));
            x64_alu_rr(c, false, 0x01, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_G, 4, ins.imm, ins.imm);
        },
        I32AddBrIfLtS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r1));
            x64_alu_rr(c, false, 0x01, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_GE, 4, ins.imm, ins.imm);
        },
        I32AddBrIfLeU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r1));
            x64_alu_rr(c, false, 0x01, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_A, 4, ins.imm, ins.imm);
        },
        I32AddBrIfLtU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r1));
            x64_alu_rr(c, false, 0x01, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_AE, 4, ins.imm, ins.imm);
        },
        I32AddBrIfNe => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r1));
            x64_alu_rr(c, false, 0x01, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r2));
            jit_emit_cond_fuel_branch(b, CC_E, 4, ins.imm, ins.imm);
        },
        I32IncBrIfLtS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_alu_ri(c, false, 0, RAX, 1);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            jit_emit_cond_fuel_branch(b, CC_GE, ins.r2, ins.imm, ins.imm);
        },
        I32IncBrIfLeS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_alu_ri(c, false, 0, RAX, 1);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            jit_emit_cond_fuel_branch(b, CC_G, ins.r2, ins.imm, ins.imm);
        },
        I32IncBrIfLtU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_alu_ri(c, false, 0, RAX, 1);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            jit_emit_cond_fuel_branch(b, CC_AE, ins.r2, ins.imm, ins.imm);
        },
        I32IncBrIfLeU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_alu_ri(c, false, 0, RAX, 1);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            jit_emit_cond_fuel_branch(b, CC_A, ins.r2, ins.imm, ins.imm);
        },
        I32IncBrIfNe => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_alu_ri(c, false, 0, RAX, 1);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
            x64_cmp_rm_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            jit_emit_cond_fuel_branch(b, CC_E, ins.r2, ins.imm, ins.imm);
        },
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
            jit_emit_fuel_check(b, ins.r0, cur_pc);
            let desc = mod.br_tables[ins.imm];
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

fn jit_emit_i32_op(b: JitBuilder&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        I32Add => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, false, 0x01, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Sub => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, false, 0x29, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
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
        I32And => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, false, 0x21, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Or => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, false, 0x09, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Xor => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, false, 0x31, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Shl => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, false, 4, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32ShrS => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, false, 7, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32ShrU => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, false, 5, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Rotl => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, false, 0, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32Rotr => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, false, 1, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32AddImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 0, RAX, ins.imm as! i32);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32SubImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 5, RAX, ins.imm as! i32);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32MulImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_imul_ri(c, false, RAX, RAX, ins.imm as! i32);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32AndImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 4, RAX, ins.imm as! i32);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32OrImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 1, RAX, ins.imm as! i32);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32XorImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 6, RAX, ins.imm as! i32);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32ShlImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_shift_imm(c, false, 4, RAX, (ins.imm & 31) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32ShrSImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_shift_imm(c, false, 7, RAX, (ins.imm & 31) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32ShrUImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_shift_imm(c, false, 5, RAX, (ins.imm & 31) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32RotlImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_shift_imm(c, false, 0, RAX, (ins.imm & 31) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32RotrImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_shift_imm(c, false, 1, RAX, (ins.imm & 31) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32XorRotlImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, false, 0x31, RAX, RCX);
            x64_shift_imm(c, false, 0, RAX, (ins.imm & 31) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I32AddRotlImm => {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, false, 0x01, RAX, RCX);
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

fn jit_emit_i64_op(b: JitBuilder&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        I64Add => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, true, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, true, 0x01, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Sub => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, true, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, true, 0x29, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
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
        I64And => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, true, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, true, 0x21, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Or => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, true, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, true, 0x09, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Xor => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, true, RCX, R12, jit_reg_off(ins.r2));
            x64_alu_rr(c, true, 0x31, RAX, RCX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Shl => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, true, 4, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64ShrS => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, true, 7, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64ShrU => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, true, 5, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64ShrUImm => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_shift_imm(c, true, 5, RAX, (ins.imm & 63) as! u8);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Rotl => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, true, 0, RAX);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        I64Rotr => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r2));
            x64_shift_cl(c, true, 1, RAX);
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

fn jit_emit_misc_op(b: JitBuilder&, cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        Nop => {},
        TrapUnreach => {
            jit_emit_exit_now(b, cur_pc + 1, JIT_TRAP_UNREACH, RUN_TRAP);
        },
        Mov => {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        ConstU32 => {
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
        RefFunc => {
            x64_mov_ri32(c, RAX, ins.imm);
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
        },
        _ => { return false; },
    }
    return true;
}

// Compiles a validated `Module`'s register IR into a strict W^X RX x86-64 code buffer.
// Returns `false` if the host is not x86-64, `mod` is unvalidated, or allocation fails.
fn jit_compile_module(jit: JitModule&, mod: const Module&) -> bool {
    jit_free(jit);
    guard mod.validated && native_jit_is_supported() != 0 else { return false; }

    var b = JitBuilder { .. };
    jit_emit_prologue(b, native_jit_abi() != 0);

    let ir_len = mod.ir.len;
    for pc in ir_len {
        b.pc_offsets.push(b.code.len as! u32);
        let ins = mod.ir[pc];
        let cur_pc = pc as! u32;

        if ins.op == IrOp.CallInternal {
            jit_emit_call_internal(b, mod, cur_pc, ins);
        } else if ins.op == IrOp.Ret0 || ins.op == IrOp.Ret1 || ins.op == IrOp.RetI32Add || ins.op == IrOp.RetN {
            jit_emit_return(b, cur_pc, ins);
        } else if jit_emit_branch_op(b, mod, cur_pc, ins) {
        } else if jit_emit_misc_op(b, cur_pc, ins) {
        } else if jit_emit_mem_op(b, cur_pc, ins) {
        } else if jit_emit_i32_op(b, cur_pc, ins) {
        } else if jit_emit_i64_op(b, cur_pc, ins) {
        } else if jit_emit_float_and_conv(b, ins) {
        } else {
            // Cold/rare instruction (imports, indirect/ext calls, SIMD, bulk, popcnt, conv_cold)
            jit_emit_exit_now(b, cur_pc, JIT_TRAP_NONE, RUN_COLD);
        }
    }

    // End-of-IR sentinel offset
    b.pc_offsets.push(b.code.len as! u32);
    jit_emit_exit_now(b, ir_len as! u32, JIT_TRAP_NONE, RUN_DONE);

    // Emit out-of-line cold bailout stubs (keeps hot L1i code dense)
    for i in b.bail_fixups.len {
        let bf = b.bail_fixups[i];
        patch_rel32(b.code, bf.disp_off, b.code.len);
        jit_emit_exit_now(b, bf.resume_pc, bf.trap, bf.status, bf.zero_fuel);
    }

    // Emit shared exit epilogue and patch all exit & branch fixups
    let exit_off = jit_emit_epilogue(b);
    for i in b.exit_fixups.len {
        patch_rel32(b.code, b.exit_fixups[i], exit_off);
    }
    for i in b.pc_fixups.len {
        let pf = b.pc_fixups[i];
        guard pf.target_pc < b.pc_offsets.len else { return false; }
        patch_rel32(b.code, pf.disp_off, b.pc_offsets[pf.target_pc]);
    }

    let rx = native_jit_alloc_rx(b.code[..]);
    guard rx != 0 else { return false; }
    jit.code_base = rx;
    jit.code_len = b.code.len;
    jit.pc_offsets.append(b.pc_offsets[..]);
    jit.ready = true;
    return true;
}

// Advances a Sans-IO execution cursor using the compiled x86-64 JIT backend
// (falls back transparently to the interpreter if `!jit.ready`).
fn jit_step(inst: Instance&, mod: const Module&, jit: const JitModule&, exec: ExecState&) -> StepEvent {
    if !jit.ready || jit.code_base == 0 {
        return step(inst, mod, exec);
    }
    return step_exec(inst, mod, exec, jit.code_base, jit.pc_offsets[..]);
}

// Calls an exported function using the compiled x86-64 JIT backend and default WASI host loop.
fn jit_call(
    inst:        Instance&,
    mod:         const Module&,
    jit:         const JitModule&,
    export_name: const u8[:],
    args:        const Val[:],
) -> Val[..8], TrapCode {
    var results: Val[..8] = [];
    var exec = ExecState { .. };
    let ft, tr_b = begin_export_call(inst, mod, export_name, args, exec);
    guard tr_b == TrapCode.None else { return results, tr_b; }
    while true {
        let ev = jit_step(inst, mod, jit, exec);
        match ev.kind {
            Done => { break; },
            Trap => { return results, ev.trap; },
            OutOfFuel => { return results, TrapCode.OutOfFuel; },
            HostCall => {
                let tr_i = dispatch_import_regs(inst, mod, ev.import_idx, ev.args_base);
                guard tr_i == TrapCode.None else { return results, tr_i; }
            },
            MemoryGrow => {
                let prev = memory_grow(inst.mem, ev.grow_delta);
                if ev.grow_dst >= 0 && ev.grow_dst < inst.regs.len {
                    inst.regs[ev.grow_dst] = prev as! u32;
                }
            },
        }
    }
    return finish_export_call(inst, mod, ft, 0);
}
