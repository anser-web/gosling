// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Register-cached x86-64 code generation for branches, promoted inner-loop back-edges,
// `br_table`, globals, moves, branchless `select`, div/rem, bit-scan, and FP comparisons.
namespace gosling;

import std;
import .ir;
import .module;
import .state;
import .jit_x64;
import .jit_regcache;
import .jit_emit;
import .jit_loop;

// Emits an inline hardware `ret` directly from live GPR cache when jumping or falling into `Ret1` / `RetI32Add`,
// eliminating dirty register flushes, unconditional jumps, and Store-To-Load Forwarding stalls.
// Preserves 100% bit-exact `OutOfFuel` semantics by falling back to the flushed path on fuel underflow.
fn jit_try_emit_inline_ret(
    b:             JitBuilder&,
    rc:            const RegCache&,
    pc_offsets:    u32[>..]&,
    cur_pc:        u32,
    cost:          u8,
    target_pc:     u32,
    t_ins:         IrInstr,
    cur_is_leader: bool,
    is_taken:      bool,
) -> bool {
    guard t_ins.op == IrOp.Ret1 || t_ins.op == IrOp.RetI32Add else { return false; }
    let total_cost = (cost as i32) + t_ins.r2;
    guard total_cost <= 255 else { return false; }
    if t_ins.op == IrOp.Ret1 {
        guard rc_find_xmm(rc, t_ins.r1) < 0 else { return false; }
    } else {
        guard rc_find_xmm(rc, t_ins.r0) < 0 && rc_find_xmm(rc, t_ins.r1) < 0 else { return false; }
    }

    let c .= b.code;
    var slow_j: i64 = -1;
    if total_cost > 0 {
        x64_alu_ri(c, true, 5, R15, total_cost);
        slow_j = x64_jcc_rel32(c, CC_B);
    }

    if t_ins.op == IrOp.Ret1 {
        let s1 = rc_find_gpr(rc, t_ins.r1);
        if s1 >= 0 {
            let p1 = rc_gpr_phys(s1);
            if t_ins.r1 != 0 || (rc.g_dirty & rc_bit(s1)) != 0 {
                x64_store_disp(c, true, R12, 0, p1);
            }
        } else if t_ins.r1 != 0 {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(t_ins.r1));
            x64_store_disp(c, true, R12, 0, RAX);
        }
    } else {
        let s0 = rc_find_gpr(rc, t_ins.r0);
        let s1 = rc_find_gpr(rc, t_ins.r1);
        if s0 >= 0 && s1 >= 0 {
            x64_lea_sib32(c, RAX, rc_gpr_phys(s0), rc_gpr_phys(s1), 0);
        } else if s0 >= 0 {
            x64_mov_rr(c, false, RAX, rc_gpr_phys(s0));
            x64_alu_rm_disp(c, false, 0x03, RAX, R12, jit_reg_off(t_ins.r1));
        } else if s1 >= 0 {
            x64_mov_rr(c, false, RAX, rc_gpr_phys(s1));
            x64_alu_rm_disp(c, false, 0x03, RAX, R12, jit_reg_off(t_ins.r0));
        } else {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(t_ins.r0));
            x64_alu_rm_disp(c, false, 0x03, RAX, R12, jit_reg_off(t_ins.r1));
        }
        x64_store_disp(c, true, R12, 0, RAX);
    }
    x64_alu_ri(c, true, 5, RBP, 1);
    x64_ret(c);

    if slow_j >= 0 {
        patch_rel32(c, slow_j, c.len);
        x64_alu_ri(c, true, 0, R15, total_cost);
        rc_flush_dirty_keep(c, rc);
        if is_taken {
            if !cur_is_leader && cur_pc < pc_offsets.len {
                pc_offsets[cur_pc] = c.len as! u32;
            }
            jit_emit_fuel_jump(b, cost, cur_pc, target_pc);
        }
    }
    return true;
}

// Emits a conditional fuel-checked branch with live cache preservation across non-leader fallthrough,
// or a zero-reload back-edge jump when closing a promoted inner loop.
fn jit_emit_cond_branch_rc(
    b:              JitBuilder&,
    rc:             RegCache&,
    pc_offsets:     u32[>..]&,
    loop_plan:      const JitLoopPlan&,
    ir:             const IrInstr[:],
    cur_pc:         u32,
    inv_cc:         u8,
    cost:           u8,
    target_pc:      u32,
    cur_is_leader:  bool,
    next_is_leader: bool,
) {
    let c .= b.code;
    if loop_plan.active && cur_pc == loop_plan.tail_pc && target_pc == loop_plan.head_pc {
        let skip = x64_jcc_rel32(c, inv_cc);
        rc_flush_unpinned_dirty_keep(c, rc);
        if cost > 0 {
            x64_alu_ri(c, true, 5, R15, cost);
            let fb = x64_jcc_rel32(c, CC_B);
            let need_res = !cur_is_leader;
            jit_record_loop_bail(b, rc, fb, cur_pc, target_pc, cost, need_res);
        }
        x64_jmp_to(c, loop_plan.hot_off);
        patch_rel32(c, skip, c.len);
        rc_flush_all_and_clear(c, rc);
        return;
    }

    if loop_plan.active && cur_pc != loop_plan.tail_pc && !next_is_leader
        && b.loop_bails.len + 1 < b.loop_bails.cap
    {
        let exit_j = x64_jcc_rel32(c, inv_cc ^ 1);
        jit_record_loop_bail(b, rc, exit_j, cur_pc, target_pc, cost, !cur_is_leader, true);
        return;
    }

    let skip = x64_jcc_rel32(c, inv_cc);
    let t_i: i64 = target_pc;
    let inlined_taken = !loop_plan.active && t_i >= 0 && t_i < ir.len
        && jit_try_emit_inline_ret(b, rc, pc_offsets, cur_pc, cost, target_pc, ir[t_i], cur_is_leader, true);
    if !inlined_taken {
        rc_flush_dirty_keep(c, rc);
        if !cur_is_leader && cur_pc < pc_offsets.len {
            pc_offsets[cur_pc] = c.len as! u32;
        }
        jit_emit_fuel_jump(b, cost, cur_pc, target_pc);
    }
    patch_rel32(c, skip, c.len);
    if next_is_leader {
        let next_i: i64 = (cur_pc as i64) + 1;
        if !loop_plan.active && next_i >= 0 && next_i < ir.len
            && jit_try_emit_inline_ret(b, rc, pc_offsets, cur_pc, 0, (cur_pc + 1), ir[next_i], cur_is_leader, false)
        {
            rc_clear_no_flush(rc);
        } else {
            rc_flush_all_and_clear(c, rc);
        }
    }
}

// Emits a mutating loop branch (`I32AddBrIf*`/`I32IncBrIf*`/`I32DecBrIf`) whose `OutOfFuel` resumes at `ins.imm`.
fn jit_emit_loop_branch_rc(
    b:              JitBuilder&,
    rc:             RegCache&,
    loop_plan:      const JitLoopPlan&,
    cur_pc:         u32,
    inv_cc:         u8,
    cost:           u8,
    target_pc:      u32,
    next_is_leader: bool,
) {
    let c .= b.code;
    if loop_plan.active && cur_pc == loop_plan.tail_pc && target_pc == loop_plan.head_pc {
        let all_pinned = (rc.g_valid & rc.g_dirty & (~rc.g_pinned)) == 0
            && (rc.x_valid & rc.x_dirty & (~rc.x_pinned)) == 0;
        let skip = if all_pinned { x64_jcc_rel8(c, inv_cc) } else { x64_jcc_rel32(c, inv_cc) };
        if !all_pinned { rc_flush_unpinned_dirty_keep(c, rc); }
        if cost > 0 {
            x64_alu_ri(c, true, 5, R15, cost);
            let fb = x64_jcc_rel32(c, CC_B);
            jit_record_loop_bail(b, rc, fb, target_pc, target_pc, cost, false);
        }
        x64_jmp_to(c, loop_plan.hot_off);
        if all_pinned { patch_rel8(c, skip, c.len); } else { patch_rel32(c, skip, c.len); }
        rc_flush_all_and_clear(c, rc);
        return;
    }

    let skip = x64_jcc_rel32(c, inv_cc);
    rc_flush_dirty_keep(c, rc);
    jit_emit_fuel_jump(b, cost, target_pc, target_pc);
    patch_rel32(c, skip, c.len);
    if next_is_leader {
        rc_flush_all_and_clear(c, rc);
    }
}

inline fn jit_emit_i32_br(
    b:              JitBuilder&,
    rc:             RegCache&,
    pc_offsets:     u32[>..]&,
    lp:             const JitLoopPlan&,
    ir:             const IrInstr[:],
    cur_pc:         u32,
    ins:            IrInstr,
    inv_cc:         u8,
    cur_is_leader:  bool,
    next_is_leader: bool,
) {
    let c .= b.code;
    let p1 = rc_get_gpr(c, rc, ins.r1);
    let p2 = rc_get_gpr(c, rc, ins.r2, p1);
    x64_alu_rr(c, false, 0x39, p1, p2);
    jit_emit_cond_branch_rc(b, rc, pc_offsets, lp, ir, cur_pc, inv_cc, ins.r0, ins.imm, cur_is_leader, next_is_leader);
}

inline fn jit_emit_i32_br_imm(
    b:              JitBuilder&,
    rc:             RegCache&,
    pc_offsets:     u32[>..]&,
    lp:             const JitLoopPlan&,
    ir:             const IrInstr[:],
    cur_pc:         u32,
    ins:            IrInstr,
    inv_cc:         u8,
    signed_imm:     bool,
    cur_is_leader:  bool,
    next_is_leader: bool,
) {
    let c .= b.code;
    let imm_v: i32 = if signed_imm { ins.r2 as! i8 } else { ins.r2 };
    let p1 = rc_get_gpr(c, rc, ins.r1);
    x64_alu_ri(c, false, 7, p1, imm_v);
    jit_emit_cond_branch_rc(b, rc, pc_offsets, lp, ir, cur_pc, inv_cc, ins.r0, ins.imm, cur_is_leader, next_is_leader);
}

inline fn jit_emit_f64_br(
    b:              JitBuilder&,
    rc:             RegCache&,
    pc_offsets:     u32[>..]&,
    lp:             const JitLoopPlan&,
    ir:             const IrInstr[:],
    cur_pc:         u32,
    ins:            IrInstr,
    swap:           bool,
    inv_cc:         u8,
    is_const:       bool,
    cur_is_leader:  bool,
    next_is_leader: bool,
) {
    let c .= b.code;
    let x1 = rc_get_xmm(c, rc, ins.r1, true);
    if is_const {
        if !swap {
            x64_load_disp(c, true, RDX, RBX, CTX_CONSTS);
            x64_ucomi_mem(c, true, x1, RDX, (ins.r2 as i32) * 8);
        } else {
            jit_load_const_f64(c, 1, ins.r2);
            x64_ucomi(c, true, 1, x1);
        }
    } else {
        let x2 = rc_get_xmm(c, rc, ins.r2, true, x1);
        x64_ucomi(c, true, if swap { x2 } else { x1 }, if swap { x1 } else { x2 });
    }
    jit_emit_cond_branch_rc(b, rc, pc_offsets, lp, ir, cur_pc, inv_cc, ins.r0, ins.imm, cur_is_leader, next_is_leader);
}

inline fn jit_emit_add_br(
    b:              JitBuilder&,
    rc:             RegCache&,
    lp:             const JitLoopPlan&,
    cur_pc:         u32,
    ins:            IrInstr,
    inv_cc:         u8,
    next_is_leader: bool,
) {
    let c .= b.code;
    let p0 = rc_get_gpr(c, rc, ins.r0);
    let p1 = rc_get_gpr(c, rc, ins.r1, p0);
    let p2 = rc_get_gpr(c, rc, ins.r2, p0, p1);
    x64_alu_rr(c, false, 0x01, p0, p1);
    rc_mark_gpr_dirty(rc, ins.r0);
    x64_alu_rr(c, false, 0x39, p0, p2);
    jit_emit_loop_branch_rc(b, rc, lp, cur_pc, inv_cc, 4, ins.imm, next_is_leader);
}

inline fn jit_emit_inc_br(
    b:              JitBuilder&,
    rc:             RegCache&,
    lp:             const JitLoopPlan&,
    cur_pc:         u32,
    ins:            IrInstr,
    inv_cc:         u8,
    next_is_leader: bool,
) {
    let c .= b.code;
    let p0 = rc_get_gpr(c, rc, ins.r0);
    let p1 = rc_get_gpr(c, rc, ins.r1, p0);
    x64_alu_ri(c, false, 0, p0, 1);
    rc_mark_gpr_dirty(rc, ins.r0);
    x64_alu_rr(c, false, 0x39, p0, p1);
    jit_emit_loop_branch_rc(b, rc, lp, cur_pc, inv_cc, ins.r2, ins.imm, next_is_leader);
}

fn jit_emit_branch_op(
    b:              JitBuilder&,
    rc:             RegCache&,
    pc_offsets:     u32[>..]&,
    lp:             const JitLoopPlan&,
    ir:             const IrInstr[:],
    br_tables:      const BrTableDesc[:],
    cur_pc:         u32,
    ins:            IrInstr,
    cur_is_leader:  bool,
    next_is_leader: bool,
) -> bool {
    let c .= b.code;
    match ins.op {
        Br => {
            rc_flush_all_and_clear(c, rc);
            if cur_pc < pc_offsets.len { pc_offsets[cur_pc] = c.len as! u32; }
            jit_emit_fuel_jump(b, ins.r0, cur_pc, ins.imm);
        },
        BrIf, BrIfZero => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            x64_test_rr(c, false, p1, p1);
            let inv = if ins.op == IrOp.BrIf { CC_E } else { CC_NE };
            jit_emit_cond_branch_rc(b, rc, pc_offsets, lp, ir, cur_pc, inv, ins.r0, ins.imm, cur_is_leader, next_is_leader);
        },
        BrIfI32Eq => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_NE, cur_is_leader, next_is_leader); },
        BrIfI32Ne => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_E, cur_is_leader, next_is_leader); },
        BrIfI32LtS => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_GE, cur_is_leader, next_is_leader); },
        BrIfI32LtU => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_AE, cur_is_leader, next_is_leader); },
        BrIfI32GtS => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_LE, cur_is_leader, next_is_leader); },
        BrIfI32GtU => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_BE, cur_is_leader, next_is_leader); },
        BrIfI32LeS => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_G, cur_is_leader, next_is_leader); },
        BrIfI32LeU => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_A, cur_is_leader, next_is_leader); },
        BrIfI32GeS => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_L, cur_is_leader, next_is_leader); },
        BrIfI32GeU => { jit_emit_i32_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_B, cur_is_leader, next_is_leader); },
        BrIfI32EqImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_NE, true, cur_is_leader, next_is_leader); },
        BrIfI32NeImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_E, true, cur_is_leader, next_is_leader); },
        BrIfI32LtSImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_GE, true, cur_is_leader, next_is_leader); },
        BrIfI32LtUImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_AE, false, cur_is_leader, next_is_leader); },
        BrIfI32GtSImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_LE, true, cur_is_leader, next_is_leader); },
        BrIfI32GtUImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_BE, false, cur_is_leader, next_is_leader); },
        BrIfI32LeSImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_G, true, cur_is_leader, next_is_leader); },
        BrIfI32LeUImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_A, false, cur_is_leader, next_is_leader); },
        BrIfI32GeSImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_L, true, cur_is_leader, next_is_leader); },
        BrIfI32GeUImm => { jit_emit_i32_br_imm(b, rc, pc_offsets, lp, ir, cur_pc, ins, CC_B, false, cur_is_leader, next_is_leader); },
        BrIfF64Lt => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, true, CC_BE, false, cur_is_leader, next_is_leader); },
        BrIfF64Gt => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, false, CC_BE, false, cur_is_leader, next_is_leader); },
        BrIfF64Le => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, true, CC_B, false, cur_is_leader, next_is_leader); },
        BrIfF64Ge => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, false, CC_B, false, cur_is_leader, next_is_leader); },
        BrIfNotF64Lt => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, true, CC_A, false, cur_is_leader, next_is_leader); },
        BrIfNotF64Gt => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, false, CC_A, false, cur_is_leader, next_is_leader); },
        BrIfNotF64Le => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, true, CC_AE, false, cur_is_leader, next_is_leader); },
        BrIfNotF64Ge => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, false, CC_AE, false, cur_is_leader, next_is_leader); },
        BrIfF64LtConst => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, true, CC_BE, true, cur_is_leader, next_is_leader); },
        BrIfF64GtConst => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, false, CC_BE, true, cur_is_leader, next_is_leader); },
        BrIfF64LeConst => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, true, CC_B, true, cur_is_leader, next_is_leader); },
        BrIfF64GeConst => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, false, CC_B, true, cur_is_leader, next_is_leader); },
        BrIfNotF64LtConst => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, true, CC_A, true, cur_is_leader, next_is_leader); },
        BrIfNotF64GtConst => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, false, CC_A, true, cur_is_leader, next_is_leader); },
        BrIfNotF64LeConst => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, true, CC_AE, true, cur_is_leader, next_is_leader); },
        BrIfNotF64GeConst => { jit_emit_f64_br(b, rc, pc_offsets, lp, ir, cur_pc, ins, false, CC_AE, true, cur_is_leader, next_is_leader); },
        I32AddBrIfLeS => { jit_emit_add_br(b, rc, lp, cur_pc, ins, CC_G, next_is_leader); },
        I32AddBrIfLtS => { jit_emit_add_br(b, rc, lp, cur_pc, ins, CC_GE, next_is_leader); },
        I32AddBrIfLeU => { jit_emit_add_br(b, rc, lp, cur_pc, ins, CC_A, next_is_leader); },
        I32AddBrIfLtU => { jit_emit_add_br(b, rc, lp, cur_pc, ins, CC_AE, next_is_leader); },
        I32AddBrIfNe => { jit_emit_add_br(b, rc, lp, cur_pc, ins, CC_E, next_is_leader); },
        I32IncBrIfLtS => { jit_emit_inc_br(b, rc, lp, cur_pc, ins, CC_GE, next_is_leader); },
        I32IncBrIfLeS => { jit_emit_inc_br(b, rc, lp, cur_pc, ins, CC_G, next_is_leader); },
        I32IncBrIfLtU => { jit_emit_inc_br(b, rc, lp, cur_pc, ins, CC_AE, next_is_leader); },
        I32IncBrIfLeU => { jit_emit_inc_br(b, rc, lp, cur_pc, ins, CC_A, next_is_leader); },
        I32IncBrIfNe => { jit_emit_inc_br(b, rc, lp, cur_pc, ins, CC_E, next_is_leader); },
        I32AddImmBrIfNe => {
            let p0 = rc_get_gpr(c, rc, ins.r0);
            let p1 = rc_get_gpr(c, rc, ins.r1, p0);
            x64_alu_ri(c, false, 0, p0, ins.r2);
            rc_mark_gpr_dirty(rc, ins.r0);
            x64_alu_rr(c, false, 0x39, p0, p1);
            jit_emit_loop_branch_rc(b, rc, lp, cur_pc, CC_E, 4, ins.imm, next_is_leader);
        },
        I32DecBrIf => {
            let p0 = rc_get_gpr(c, rc, ins.r0);
            x64_alu_ri(c, false, 5, p0, 1);
            rc_mark_gpr_dirty(rc, ins.r0);
            x64_test_rr(c, false, p0, p0);
            jit_emit_loop_branch_rc(b, rc, lp, cur_pc, CC_E, ins.r1, ins.imm, next_is_leader);
        },
        F64AddBrIfGtConst => {
            let x0 = rc_get_xmm(c, rc, ins.r0, true);
            let x1 = rc_get_xmm(c, rc, ins.r1, true, x0);
            let base = if rc.consts_gpr != RC_NO_PROTECT {
                rc.consts_gpr
            } else {
                x64_load_disp(c, true, RDX, RBX, CTX_CONSTS);
                RDX
            };
            if (b.cpu_feats & CPU_FEAT_AVX) != 0 {
                x64_vex_xmm_rr(c, true, 0x58, 0, x0, x1);
                x64_vex_ucomi_mem(c, true, 0, base, (ins.r2 as i32) * 8);
            } else {
                x64_xmm_mov_rr(c, 0, x0);
                x64_xmm_alu(c, true, 0x58, 0, x1);
                x64_ucomi_mem(c, true, 0, base, (ins.r2 as i32) * 8);
            }
            jit_emit_cond_branch_rc(b, rc, pc_offsets, lp, ir, cur_pc, CC_BE, 2, ins.imm, cur_is_leader, next_is_leader);
        },
        BrTable => {
            let bi: i64 = ins.imm;
            guard bi >= 0 && bi < br_tables.len else { return false; }
            rc_flush_all_and_clear(c, rc);
            if cur_pc < pc_offsets.len { pc_offsets[cur_pc] = c.len as! u32; }
            jit_emit_fuel_check(b, ins.r0, cur_pc);
            let desc = br_tables[bi];
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r1));
            x64_alu_ri(c, false, 7, RAX, desc.count as! i32);
            let in_r = x64_jcc_rel32(c, CC_B);
            x64_mov_ri32(c, RAX, desc.default_pc);
            let go_t = x64_jmp_rel32(c);
            patch_rel32(c, in_r, c.len);
            if desc.start != 0 { x64_alu_ri(c, false, 0, RAX, desc.start as! i32); }
            patch_rel32(c, go_t, c.len);
            x64_load_disp(c, true, RDX, RBX, CTX_BR_TARGETS);
            x64_load_sib(c, false, RAX, RDX, RAX, 2);
            jit_emit_jmp_pc_eax(c);
        },
        _ => { return false; },
    }
    return true;
}

fn jit_emit_misc_op(b: JitBuilder&, rc: RegCache&, const64: const u64[:], cur_pc: u32, ins: IrInstr) -> bool {
    let c .= b.code;
    match ins.op {
        Nop => {},
        TrapUnreach => {
            rc_flush_all_and_clear(c, rc);
            jit_emit_exit_now(b, cur_pc + 1, JIT_TRAP_UNREACH, RUN_TRAP);
        },
        Mov => {
            if ins.r0 == ins.r1 { return true; }
            let xhit = rc_find_xmm(rc, ins.r1);
            if xhit >= 0 && xhit < RC_XMM_COUNT {
                let x1 = rc_xmm_phys(xhit);
                let is_f64 = rc_xmm_is_f64(rc, xhit);
                rc.clock += 1;
                rc.x_age[xhit] = rc.clock;
                let xd = rc_alloc_xmm_dst(c, rc, ins.r0, is_f64, x1);
                x64_xmm_mov_rr(c, xd, x1);
            } else {
                let p1 = rc_get_gpr(c, rc, ins.r1);
                let rd = rc_alloc_gpr_dst(c, rc, ins.r0, p1);
                if rd != p1 { x64_mov_rr(c, true, rd, p1); }
            }
        },
        ConstU32, RefFunc => {
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_mov_ri32(c, rd, ins.imm);
        },
        Const64 => {
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            let ci: i64 = ins.imm;
            if ci >= 0 && ci < const64.len {
                x64_mov_ri64(c, rd, const64[ci]);
            } else {
                jit_load_const64(c, rd, ins.imm);
            }
        },
        Select => {
            let cond = rc_get_gpr(c, rc, ins.imm as! u8);
            let v1 = rc_get_gpr(c, rc, ins.r1, cond);
            let v2 = rc_get_gpr(c, rc, ins.r2, cond, v1);
            x64_mov_rr(c, true, RAX, v1);
            x64_test_rr(c, false, cond, cond);
            x64_cmovcc(c, true, CC_E, RAX, v2);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_mov_rr(c, true, rd, RAX);
        },
        GlobalGet => {
            x64_mov_ri32(c, RAX, ins.imm);
            x64_cmp_rm_disp(c, true, RAX, RBX, CTX_GLOBALS_LEN);
            let bad = x64_jcc_rel32(c, CC_AE);
            jit_add_bail(b, bad, cur_pc + 1, JIT_TRAP_GLOB, RUN_TRAP);
            x64_load_disp(c, true, RDX, RBX, CTX_GLOBALS);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_load_sib(c, true, rd, RDX, RAX, 3);
        },
        GlobalSet => {
            x64_mov_ri32(c, RAX, ins.imm);
            x64_cmp_rm_disp(c, true, RAX, RBX, CTX_GLOBALS_LEN);
            let bad = x64_jcc_rel32(c, CC_AE);
            jit_add_bail(b, bad, cur_pc + 1, JIT_TRAP_GLOB, RUN_TRAP);
            let pv = rc_get_gpr(c, rc, ins.r1);
            x64_load_disp(c, true, RDX, RBX, CTX_GLOBALS);
            x64_store_sib(c, true, RDX, RAX, 3, pv);
        },
        RefNull => {
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_mov_ri32(c, rd, 0xFFFFFFFF);
        },
        RefIsNull => {
            let p1 = rc_get_gpr(c, rc, ins.r1);
            x64_alu_ri(c, false, 7, p1, -1);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_setcc(c, CC_E, rd);
            x64_movzx_r_r8(c, rd, rd);
        },
        _ => { return false; },
    }
    return true;
}

// Emits signed/unsigned division or remainder for 32-bit (`w=false`) or 64-bit (`w=true`).
fn jit_emit_div_rem(b: JitBuilder&, rc: RegCache&, cur_pc: u32, ins: IrInstr, w: bool, signed_op: bool, is_rem: bool) {
    let c .= b.code;
    let p1 = rc_get_gpr(c, rc, ins.r1);
    let p2 = rc_get_gpr(c, rc, ins.r2, p1);
    x64_mov_rr(c, w, RAX, p1);
    x64_mov_rr(c, w, RCX, p2);
    x64_test_rr(c, w, RCX, RCX);
    let div0 = x64_jcc_rel32(c, CC_E);
    jit_add_bail(b, div0, cur_pc + 1, JIT_TRAP_DIV0, RUN_TRAP);

    if signed_op {
        x64_alu_ri(c, w, 7, RCX, -1);
        let not_m1 = x64_jcc_rel32(c, CC_NE);
        if w {
            x64_mov_ri64(c, RDX, 0x8000000000000000);
            x64_alu_rr(c, true, 0x39, RAX, RDX);
        } else {
            x64_alu_ri(c, false, 7, RAX, -2147483647 - 1);
        }
        if is_rem {
            let not_min = x64_jcc_rel32(c, CC_NE);
            x64_mov_ri32(c, RDX, 0);
            let done_j = x64_jmp_rel32(c);
            patch_rel32(c, not_m1, c.len);
            patch_rel32(c, not_min, c.len);
            x64_cdq(c, w);
            x64_div_r(c, w, true, RCX);
            if !w { x64_mov_rr(c, false, RDX, RDX); }
            patch_rel32(c, done_j, c.len);
            let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
            x64_mov_rr(c, true, rd, RDX);
            return;
        }
        let ovf = x64_jcc_rel32(c, CC_E);
        jit_add_bail(b, ovf, cur_pc + 1, JIT_TRAP_OVF, RUN_TRAP);
        patch_rel32(c, not_m1, c.len);
        x64_cdq(c, w);
        x64_div_r(c, w, true, RCX);
    } else {
        x64_mov_ri32(c, RDX, 0);
        x64_div_r(c, w, false, RCX);
    }
    let res_r = if is_rem { RDX } else { RAX };
    if !w { x64_mov_rr(c, false, res_r, res_r); }
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
    x64_mov_rr(c, true, rd, res_r);
}

// Emits baseline x86-64 `clz` / `ctz` using `bsr`/`bsf` (no BMI/LZCNT dependency).
fn jit_emit_bit_scan(c: u8[>..]&, rc: RegCache&, ins: IrInstr, w: bool, is_clz: bool) {
    let bits: u32 = if w { 64 } else { 32 };
    let p1 = rc_get_gpr(c, rc, ins.r1);
    x64_mov_rr(c, w, RAX, p1);
    x64_test_rr(c, w, RAX, RAX);
    let nz = x64_jcc_rel32(c, CC_NE);
    x64_mov_ri32(c, RAX, bits);
    let done = x64_jmp_rel32(c);
    patch_rel32(c, nz, c.len);
    if is_clz {
        x64_bsr(c, w, RAX, RAX);
        x64_alu_ri(c, false, 6, RAX, (bits - 1) as! i32);
    } else {
        x64_bsf(c, w, RAX, RAX);
    }
    patch_rel32(c, done, c.len);
    let rd = rc_alloc_gpr_dst(c, rc, ins.r0);
    x64_mov_rr(c, true, rd, RAX);
}

// Emits IEEE-754 `f32`/`f64` comparison (`FCMP_*`) with exact NaN handling into cached GPR `dst`.
fn jit_emit_fp_cmp(c: u8[>..]&, rc: RegCache&, is_f64: bool, fc: u32, dst: u8, xa: u8, xb: u8) {
    match fc {
        FCMP_EQ => {
            x64_ucomi(c, is_f64, xa, xb);
            x64_setcc(c, CC_NP, RAX);
            x64_setcc(c, CC_E, RCX);
            x64_alu_rr(c, false, 0x21, RAX, RCX);
        },
        FCMP_NE => {
            x64_ucomi(c, is_f64, xa, xb);
            x64_setcc(c, CC_P, RAX);
            x64_setcc(c, CC_NE, RCX);
            x64_alu_rr(c, false, 0x09, RAX, RCX);
        },
        FCMP_LT => { x64_ucomi(c, is_f64, xb, xa); x64_setcc(c, CC_A, RAX); },
        FCMP_GT => { x64_ucomi(c, is_f64, xa, xb); x64_setcc(c, CC_A, RAX); },
        FCMP_LE => { x64_ucomi(c, is_f64, xb, xa); x64_setcc(c, CC_AE, RAX); },
        _ => { x64_ucomi(c, is_f64, xa, xb); x64_setcc(c, CC_AE, RAX); },
    }
    let rd = rc_alloc_gpr_dst(c, rc, dst);
    x64_movzx_r_r8(c, rd, RAX);
}
