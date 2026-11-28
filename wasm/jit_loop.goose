// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Strictly O(N) single-entry inner-loop detector and GPR/XMM register promoter for gosling JIT.
// Promotes loop-resident variables into pinned physical registers across back-edges, eliminating
// per-iteration `[r12]` loads/stores and STLF stalls while preserving exact OutOfFuel & exit state.
namespace gosling;

import std;
import .ir;
import .module;
import .state;
import .jit_x64;
import .jit_regcache;
import .jit_emit;

const LOOP_KIND_NONE:  u8 = 0;
const LOOP_KIND_GPR:   u8 = 1;
const LOOP_KIND_F64:   u8 = 2;
const LOOP_KIND_F32:   u8 = 3;
const LOOP_KIND_MIXED: u8 = 4;

const MAX_PROMOTE_LOOP_LEN: i64 = 64;

struct JitLoopPlan {
    active:   bool    = false,
    head_pc:  i64     = 0,
    tail_pc:  i64     = 0,
    hot_off:  i64     = 0,
    g_cnt:    i64     = 0,
    x_cnt:    i64     = 0,
    g_vreg:   u8[6]   = [0, 0, 0, 0, 0, 0],
    g_dirty:  bool[6] = [false, false, false, false, false, false],
    x_vreg:   u8[6]   = [0, 0, 0, 0, 0, 0],
    x_dirty:  bool[6] = [false, false, false, false, false, false],
    x_is_f64: bool[6] = [false, false, false, false, false, false],
}

inline fn jit_is_cond_branch_op(op: IrOp) -> bool {
    return match op {
        BrIf, BrIfZero,
        BrIfI32Eq, BrIfI32Ne, BrIfI32LtS, BrIfI32LtU, BrIfI32GtS, BrIfI32GtU,
        BrIfI32LeS, BrIfI32LeU, BrIfI32GeS, BrIfI32GeU,
        BrIfI32EqImm, BrIfI32NeImm, BrIfI32LtSImm, BrIfI32LtUImm, BrIfI32GtSImm,
        BrIfI32GtUImm, BrIfI32LeSImm, BrIfI32LeUImm, BrIfI32GeSImm, BrIfI32GeUImm,
        BrIfF64Lt, BrIfF64Gt, BrIfF64Le, BrIfF64Ge,
        BrIfNotF64Lt, BrIfNotF64Gt, BrIfNotF64Le, BrIfNotF64Ge,
        BrIfF64LtConst, BrIfF64GtConst, BrIfF64LeConst, BrIfF64GeConst,
        BrIfNotF64LtConst, BrIfNotF64GtConst, BrIfNotF64LeConst, BrIfNotF64GeConst,
        I32AddBrIfLeS, I32AddBrIfLtS, I32AddBrIfLeU, I32AddBrIfLtU, I32AddBrIfNe,
        I32IncBrIfLtS, I32IncBrIfLeS, I32IncBrIfLtU, I32IncBrIfLeU, I32IncBrIfNe,
        I32AddImmBrIfNe, I32DecBrIf, F64AddBrIfGtConst => true,
        _ => false,
    };
}

inline fn loop_mark_use(
    kind:    u8[:],
    freq:    u8[:],
    written: bool[:],
    used:    u8[..128]&,
    v:       u8,
    k:       u8,
    is_wr:   bool,
) {
    let idx: i64 = v;
    guard idx < kind.len && idx < freq.len && idx < written.len else { return; }
    if kind[idx] == LOOP_KIND_NONE {
        kind[idx] = k;
        if used.len < 128 { used.push(v); }
    } else if kind[idx] != k {
        kind[idx] = LOOP_KIND_MIXED;
    }
    if freq[idx] < 250 { freq[idx] += 1; }
    if is_wr { written[idx] = true; }
}

// Classifies operands of `ins` into GPR / F64 / F32 / MIXED. Returns false if op disallows promotion.
fn loop_classify_instr(
    ins:     IrInstr,
    kind:    u8[:],
    freq:    u8[:],
    written: bool[:],
    used:    u8[..128]&,
) -> bool {
    match ins.op {
        Nop => {},
        BrIf, BrIfZero, BrIfI32EqImm, BrIfI32NeImm, BrIfI32LtSImm, BrIfI32LtUImm,
        BrIfI32GtSImm, BrIfI32GtUImm, BrIfI32LeSImm, BrIfI32LeUImm, BrIfI32GeSImm, BrIfI32GeUImm => {
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
        },
        BrIfI32Eq, BrIfI32Ne, BrIfI32LtS, BrIfI32LtU, BrIfI32GtS, BrIfI32GtU,
        BrIfI32LeS, BrIfI32LeU, BrIfI32GeS, BrIfI32GeU => {
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_GPR, false);
        },
        BrIfF64Lt, BrIfF64Gt, BrIfF64Le, BrIfF64Ge,
        BrIfNotF64Lt, BrIfNotF64Gt, BrIfNotF64Le, BrIfNotF64Ge => {
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_F64, false);
        },
        BrIfF64LtConst, BrIfF64GtConst, BrIfF64LeConst, BrIfF64GeConst,
        BrIfNotF64LtConst, BrIfNotF64GtConst, BrIfNotF64LeConst, BrIfNotF64GeConst => {
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
        },
        F64AddBrIfGtConst => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F64, false);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
        },
        I32AddBrIfLeS, I32AddBrIfLtS, I32AddBrIfLeU, I32AddBrIfLtU, I32AddBrIfNe => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_GPR, false);
        },
        I32IncBrIfLtS, I32IncBrIfLeS, I32IncBrIfLtU, I32IncBrIfLeU, I32IncBrIfNe, I32AddImmBrIfNe => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
        },
        I32DecBrIf => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
        },
        ConstU32, Const64, RefFunc, RefNull, GlobalGet, MemorySize => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
        },
        GlobalSet => {
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
        },
        Mov => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_MIXED, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_MIXED, false);
        },
        Select => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_GPR, false);
            loop_mark_use(kind, freq, written, used, ins.imm as! u8, LOOP_KIND_GPR, false);
        },
        I32Load, I32LoadAdd, I64Load, F32Load, F64Load, I32Load8S, I32Load8U, I32Load8UAdd,
        I32Load16S, I32Load16U, I64Load8S, I64Load8U, I64Load16S, I64Load16U, I64Load32S, I64Load32U,
        I32AddImm, I32SubImm, I32MulImm, I32AndImm, I32OrImm, I32XorImm,
        I32ShlImm, I32ShrSImm, I32ShrUImm, I32RotlImm, I32RotrImm,
        I32Eqz, I32Clz, I32Ctz, I32EqImm, I32NeImm, I32LtSImm, I32LtUImm, I32GtSImm, I32GtUImm,
        I32LeSImm, I32LeUImm, I32GeSImm, I32GeUImm,
        I64MulConst, I64ShrUImm, I64Eqz, I64Clz, I64Ctz, RefIsNull,
        I32WrapI64, I64ExtendI32S, I64ExtendI32U, I32Extend8S, I32Extend16S, I64Extend8S, I64Extend16S, I64Extend32S => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
        },
        I32Store, I32StoreAdd, I64Store, I32Store8, I64Store8, I32Store16, I64Store16, I64Store32 => {
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_GPR, false);
        },
        I32Store8Imm, I32Store8ImmAdd => {
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
        },
        I32Add, I32Sub, I32Mul, I32DivS, I32DivU, I32RemS, I32RemU, I32And, I32Or, I32Xor,
        I32Shl, I32ShrS, I32ShrU, I32Rotl, I32Rotr, I32XorRotlImm, I32AddRotlImm, I32XorShrUImm,
        I32Eq, I32Ne, I32LtS, I32LtU, I32GtS, I32GtU, I32LeS, I32LeU, I32GeS, I32GeU,
        I64Add, I64Sub, I64Mul, I64XorMulConst, I64DivS, I64DivU, I64RemS, I64RemU,
        I64And, I64Or, I64Xor, I64Shl, I64ShrS, I64ShrU, I64Rotl, I64Rotr,
        I64Eq, I64Ne, I64LtS, I64LtU, I64GtS, I64GtU, I64LeS, I64LeU, I64GeS, I64GeU => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_GPR, false);
        },
        F64Add, F64Sub, F64Mul, F64Div => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F64, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_F64, false);
        },
        F64AddConst, F64SubConst, F64MulConst => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F64, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
        },
        F64MulAdd, F64SubAdd => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F64, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_F64, false);
            loop_mark_use(kind, freq, written, used, ins.imm as! u8, LOOP_KIND_F64, false);
        },
        F32Add, F32Sub, F32Mul, F32Div => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F32, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F32, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_F32, false);
        },
        F64Cmp => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_F64, false);
        },
        F64CmpConst => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
        },
        F32Cmp => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F32, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_F32, false);
        },
        F64ConvertI32S, F64ConvertI32U => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F64, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
        },
        F32ConvertI32S, F32ConvertI32U => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F32, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
        },
        F64PromoteF32 => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F64, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F32, false);
        },
        F32DemoteF64 => {
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F32, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
        },
        _ => { return false; },
    }
    return true;
}

// O(B - L) analyzer for a single-entry inner loop starting at `head_pc` (with no internal leaders).
// Scans forward up to `MAX_PROMOTE_LOOP_LEN` ops to find a single back-edge to `head_pc`.
fn jit_try_plan_inner_loop(mod: const Module&, lbits: const u64[:], head_pc: i64) -> JitLoopPlan {
    var plan = JitLoopPlan { .. };
    let n = mod.ir.len;
    let max_pc = min(n - 1, head_pc + MAX_PROMOTE_LOOP_LEN);
    var tail_pc: i64 = -1;
    var pc = head_pc;
    while pc <= max_pc {
        if pc > head_pc {
            let w = pc >> 6;
            if w < lbits.len && (lbits[w] & ((1 as u64) << ((pc & 63) as! u64))) != 0 {
                break;
            }
        }
        let ins = mod.ir[pc];
        if jit_is_cond_branch_op(ins.op) && ins.imm == head_pc {
            tail_pc = pc;
            break;
        }
        if ins.op == IrOp.Br || ins.op == IrOp.BrTable || ins.op == IrOp.CallInternal
            || ins.op == IrOp.Ret0 || ins.op == IrOp.Ret1 || ins.op == IrOp.RetI32Add
            || ins.op == IrOp.RetN || ins.op == IrOp.TrapUnreach
        {
            break;
        }
        pc += 1;
    }
    guard tail_pc >= head_pc else { return plan; }

    var kind = default<u8[256]>();
    var freq = default<u8[256]>();
    var written = default<bool[256]>();
    var used: u8[..128] = [];

    var has_3gpr = false;
    var i = head_pc;
    while i <= tail_pc {
        let ins = mod.ir[i];
        if ins.op == IrOp.Select || ins.op == IrOp.I32AddBrIfLeS || ins.op == IrOp.I32AddBrIfLtS
            || ins.op == IrOp.I32AddBrIfLeU || ins.op == IrOp.I32AddBrIfLtU || ins.op == IrOp.I32AddBrIfNe
        {
            has_3gpr = true;
        }
        if !loop_classify_instr(ins, kind[..], freq[..], written[..], used) {
            return plan;
        }
        i += 1;
    }

    var total_g: i64 = 0;
    var total_x: i64 = 0;
    var has_mix = false;
    for v in used {
        let k = kind[v];
        if k == LOOP_KIND_GPR { total_g += 1; }
        else if k == LOOP_KIND_F64 || k == LOOP_KIND_F32 { total_x += 1; }
        else if k == LOOP_KIND_MIXED { has_mix = true; }
    }

    // Pin all <= 6 regs if the working set fits; otherwise leave 2-3 temp slots for unpinned ops.
    let g_fallback: i64 = if has_3gpr { 3 } else { 4 };
    let g_cap:      i64 = if !has_mix && total_g <= RC_GPR_COUNT { total_g } else { g_fallback };
    let x_cap:      i64 = if !has_mix && total_x <= RC_XMM_COUNT { total_x } else { 4 };

    var picked = default<bool[256]>();
    while plan.g_cnt < g_cap {
        var best_v: u8  = 0;
        var best_s: i64 = -1;
        for v in used {
            if picked[v] || kind[v] != LOOP_KIND_GPR { continue; }
            let sc: i64 = (freq[v] as i64) + (if written[v] { 8 } else { 0 });
            if sc > best_s { best_s = sc; best_v = v; }
        }
        if best_s < 0 { break; }
        picked[best_v] = true;
        let idx = plan.g_cnt;
        plan.g_vreg[idx] = best_v;
        plan.g_dirty[idx] = written[best_v];
        plan.g_cnt += 1;
    }
    while plan.x_cnt < x_cap {
        var best_v: u8  = 0;
        var best_s: i64 = -1;
        for v in used {
            if picked[v] || (kind[v] != LOOP_KIND_F64 && kind[v] != LOOP_KIND_F32) { continue; }
            let sc: i64 = (freq[v] as i64) + (if written[v] { 8 } else { 0 });
            if sc > best_s { best_s = sc; best_v = v; }
        }
        if best_s < 0 { break; }
        picked[best_v] = true;
        let idx = plan.x_cnt;
        plan.x_vreg[idx] = best_v;
        plan.x_dirty[idx] = written[best_v];
        plan.x_is_f64[idx] = kind[best_v] == LOOP_KIND_F64;
        plan.x_cnt += 1;
    }

    guard plan.g_cnt > 0 || plan.x_cnt > 0 else { return plan; }
    plan.active = true;
    plan.head_pc = head_pc;
    plan.tail_pc = tail_pc;
    return plan;
}

// Emits cold entry pre-loads for pinned registers and records `plan.hot_off` for zero-reload back-edges.
fn jit_emit_loop_preheader(c: u8[>..]&, rc: RegCache&, plan: JitLoopPlan&) {
    for i in plan.g_cnt {
        let v = plan.g_vreg[i];
        let phys = rc_gpr_phys(i);
        x64_load_disp(c, true, phys, R12, rc_reg_off(v));
        rc.g_vreg[i] = v;
        rc.g_valid[i] = true;
        rc.g_dirty[i] = plan.g_dirty[i];
        rc.g_pinned[i] = true;
        rc.clock += 1;
        rc.g_age[i] = rc.clock;
    }
    for i in plan.x_cnt {
        let v = plan.x_vreg[i];
        let phys = rc_xmm_phys(i);
        x64_xmm_load_disp(c, plan.x_is_f64[i], phys, R12, rc_reg_off(v));
        rc.x_vreg[i] = v;
        rc.x_valid[i] = true;
        rc.x_dirty[i] = plan.x_dirty[i];
        rc.x_pinned[i] = true;
        rc.x_is_f64[i] = plan.x_is_f64[i];
        rc.clock += 1;
        rc.x_age[i] = rc.clock;
    }
    plan.hot_off = c.len;
}

// Records an out-of-line fuel bailout stub for a promoted loop back-edge.
fn jit_record_loop_bail(
    b:         JitBuilder&,
    rc:        const RegCache&,
    disp_off:  i64,
    resume_pc: u32,
    target_pc: u32,
    cost:      u8,
    need_res:  bool,
) {
    var lb = JitLoopBail {
        disp_off:  disp_off as! u32,
        resume_pc: resume_pc,
        target_pc: target_pc,
        cost:      cost,
        need_res:  need_res,
        ..
    };
    for i in RC_GPR_COUNT {
        if rc.g_valid[i] && rc.g_pinned[i] && rc.g_dirty[i] {
            let k: i64 = lb.g_cnt;
            lb.g_vreg[k] = rc.g_vreg[i];
            lb.g_slot[k] = i as! u8;
            lb.g_cnt += 1;
        }
    }
    for i in RC_XMM_COUNT {
        if rc.x_valid[i] && rc.x_pinned[i] && rc.x_dirty[i] {
            let k: i64 = lb.x_cnt;
            lb.x_vreg[k] = rc.x_vreg[i];
            lb.x_slot[k] = i as! u8;
            lb.x_is_f64[k] = rc.x_is_f64[i];
            lb.x_cnt += 1;
        }
    }
    b.loop_bails.push(lb);
}

// Emits out-of-line loop fuel bailout stubs (flushes dirty pinned regs before exiting to epilogue).
fn jit_emit_loop_bail_stubs(b: JitBuilder&, pc_offsets: u32[>..]&) {
    let c .= b.code;
    for &lb in b.loop_bails {
        patch_rel32(c, lb.disp_off, c.len);
        let gc: i64 = lb.g_cnt;
        for i in gc {
            x64_store_disp(c, true, R12, rc_reg_off(lb.g_vreg[i]), rc_gpr_phys(lb.g_slot[i]));
        }
        let xc: i64 = lb.x_cnt;
        for i in xc {
            rc_store_xmm(c, lb.x_vreg[i], rc_xmm_phys(lb.x_slot[i]), lb.x_is_f64[i]);
        }
        jit_emit_exit_now(b, lb.resume_pc, JIT_TRAP_FUEL, RUN_TRAP, true);

        // For `BrIf*` back-edges where `resume_pc == B` (and `B > L`), emit clean resume trampoline
        if lb.need_res && lb.resume_pc < pc_offsets.len {
            pc_offsets[lb.resume_pc] = c.len as! u32;
            jit_emit_fuel_jump(b, lb.cost, lb.resume_pc, lb.target_pc);
        }
    }
}
