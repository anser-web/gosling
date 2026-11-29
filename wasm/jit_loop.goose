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
const MAX_HOIST_LOOP_LEN:   i64 = 24;

const HOIST_NONE:       u8 = 0;
const HOIST_INC_S:      u8 = 1; // I32IncBrIfLeS / I32IncBrIfLtS
const HOIST_ADD_S:      u8 = 2; // I32AddBrIfLeS / I32AddBrIfLtS
const HOIST_ADD_IMM_NE: u8 = 3; // I32AddImmBrIfNe (power-of-2 positive imm)
const HOIST_INC_U:      u8 = 4; // I32IncBrIfLeU / I32IncBrIfLtU
const HOIST_ADD_U:      u8 = 5; // I32AddBrIfLeU / I32AddBrIfLtU
const HOIST_DEC_PTR:    u8 = 6; // I32DecBrIf(cnt) + I32AddImm(ptr, ptr, step)

struct JitLoopPlan {
    active:     bool    = false,
    pin_consts: bool    = false,
    hoist_mem:  bool    = false,
    hoist_le:   bool    = false,
    hoist_kind: u8      = HOIST_NONE,
    hoist_idx:  u8      = 0,
    hoist_lim:  u8      = 0,
    hoist_step: u8      = 0,
    hoist_end:  u64     = 0,
    head_pc:    i64     = 0,
    tail_pc:    i64     = 0,
    hot_off:    i64     = 0,
    g_cnt:      i64     = 0,
    x_cnt:      i64     = 0,
    g_vreg:     u8[6]   = [0, 0, 0, 0, 0, 0],
    g_dirty:    bool[6] = [false, false, false, false, false, false],
    x_vreg:     u8[8]   = [0, 0, 0, 0, 0, 0, 0, 0],
    x_dirty:    bool[8] = [false, false, false, false, false, false, false, false],
    x_is_f64:   bool[8] = [false, false, false, false, false, false, false, false],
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
    ins:       IrInstr,
    kind:      u8[:],
    freq:      u8[:],
    written:   bool[:],
    used:      u8[..128]&,
    cpu_feats: i32 = 0,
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
        I32Popcnt, I64Popcnt => {
            if (cpu_feats & CPU_FEAT_POPCNT) == 0 { return false; }
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_GPR, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_GPR, false);
        },
        F64Unary => {
            let ok_u = ins.imm <= FOP_NEG || ins.imm == FOP_SQRT
                || ((cpu_feats & CPU_FEAT_SSE41) != 0 && ins.imm <= FOP_SQRT);
            if !ok_u { return false; }
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F64, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
        },
        F32Unary => {
            let ok_u = ins.imm <= FOP_NEG || ins.imm == FOP_SQRT
                || ((cpu_feats & CPU_FEAT_SSE41) != 0 && ins.imm <= FOP_SQRT);
            if !ok_u { return false; }
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F32, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F32, false);
        },
        F64MinMax => {
            if ins.imm != FMM_COPYSIGN { return false; }
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F64, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F64, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_F64, false);
        },
        F32MinMax => {
            if ins.imm != FMM_COPYSIGN { return false; }
            loop_mark_use(kind, freq, written, used, ins.r0, LOOP_KIND_F32, true);
            loop_mark_use(kind, freq, written, used, ins.r1, LOOP_KIND_F32, false);
            loop_mark_use(kind, freq, written, used, ins.r2, LOOP_KIND_F32, false);
        },
        _ => { return false; },
    }
    return true;
}

// Counts distinct unpinned GPR/MIXED (or XMM/MIXED) virtual registers referenced by `ins`.
// Uses `-1` sentinels so `vreg 255` (`0xFF`) never collides with "absent".
checkfree fn jit_count_unpinned_in_op(
    ins:      IrInstr,
    kind:     const u8[:],
    picked:   const bool[:],
    want_xmm: bool,
) -> i64 {
    guard kind.len == 256 && picked.len == 256 else { return 4; }
    var slots: i64[4] = [-1, -1, -1, -1];
    var cand:  i64[4] = [ins.r0, ins.r1, ins.r2, -1];
    if ins.op == IrOp.Select || ins.op == IrOp.F64MulAdd || ins.op == IrOp.F64SubAdd {
        cand[3] = ins.imm & 0xFF;
    }
    var cnt: i64 = 0;
    for ci in 4 {
        let v = cand[ci];
        if v < 0 || v >= 256 || picked[v] { continue; }
        let k = kind[v];
        let matches = if want_xmm {
            k == LOOP_KIND_F64 || k == LOOP_KIND_F32 || k == LOOP_KIND_MIXED
        } else {
            k == LOOP_KIND_GPR || k == LOOP_KIND_MIXED
        };
        if !matches { continue; }
        var dup = false;
        for si in cnt {
            if si < 4 && slots[si] == v { dup = true; break; }
        }
        if !dup && cnt < 4 {
            slots[cnt] = v;
            cnt += 1;
        }
    }
    return cnt;
}

// O(B - L) analyzer for a single-entry inner loop starting at `head_pc` (with no internal leaders).
// Scans forward up to `MAX_PROMOTE_LOOP_LEN` ops to find a single back-edge to `head_pc`.
fn jit_try_plan_inner_loop(ir: const IrInstr[:], lbits: const u64[:], head_pc: i64, cpu_feats: i32 = 0) -> JitLoopPlan {
    var plan = JitLoopPlan { .. };
    let n = ir.len;
    guard head_pc >= 0 && head_pc < n else { return plan; }
    let max_pc = min(n - 1, head_pc + MAX_PROMOTE_LOOP_LEN);
    var tail_pc: i64 = -1;
    var pc = head_pc;
    while pc <= max_pc && pc < n {
        if pc > head_pc {
            let w = pc >> 6;
            if w >= 0 && w < lbits.len {
                if (lbits[w] & ((1 as u64) << ((pc & 63) as! u64))) != 0 {
                    break;
                }
            }
        }
        let ins = ir[pc];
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
    guard tail_pc >= head_pc && tail_pc < n else { return plan; }

    var kind = default<u8[256]>();
    var freq = default<u8[256]>();
    var written = default<bool[256]>();
    var used: u8[..128] = [];

    var uses_consts = false;
    var has_xmm_op = false;
    for &ins in ir[head_pc..tail_pc + 1] {
        if ins.op == IrOp.F32Add || ins.op == IrOp.F32Sub || ins.op == IrOp.F32Mul || ins.op == IrOp.F32Div
            || ins.op == IrOp.F32Cmp || ins.op == IrOp.F64Add || ins.op == IrOp.F64Sub || ins.op == IrOp.F64Mul
            || ins.op == IrOp.F64Div || ins.op == IrOp.F64AddConst || ins.op == IrOp.F64SubConst
            || ins.op == IrOp.F64MulConst || ins.op == IrOp.F64MulAdd || ins.op == IrOp.F64SubAdd
            || ins.op == IrOp.F64Cmp || ins.op == IrOp.F64CmpConst || ins.op == IrOp.F64AddBrIfGtConst
            || ins.op == IrOp.F64ConvertI32S || ins.op == IrOp.F64ConvertI32U
            || ins.op == IrOp.F32ConvertI32S || ins.op == IrOp.F32ConvertI32U
            || ins.op == IrOp.F64PromoteF32 || ins.op == IrOp.F32DemoteF64
            || ins.op == IrOp.BrIfF64Lt || ins.op == IrOp.BrIfF64Gt || ins.op == IrOp.BrIfF64Le
            || ins.op == IrOp.BrIfF64Ge || ins.op == IrOp.BrIfNotF64Lt || ins.op == IrOp.BrIfNotF64Gt
            || ins.op == IrOp.BrIfNotF64Le || ins.op == IrOp.BrIfNotF64Ge
            || ins.op == IrOp.BrIfF64LtConst || ins.op == IrOp.BrIfF64GtConst
            || ins.op == IrOp.BrIfF64LeConst || ins.op == IrOp.BrIfF64GeConst
            || ins.op == IrOp.BrIfNotF64LtConst || ins.op == IrOp.BrIfNotF64GtConst
            || ins.op == IrOp.BrIfNotF64LeConst || ins.op == IrOp.BrIfNotF64GeConst
            || ins.op == IrOp.F32Unary || ins.op == IrOp.F64Unary
            || ins.op == IrOp.F32MinMax || ins.op == IrOp.F64MinMax
        {
            has_xmm_op = true;
        }
        if ins.op == IrOp.Const64 || ins.op == IrOp.I64MulConst || ins.op == IrOp.I64XorMulConst
            || ins.op == IrOp.F64AddConst || ins.op == IrOp.F64SubConst || ins.op == IrOp.F64MulConst
            || ins.op == IrOp.F64CmpConst || ins.op == IrOp.F64AddBrIfGtConst
            || ins.op == IrOp.BrIfF64LtConst || ins.op == IrOp.BrIfF64GtConst
            || ins.op == IrOp.BrIfF64LeConst || ins.op == IrOp.BrIfF64GeConst
            || ins.op == IrOp.BrIfNotF64LtConst || ins.op == IrOp.BrIfNotF64GtConst
            || ins.op == IrOp.BrIfNotF64LeConst || ins.op == IrOp.BrIfNotF64GeConst
        {
            uses_consts = true;
        }
        if !loop_classify_instr(ins, kind[..], freq[..], written[..], used, cpu_feats) || used.len >= 128 {
            return plan;
        }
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
    // In pure integer loops (literally zero XMM ops), `Mov` is strictly GPR-to-GPR so MIXED vars are pure GPR.
    if has_mix && !has_xmm_op {
        for v in used {
            if kind[v] == LOOP_KIND_MIXED {
                kind[v] = LOOP_KIND_GPR;
                total_g += 1;
            }
        }
        has_mix = false;
    }

    // Reserve slot 5 (`R11`) for immutable `CTX_CONSTS` when the loop uses `const64` and has a free GPR.
    let pin_consts = uses_consts && !has_mix && total_g < RC_GPR_COUNT;
    let avail_g: i64 = if pin_consts { RC_GPR_COUNT - 1 } else { RC_GPR_COUNT };
    let g_cap:   i64 = min(avail_g, total_g);
    let x_cap:   i64 = min(RC_XMM_COUNT, total_x);

    // Boost loop-tail control variables so induction/counter/limit regs are always prioritized for pinning.
    let tail_ins = ir[tail_pc];
    if tail_ins.op == IrOp.I32DecBrIf {
        if freq[tail_ins.r0] < 230 { freq[tail_ins.r0] += 16; }
    } else if tail_ins.op == IrOp.I32IncBrIfLeS || tail_ins.op == IrOp.I32IncBrIfLtS
        || tail_ins.op == IrOp.I32IncBrIfLeU || tail_ins.op == IrOp.I32IncBrIfLtU
        || tail_ins.op == IrOp.I32IncBrIfNe || tail_ins.op == IrOp.I32AddImmBrIfNe
    {
        if freq[tail_ins.r0] < 230 { freq[tail_ins.r0] += 16; }
        if freq[tail_ins.r1] < 230 { freq[tail_ins.r1] += 16; }
    } else if tail_ins.op == IrOp.I32AddBrIfLeS || tail_ins.op == IrOp.I32AddBrIfLtS
        || tail_ins.op == IrOp.I32AddBrIfLeU || tail_ins.op == IrOp.I32AddBrIfLtU
        || tail_ins.op == IrOp.I32AddBrIfNe
    {
        if freq[tail_ins.r0] < 230 { freq[tail_ins.r0] += 16; }
        if freq[tail_ins.r1] < 230 { freq[tail_ins.r1] += 16; }
        if freq[tail_ins.r2] < 230 { freq[tail_ins.r2] += 16; }
    }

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
        guard idx >= 0 && idx < RC_GPR_COUNT else { break; }
        plan.g_vreg[idx] = best_v;
        plan.g_dirty[idx] = written[best_v];
        plan.g_cnt = idx + 1;
    }
    // Guarantee free unpinned GPR slots >= max distinct unpinned GPRs per instruction so `rc_pick_slot`
    // can never evict a pinned loop register across back-edges.
    while plan.g_cnt > 0 && (total_g > plan.g_cnt || has_mix) {
        var max_u: i64 = 0;
        for &ins in ir[head_pc..tail_pc + 1] {
            let u = jit_count_unpinned_in_op(ins, kind[..], picked[..], false);
            if u > max_u { max_u = u; }
        }
        if avail_g - plan.g_cnt >= max_u { break; }
        let gi = plan.g_cnt - 1;
        plan.g_cnt = gi;
        if gi >= 0 && gi < plan.g_vreg.len {
            picked[plan.g_vreg[gi]] = false;
        }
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
        guard idx >= 0 && idx < RC_XMM_COUNT else { break; }
        plan.x_vreg[idx] = best_v;
        plan.x_dirty[idx] = written[best_v];
        plan.x_is_f64[idx] = kind[best_v] == LOOP_KIND_F64;
        plan.x_cnt = idx + 1;
    }
    // Same exact unpinned capacity proof for XMM slots (handles 3-op FP and 4-op F64MulAdd/F64SubAdd).
    while plan.x_cnt > 0 && (total_x > plan.x_cnt || has_mix) {
        var max_u: i64 = 0;
        for &ins in ir[head_pc..tail_pc + 1] {
            let u = jit_count_unpinned_in_op(ins, kind[..], picked[..], true);
            if u > max_u { max_u = u; }
        }
        if RC_XMM_COUNT - plan.x_cnt >= max_u { break; }
        let xi = plan.x_cnt - 1;
        plan.x_cnt = xi;
        if xi >= 0 && xi < plan.x_vreg.len {
            picked[plan.x_vreg[xi]] = false;
        }
    }

    guard plan.g_cnt > 0 || plan.x_cnt > 0 else { return plan; }
    plan.active = true;
    plan.pin_consts = pin_consts;
    plan.head_pc = head_pc;
    plan.tail_pc = tail_pc;
    jit_try_plan_mem_hoist(ir, plan, cpu_feats);
    return plan;
}

inline fn jit_mem_op_width(op: IrOp) -> u64 {
    return match op {
        I32Load8S, I32Load8U, I32Load8UAdd, I64Load8S, I64Load8U,
        I32Store8, I64Store8, I32Store8Imm, I32Store8ImmAdd => 1,
        I32Load16S, I32Load16U, I64Load16S, I64Load16U, I32Store16, I64Store16 => 2,
        I32Load, I32LoadAdd, F32Load, I64Load32S, I64Load32U, I32Store, I32StoreAdd, I64Store32 => 4,
        I64Load, F64Load, I64Store => 8,
        _ => 0,
    };
}

inline fn jit_plan_has_pinned_gpr(plan: const JitLoopPlan&, vreg: u8) -> bool {
    let gn = min(plan.g_cnt, RC_GPR_COUNT);
    guard gn >= 0 && gn <= plan.g_vreg.len else { return false; }
    for i in gn {
        if plan.g_vreg[i] == vreg { return true; }
    }
    return false;
}

// Checks whether a small promoted counted loop can hoist all linear-memory bounds checks on its
// induction variable into a dynamic preheader guard (`slow_loop` fallback preserves exact W3C semantics).
fn jit_try_plan_mem_hoist(ir: const IrInstr[:], plan: JitLoopPlan&, cpu_feats: i32 = 0) {
    let head = plan.head_pc;
    let tail_pc = plan.tail_pc;
    guard tail_pc > head && (tail_pc - head) <= MAX_HOIST_LOOP_LEN else { return; }
    guard head >= 0 && head <= tail_pc && tail_pc < ir.len else { return; }
    let tail = ir[tail_pc];
    let body = ir[head..tail_pc];
    var hk:     u8   = HOIST_NONE;
    var h_le:   bool = false;
    var h_idx:  u8   = 0;
    var h_lim:  u8   = 0;
    var h_step: u8   = 0;
    match tail.op {
        I32IncBrIfLeS, I32IncBrIfLtS => {
            hk = HOIST_INC_S;
            h_le = tail.op == IrOp.I32IncBrIfLeS;
            h_idx = tail.r0;
            h_lim = tail.r1;
            h_step = 1;
        },
        I32IncBrIfLeU, I32IncBrIfLtU => {
            hk = HOIST_INC_U;
            h_le = tail.op == IrOp.I32IncBrIfLeU;
            h_idx = tail.r0;
            h_lim = tail.r1;
            h_step = 1;
        },
        I32AddBrIfLeS, I32AddBrIfLtS => {
            hk = HOIST_ADD_S;
            h_le = tail.op == IrOp.I32AddBrIfLeS;
            h_idx = tail.r0;
            h_step = tail.r1;
            h_lim = tail.r2;
        },
        I32AddBrIfLeU, I32AddBrIfLtU => {
            hk = HOIST_ADD_U;
            h_le = tail.op == IrOp.I32AddBrIfLeU;
            h_idx = tail.r0;
            h_step = tail.r1;
            h_lim = tail.r2;
        },
        I32AddImmBrIfNe => {
            if tail.r2 > 0 && (tail.r2 & (tail.r2 - 1)) == 0 {
                hk = HOIST_ADD_IMM_NE;
                h_idx = tail.r0;
                h_lim = tail.r1;
                h_step = tail.r2;
            }
        },
        I32DecBrIf => {
            // Look for a single pointer bump `I32AddImm(ptr, ptr, 1..64)` in the body (`arx_mem` pattern).
            var cand_ptr:  u8  = 0;
            var cand_step: u8  = 0;
            var bump_cnt:  i64 = 0;
            for &b_ins in body {
                if b_ins.op == IrOp.I32AddImm && b_ins.r0 == b_ins.r1 && b_ins.r0 != tail.r0
                    && b_ins.imm >= 1 && b_ins.imm <= 64
                {
                    cand_ptr = b_ins.r0;
                    cand_step = b_ins.imm as! u8;
                    bump_cnt += 1;
                }
            }
            if bump_cnt == 1 {
                hk = HOIST_DEC_PTR;
                h_idx = cand_ptr;
                h_lim = tail.r0; // loop counter `cnt`
                h_step = cand_step;
            }
        },
        _ => {},
    }
    guard hk != HOIST_NONE else { return; }
    guard jit_plan_has_pinned_gpr(plan, h_idx) && jit_plan_has_pinned_gpr(plan, h_lim) else { return; }
    if hk == HOIST_ADD_S || hk == HOIST_ADD_U {
        guard jit_plan_has_pinned_gpr(plan, h_step) && h_step != h_idx else { return; }
    }
    guard h_idx != h_lim else { return; }

    var body_kind = default<u8[256]>();
    var body_freq = default<u8[256]>();
    var body_wr = default<bool[256]>();
    var body_used: u8[..128] = [];
    var max_end:   i64       = 0;
    var mem_cnt:   i64       = 0;
    var ptr_bumped = false;
    var ptr_wr_cnt: i64 = 0;
    for &ins in body {
        if jit_is_cond_branch_op(ins.op)
            || ins.op == IrOp.I32DivS || ins.op == IrOp.I32DivU || ins.op == IrOp.I32RemS || ins.op == IrOp.I32RemU
            || ins.op == IrOp.I64DivS || ins.op == IrOp.I64DivU || ins.op == IrOp.I64RemS || ins.op == IrOp.I64RemU
        {
            return;
        }
        if !loop_classify_instr(ins, body_kind[..], body_freq[..], body_wr[..], body_used, cpu_feats)
            || body_used.len >= 128
        {
            return;
        }
        if hk == HOIST_DEC_PTR && ins.op == IrOp.I32AddImm && ins.r0 == h_idx && ins.r1 == h_idx
            && ins.imm == h_step
        {
            guard !ptr_bumped else { return; }
            ptr_bumped = true;
            ptr_wr_cnt += 1;
            body_wr[h_idx] = false;
            continue;
        }
        if hk == HOIST_DEC_PTR && body_wr[h_idx] {
            return;
        }
        let w = jit_mem_op_width(ins.op) as! i64;
        if w > 0 && ins.r1 == h_idx {
            if ptr_bumped { return; }
            let end_i = ins.imm + w;
            if end_i > max_end { max_end = end_i; }
            mem_cnt += 1;
        }
    }
    guard mem_cnt > 0 && max_end <= 0x7FFFFFFF else { return; }
    guard !body_wr[h_lim] else { return; }
    if hk == HOIST_DEC_PTR {
        guard ptr_wr_cnt == 1 else { return; }
    } else {
        guard !body_wr[h_idx] else { return; }
    }
    if hk == HOIST_ADD_S || hk == HOIST_ADD_U {
        guard !body_wr[h_step] else { return; }
    }

    plan.hoist_mem = true;
    plan.hoist_kind = hk;
    plan.hoist_le = h_le;
    plan.hoist_idx = h_idx;
    plan.hoist_lim = h_lim;
    plan.hoist_step = h_step;
    plan.hoist_end = max_end as! u64;
}

// Re-arms `rc` pinned metadata without reloading from `[r12]` (used at slow-loop entry after hoist guard).
fn jit_rearm_loop_rc(rc: RegCache&, plan: const JitLoopPlan&) {
    rc_clear_no_flush(rc);
    let gn = min(plan.g_cnt, RC_GPR_COUNT);
    if gn >= 0 && gn <= plan.g_vreg.len {
        for i in gn {
            rc_pin_gpr(rc, i, plan.g_vreg[i], plan.g_dirty[i]);
        }
    }
    if plan.pin_consts && gn < RC_GPR_COUNT {
        rc.consts_gpr = R11;
    }
    let xn = min(plan.x_cnt, RC_XMM_COUNT);
    if xn >= 0 && xn <= plan.x_vreg.len {
        for i in xn {
            rc_pin_xmm(rc, i, plan.x_vreg[i], plan.x_dirty[i], plan.x_is_f64[i]);
        }
    }
}

// Emits dynamic preheader bounds guard jumping to `slow_loop` on any edge case (negative, wrap, OOB).
// Returns jump displacement offsets to patch to `slow_loop` entry.
fn jit_emit_hoist_guard(c: u8[>..]&, rc: const RegCache&, plan: const JitLoopPlan&) -> u32[..8] {
    var fixups: u32[..8] = [];
    let si = rc_find_gpr(rc, plan.hoist_idx);
    let sl = rc_find_gpr(rc, plan.hoist_lim);
    guard si >= 0 && sl >= 0 else { return fixups; }
    let pi = rc_gpr_phys(si);
    let pl = rc_gpr_phys(sl);
    let max_end_i32 = plan.hoist_end as! i32;

    if plan.hoist_kind == HOIST_INC_S {
        x64_test_rr(c, false, pi, pi);
        fixups.push(x64_jcc_rel32(c, CC_S) as! u32);
        x64_test_rr(c, false, pl, pl);
        fixups.push(x64_jcc_rel32(c, CC_S) as! u32);
        x64_alu_rr(c, false, 0x39, pi, pl);
        fixups.push(x64_jcc_rel32(c, CC_G) as! u32);
        x64_alu_ri(c, false, 7, pl, 0x7FFFFFFE);
        fixups.push(x64_jcc_rel32(c, CC_G) as! u32);
        x64_mov_rr(c, false, RAX, pl);
        x64_alu_ri(c, true, 0, RAX, max_end_i32);
        x64_alu_rr(c, true, 0x39, RAX, R14);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
    } else if plan.hoist_kind == HOIST_ADD_S {
        let ss = rc_find_gpr(rc, plan.hoist_step);
        guard ss >= 0 else { return fixups; }
        let ps = rc_gpr_phys(ss);
        x64_test_rr(c, false, pi, pi);
        fixups.push(x64_jcc_rel32(c, CC_S) as! u32);
        x64_test_rr(c, false, pl, pl);
        fixups.push(x64_jcc_rel32(c, CC_S) as! u32);
        x64_test_rr(c, false, ps, ps);
        fixups.push(x64_jcc_rel32(c, CC_LE) as! u32);
        x64_alu_rr(c, false, 0x39, pi, pl);
        fixups.push(x64_jcc_rel32(c, CC_G) as! u32);
        x64_mov_rr(c, false, RAX, pl);
        x64_mov_rr(c, false, RCX, ps);
        x64_alu_rr(c, true, 0x01, RAX, RCX);
        x64_alu_ri(c, true, 7, RAX, 0x7FFFFFFF);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
        x64_mov_rr(c, false, RAX, pl);
        x64_alu_ri(c, true, 0, RAX, max_end_i32);
        x64_alu_rr(c, true, 0x39, RAX, R14);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
    } else if plan.hoist_kind == HOIST_ADD_IMM_NE {
        let step_i32: i32 = plan.hoist_step;
        x64_alu_rr(c, false, 0x39, pi, pl);
        fixups.push(x64_jcc_rel32(c, CC_AE) as! u32);
        if step_i32 > 1 {
            x64_mov_rr(c, false, RAX, pl);
            x64_alu_rr(c, false, 0x29, RAX, pi);
            x64_alu_ri(c, false, 4, RAX, step_i32 - 1);
            fixups.push(x64_jcc_rel32(c, CC_NE) as! u32);
        }
        x64_mov_rr(c, false, RAX, pl);
        x64_alu_ri(c, true, 5, RAX, step_i32);
        x64_alu_ri(c, true, 0, RAX, max_end_i32);
        x64_alu_rr(c, true, 0x39, RAX, R14);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
    } else if plan.hoist_kind == HOIST_INC_U {
        x64_alu_rr(c, false, 0x39, pi, pl);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
        x64_alu_ri(c, false, 7, pl, -1);
        fixups.push(x64_jcc_rel32(c, CC_E) as! u32);
        x64_mov_rr(c, false, RAX, pl);
        x64_alu_ri(c, true, 0, RAX, max_end_i32);
        x64_alu_rr(c, true, 0x39, RAX, R14);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
    } else if plan.hoist_kind == HOIST_ADD_U {
        let ss = rc_find_gpr(rc, plan.hoist_step);
        guard ss >= 0 else { return fixups; }
        let ps = rc_gpr_phys(ss);
        x64_test_rr(c, false, ps, ps);
        fixups.push(x64_jcc_rel32(c, CC_E) as! u32);
        x64_alu_rr(c, false, 0x39, pi, pl);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
        x64_mov_rr(c, false, RAX, pl);
        x64_mov_rr(c, false, RCX, ps);
        x64_alu_rr(c, true, 0x01, RAX, RCX);
        x64_mov_ri32(c, RDX, 0xFFFFFFFF);
        x64_alu_rr(c, true, 0x39, RAX, RDX);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
        x64_mov_rr(c, false, RAX, pl);
        x64_alu_ri(c, true, 0, RAX, max_end_i32);
        x64_alu_rr(c, true, 0x39, RAX, R14);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
    } else if plan.hoist_kind == HOIST_DEC_PTR {
        let step_i32: i32 = plan.hoist_step;
        x64_test_rr(c, false, pl, pl);
        fixups.push(x64_jcc_rel32(c, CC_LE) as! u32);
        x64_mov_rr(c, false, RAX, pl);
        x64_alu_ri(c, true, 5, RAX, 1);
        if step_i32 > 1 {
            x64_imul_ri(c, true, RAX, RAX, step_i32);
        }
        x64_mov_rr(c, false, RCX, pi);
        x64_alu_rr(c, true, 0x01, RAX, RCX);
        x64_alu_ri(c, true, 0, RAX, max_end_i32);
        x64_alu_rr(c, true, 0x39, RAX, R14);
        fixups.push(x64_jcc_rel32(c, CC_A) as! u32);
    }
    // Zero-extend `pi` to 64 bits once in preheader so unchecked SIB+disp32 `[r13 + pi + off]` is exact on iter 0.
    x64_mov_rr(c, false, pi, pi);
    return fixups;
}

// Emits cold entry pre-loads for pinned registers and records `plan.hot_off` for zero-reload back-edges.
fn jit_emit_loop_preheader(c: u8[>..]&, rc: RegCache&, plan: JitLoopPlan&, align_hot: bool = true) {
    let gn = min(plan.g_cnt, RC_GPR_COUNT);
    if gn >= 0 && gn <= plan.g_vreg.len {
        for i in gn {
            let v = plan.g_vreg[i];
            x64_load_disp(c, true, rc_gpr_phys(i), R12, rc_reg_off(v));
            rc_pin_gpr(rc, i, v, plan.g_dirty[i]);
        }
    }
    if plan.pin_consts && gn < RC_GPR_COUNT {
        x64_load_disp(c, true, R11, RBX, CTX_CONSTS);
        rc.consts_gpr = R11;
    }
    let xn = min(plan.x_cnt, RC_XMM_COUNT);
    if xn >= 0 && xn <= plan.x_vreg.len {
        for i in xn {
            let v = plan.x_vreg[i];
            let is_f64 = plan.x_is_f64[i];
            x64_xmm_load_disp(c, is_f64, rc_xmm_phys(i), R12, rc_reg_off(v));
            rc_pin_xmm(rc, i, v, plan.x_dirty[i], is_f64);
        }
    }
    if align_hot { x64_align_nops(c, 32); }
    plan.hot_off = c.len;
}

// Records an out-of-line fuel bailout or mid-loop exit stub for a promoted inner loop.
fn jit_record_loop_bail(
    b:         JitBuilder&,
    rc:        const RegCache&,
    disp_off:  i64,
    resume_pc: u32,
    target_pc: u32,
    cost:      u8,
    need_res:  bool,
    is_exit:   bool = false,
) {
    guard b.loop_bails.len < b.loop_bails.cap else { return; }
    var lb = JitLoopBail {
        disp_off:  disp_off as! u32,
        resume_pc: resume_pc,
        target_pc: target_pc,
        cost:      cost,
        need_res:  need_res,
        is_exit:   is_exit,
        ..
    };
    var gm = if is_exit { rc.g_valid & rc.g_dirty } else { rc.g_valid & rc.g_pinned & rc.g_dirty };
    var gc: i64 = 0;
    while gm != 0 && gc < RC_GPR_COUNT {
        let s = ctz(gm);
        if s >= 0 && s < RC_GPR_COUNT {
            lb.g_vreg[gc] = rc.g_vreg[s];
            lb.g_slot[gc] = s as! u8;
            gc += 1;
        }
        gm &= gm - 1;
    }
    lb.g_cnt = gc as! u8;
    var xm = if is_exit { rc.x_valid & rc.x_dirty } else { rc.x_valid & rc.x_pinned & rc.x_dirty };
    var xc: i64 = 0;
    while xm != 0 && xc < RC_XMM_COUNT {
        let s = ctz(xm);
        if s >= 0 && s < RC_XMM_COUNT {
            lb.x_vreg[xc] = rc.x_vreg[s];
            lb.x_slot[xc] = s as! u8;
            if rc_xmm_is_f64(rc, s) { lb.x_is_f64_mask |= rc_bit(xc); }
            xc += 1;
        }
        xm &= xm - 1;
    }
    lb.x_cnt = xc as! u8;
    b.loop_bails.push(lb);
}

// Emits out-of-line loop fuel bailout and mid-loop exit stubs (flushes dirty regs off the hot path).
fn jit_emit_loop_bail_stubs(b: JitBuilder&, pc_offsets: u32[>..]&) {
    let c .= b.code;
    for &lb in b.loop_bails {
        patch_rel32(c, lb.disp_off, c.len);
        let gc = min(lb.g_cnt as i64, RC_GPR_COUNT);
        if gc >= 0 && gc <= lb.g_vreg.len {
            for i in gc {
                x64_store_disp(c, true, R12, rc_reg_off(lb.g_vreg[i]), rc_gpr_phys(lb.g_slot[i]));
            }
        }
        let xc = min(lb.x_cnt as i64, RC_XMM_COUNT);
        if xc >= 0 && xc <= lb.x_vreg.len {
            for i in xc {
                rc_store_xmm(c, lb.x_vreg[i], rc_xmm_phys(lb.x_slot[i]), (lb.x_is_f64_mask & rc_bit(i)) != 0);
            }
        }
        let rpc: i64 = lb.resume_pc;
        if lb.is_exit {
            if lb.need_res && rpc >= 0 && rpc < pc_offsets.len {
                pc_offsets[rpc] = c.len as! u32;
            }
            jit_emit_fuel_jump(b, lb.cost, lb.resume_pc, lb.target_pc);
            continue;
        }
        jit_emit_exit_now(b, lb.resume_pc, JIT_TRAP_FUEL, RUN_TRAP, lb.cost);

        // For `BrIf*` back-edges where `resume_pc == B` (and `B > L`), emit clean resume trampoline
        if lb.need_res && rpc >= 0 && rpc < pc_offsets.len {
            pc_offsets[rpc] = c.len as! u32;
            jit_emit_fuel_jump(b, lb.cost, lb.resume_pc, lb.target_pc);
        }
    }
}
