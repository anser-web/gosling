// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Baseline x86-64 JIT compiler and Sans-IO execution bridge for gosling.
// Lowers validated 8-byte register IR (`Module.ir`) in O(N) linear time into strict W^X RX
// native code with hardware RSB call/ret fast path, basic-block GPR/XMM caching, and inner-loop pinning.
namespace gosling;

import std;
import .types;
import .ir;
import .memory;
import .module;
import .state;
import .interp_cold;
import .exec;
import .instance;
import .jit_x64;
import .jit_regcache;
import .jit_emit;
import .jit_loop;
import .jit_ops;
import .jit_branch;
import .jit_simd;

extern fn native_jit_is_supported() -> i32 = "gosling_jit_is_supported";
extern fn native_jit_abi() -> i32 = "gosling_jit_abi";
extern fn native_jit_cpu_features() -> i32 = "gosling_jit_cpu_features";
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

inline fn jit_mark_leader(bits: u64[:], pc: i64, ir_len: i64) {
    guard pc >= 0 && pc <= ir_len else { return; }
    let w = pc >> 6;
    guard w < bits.len else { return; }
    bits[w] |= (1 as u64) << ((pc & 63) as! u64);
}

inline fn jit_is_leader(bits: const u64[:], pc: i64) -> bool {
    let w = pc >> 6;
    guard pc >= 0 && w < bits.len else { return true; }
    return (bits[w] & ((1 as u64) << ((pc & 63) as! u64))) != 0;
}

inline fn jit_is_cold_op(ins: IrInstr, cpu_feats: i32) -> bool {
    return match ins.op {
        CallImport, CallIndirect, ReturnCall, ReturnCallIndirect, CallRef, ReturnCallRef, RefAsNonNull,
        Throw, ThrowRef, CallExt,
        MovV128, MemoryGrow, MemoryGrowIdx, MemoryGrow64, MemorySizeIdx, MemLoadIdx, MemStoreIdx,
        MemLoad64, MemStore64,
        ConvCold, TableGet, TableSet, BulkOp, WideArith,
        V128Load, V128Store, V128Const, SimdMem, SimdOp, SimdShuffle, SimdBitselect, SimdTernary,
        SelectV128, GlobalGetV128, GlobalSetV128, RetV128,
        LocalGetExt, LocalSetExt, AtomicOp => true,
        I32Popcnt, I64Popcnt => (cpu_feats & CPU_FEAT_POPCNT) == 0,
        F32Unary, F64Unary => ins.imm > FOP_SQRT || ((cpu_feats & CPU_FEAT_SSE41) == 0 && ins.imm > FOP_NEG && ins.imm < FOP_SQRT),
        F32MinMax, F64MinMax => ins.imm != FMM_COPYSIGN,
        _ => false,
    };
}

inline fn jit_is_loop_head(bits: const u64[:], pc: i64) -> bool {
    let w = pc >> 6;
    guard pc >= 0 && w < bits.len else { return false; }
    return (bits[w] & ((1 as u64) << ((pc & 63) as! u64))) != 0;
}

// Single O(N) pass marking every basic-block leader and every backward-branch loop header
// into stack-resident bitsets (zero data stacks; PCs >= 8,192 conservatively default to leader=true).
fn jit_build_leader_bits(ir: const IrInstr[:], mv: const JitModView&, bs: u64[:], lheads: u64[:], cpu_feats: i32) {
    let n = ir.len;
    jit_mark_leader(bs, 0, n);
    jit_mark_leader(bs, n, n);
    for &f in mv.funcs {
        jit_mark_leader(bs, f.ir_start, n);
    }
    for t in mv.br_targets {
        jit_mark_leader(bs, t, n);
    }
    for &h in mv.exn_handlers {
        jit_mark_leader(bs, h.target_pc, n);
    }
    for &ins, pc in ir {
        if ins.op == IrOp.Br || jit_is_cond_branch_op(ins.op) {
            jit_mark_leader(bs, ins.imm, n);
            if ins.imm <= pc {
                jit_mark_leader(lheads, ins.imm, n);
            }
        }
        let is_cold = jit_is_cold_op(ins, cpu_feats) && !jit_simd_is_hot_op(ins, mv.const64, cpu_feats);
        if ins.op == IrOp.Br || ins.op == IrOp.BrTable || ins.op == IrOp.TrapUnreach
            || ins.op == IrOp.CallInternal || ins.op == IrOp.Ret0 || ins.op == IrOp.Ret1
            || ins.op == IrOp.RetI32Add || ins.op == IrOp.RetN || is_cold
        {
            jit_mark_leader(bs, pc + 1, n);
        }
    }
}

const JIT_CAT_COLD:   u8 = 0;
const JIT_CAT_BRANCH: u8 = 1;
const JIT_CAT_MISC:   u8 = 2;
const JIT_CAT_MEM:    u8 = 3;
const JIT_CAT_I32:    u8 = 4;
const JIT_CAT_I64:    u8 = 5;
const JIT_CAT_FP:     u8 = 6;

inline fn jit_op_category(op: IrOp) -> u8 {
    return match op {
        Br, BrIf, BrIfZero,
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
        I32AddImmBrIfNe, I32DecBrIf, F64AddBrIfGtConst, BrTable => JIT_CAT_BRANCH,
        Nop, TrapUnreach, Mov, ConstU32, Const64, Select, GlobalGet, GlobalSet,
        RefNull, RefIsNull, RefFunc => JIT_CAT_MISC,
        I32Load, I32LoadAdd, I64Load, F32Load, F64Load,
        I32Load8S, I32Load8U, I32Load8UAdd, I32Load16S, I32Load16U,
        I64Load8S, I64Load8U, I64Load16S, I64Load16U, I64Load32S, I64Load32U,
        I32Store, I32StoreAdd, I64Store, I32Store8, I32Store8Imm, I32Store8ImmAdd,
        I32Store16, I64Store8, I64Store16, I64Store32, MemorySize => JIT_CAT_MEM,
        I32Add, I32Sub, I32Mul, I32DivS, I32DivU, I32RemS, I32RemU,
        I32And, I32Or, I32Xor, I32Shl, I32ShrS, I32ShrU, I32Rotl, I32Rotr,
        I32AddImm, I32SubImm, I32MulImm, I32AndImm, I32OrImm, I32XorImm,
        I32ShlImm, I32ShrSImm, I32ShrUImm, I32RotlImm, I32RotrImm,
        I32XorRotlImm, I32AddRotlImm, I32XorShrUImm,
        I32Eqz, I32Clz, I32Ctz, I32Popcnt,
        I32Eq, I32Ne, I32LtS, I32LtU, I32GtS, I32GtU, I32LeS, I32LeU, I32GeS, I32GeU,
        I32EqImm, I32NeImm, I32LtSImm, I32LtUImm, I32GtSImm, I32GtUImm,
        I32LeSImm, I32LeUImm, I32GeSImm, I32GeUImm => JIT_CAT_I32,
        I64Add, I64Sub, I64Mul, I64MulConst, I64XorMulConst,
        I64DivS, I64DivU, I64RemS, I64RemU,
        I64And, I64Or, I64Xor, I64Shl, I64ShrS, I64ShrU, I64ShrUImm, I64Rotl, I64Rotr,
        I64Eqz, I64Clz, I64Ctz, I64Popcnt,
        I64Eq, I64Ne, I64LtS, I64LtU, I64GtS, I64GtU, I64LeS, I64LeU, I64GeS, I64GeU => JIT_CAT_I64,
        F32Add, F32Sub, F32Mul, F32Div, F32Cmp, F32Unary, F32MinMax,
        F64Add, F64Sub, F64Mul, F64Div, F64AddConst, F64SubConst, F64MulConst,
        F64MulAdd, F64SubAdd, F64Cmp, F64CmpConst, F64Unary, F64MinMax,
        I32WrapI64, I64ExtendI32S, I64ExtendI32U,
        F64ConvertI32S, F64ConvertI32U, F32ConvertI32S, F32ConvertI32U,
        F64PromoteF32, F32DemoteF64,
        I32Extend8S, I32Extend16S, I64Extend8S, I64Extend16S, I64Extend32S => JIT_CAT_FP,
        _ => JIT_CAT_COLD,
    };
}

// Emits a single IR instruction body inside `jit_compile_module` (shared by main loop and hoisted loop clones).
fn jit_emit_ir_instr(
    b:              JitBuilder&,
    rc:             RegCache&,
    pc_offsets:     u32[>..]&,
    lp:             const JitLoopPlan&,
    ir:             const IrInstr[:],
    mv:             const JitModView&,
    lbits:          const u64[:],
    pc:             i64,
    ins:            IrInstr,
    cur_is_leader:  bool,
    next_is_leader: bool,
) -> bool {
    let cur_pc = pc as! u32;
    if ins.op == IrOp.CallInternal {
        rc_flush_all_and_clear(b.code, rc);
        if pc < pc_offsets.len { pc_offsets[pc] = b.code.len as! u32; }
        jit_emit_call_internal(b, ir, mv.funcs, lbits, cur_pc, ins);
        return false;
    }
    if ins.op == IrOp.Ret0 || ins.op == IrOp.Ret1 || ins.op == IrOp.RetI32Add || ins.op == IrOp.RetN {
        var ret_gpr: u8 = RC_NO_PROTECT;
        if ins.op == IrOp.Ret0 {
            rc_clear_no_flush(rc);
        } else if ins.op == IrOp.Ret1 {
            let s1 = rc_find_gpr(rc, ins.r1);
            if s1 >= 0 && ins.r1 != 0 && ins.r2 == 0 {
                ret_gpr = rc_gpr_phys(s1);
            } else {
                rc_evict_gpr_vreg(b.code, rc, ins.r1);
                rc_evict_xmm_vreg(b.code, rc, ins.r1);
            }
            rc_clear_no_flush(rc);
        } else if ins.op == IrOp.RetI32Add {
            rc_evict_gpr_vreg(b.code, rc, ins.r0);
            rc_evict_xmm_vreg(b.code, rc, ins.r0);
            rc_evict_gpr_vreg(b.code, rc, ins.r1);
            rc_evict_xmm_vreg(b.code, rc, ins.r1);
            rc_clear_no_flush(rc);
        } else {
            rc_flush_all_and_clear(b.code, rc);
        }
        if pc < pc_offsets.len { pc_offsets[pc] = b.code.len as! u32; }
        jit_emit_return(b, cur_pc, ins, ret_gpr);
        return false;
    }
    let handled = if jit_simd_is_hot_op(ins, mv.const64, b.cpu_feats) {
        jit_emit_simd_op(b, rc, mv.const64, cur_pc, ins)
    } else {
        match jit_op_category(ins.op) {
            JIT_CAT_BRANCH => jit_emit_branch_op(b, rc, pc_offsets, lp, ir, mv.br_tables, cur_pc, ins, cur_is_leader, next_is_leader),
            JIT_CAT_MISC => jit_emit_misc_op(b, rc, mv.const64, cur_pc, ins),
            JIT_CAT_MEM => jit_emit_mem_op(b, rc, cur_pc, ins),
            JIT_CAT_I32 => jit_emit_i32_op(b, rc, cur_pc, ins),
            JIT_CAT_I64 => jit_emit_i64_op(b, rc, mv.const64, cur_pc, ins),
            JIT_CAT_FP => jit_emit_float_and_conv(b.code, rc, ins, b.cpu_feats),
            _ => false,
        }
    };
    if !handled {
        rc_flush_all_and_clear(b.code, rc);
        if pc < pc_offsets.len { pc_offsets[pc] = b.code.len as! u32; }
        jit_emit_exit_now(b, cur_pc, JIT_TRAP_NONE, RUN_COLD);
        return true;
    }
    return false;
}

// Emits a preheader-guarded unchecked fast loop + checked slow fallback for counted memory loops.
fn jit_emit_hoisted_loop(
    b:          JitBuilder&,
    rc:         RegCache&,
    pc_offsets: u32[>..]&,
    lp:         JitLoopPlan&,
    ir:         const IrInstr[:],
    mv:         const JitModView&,
    lbits:      const u64[:],
) {
    jit_emit_loop_preheader(b.code, rc, lp, false);
    let g_fixups = jit_emit_hoist_guard(b.code, rc, lp);
    x64_align_nops(b.code, 32);
    lp.hot_off = b.code.len;
    rc.mchk_hoist_active = true;
    rc.mchk_hoist_vreg = lp.hoist_idx;

    let head = lp.head_pc;
    let tail = lp.tail_pc;
    let ir_end = tail + 1;
    guard head >= 0 && head < ir_end && ir_end <= ir.len else { return; }
    let body = ir[head..ir_end];
    for &ins, off in body {
        let p = head + off;
        if off > 0 { pc_offsets.push(b.code.len as! u32); }
        let is_l = off == 0;
        let next_l = jit_is_leader(lbits, p + 1);
        let _ = jit_emit_ir_instr(b, rc, pc_offsets, lp, ir, mv, lbits, p, ins, is_l, next_l);
    }
    let skip_slow = x64_jmp_rel32(b.code);

    // Checked slow fallback (re-uses registers already loaded by preheader)
    let slow_off = b.code.len;
    for gf in g_fixups {
        patch_rel32(b.code, gf, slow_off);
    }
    jit_rearm_loop_rc(rc, lp);
    lp.hot_off = slow_off;
    for &ins, off in body {
        let p = head + off;
        let is_l = off == 0;
        let next_l = jit_is_leader(lbits, p + 1);
        let _ = jit_emit_ir_instr(b, rc, pc_offsets, lp, ir, mv, lbits, p, ins, is_l, next_l);
    }
    patch_rel32(b.code, skip_slow, b.code.len);
    lp.active = false;
}

// Compiles a validated `Module`'s register IR into a strict W^X RX x86-64 code buffer.
// Returns `false` if the host is not x86-64, `mod` is unvalidated, IR exceeds 24-bit PC space, or allocation fails.
fn jit_compile_module(jit: JitModule&, mod: const Module&) -> bool {
    jit_free(jit);
    guard mod.validated && native_jit_is_supported() != 0 && mod.ir.len < 0x00FFFFFF else { return false; }

    let is_sysv = native_jit_abi() != 0;
    let cpu_feats = native_jit_cpu_features();
    let ir = mod.ir[..];
    let mv = JitModView {
        const64:      mod.const64[..],
        br_tables:    mod.br_tables[..],
        br_targets:   mod.br_targets[..],
        funcs:        mod.funcs[..],
        exn_handlers: mod.exn_handlers[..],
    };
    var leader_bits = default<u64[128]>();
    var loop_head_bits = default<u64[128]>();
    let lbits = leader_bits[..];
    let lheads = loop_head_bits[..];
    jit_build_leader_bits(ir, mv, lbits, lheads, cpu_feats);

    var b = JitBuilder { cpu_feats: cpu_feats, .. };
    jit_emit_prologue(b, is_sysv, mod.uses_v128);

    var rc = RegCache { .. };
    var lp = JitLoopPlan { .. };
    var prev_was_cold = false;
    var skip_until_pc: i64 = -1;

    for &ins, pc in ir {
        if pc <= skip_until_pc { continue; }
        let cur_is_leader = jit_is_leader(lbits, pc) || prev_was_cold;
        prev_was_cold = false;
        let next_is_leader = jit_is_leader(lbits, pc + 1);
        if cur_is_leader {
            rc_flush_all_and_clear(b.code, rc);
            if jit_is_loop_head(lheads, pc) && b.loop_bails.len + 2 <= b.loop_bails.cap {
                lp = jit_try_plan_inner_loop(ir, lbits, pc, cpu_feats);
            } else {
                lp.active = false;
            }
        }
        jit.pc_offsets.push(b.code.len as! u32);
        if cur_is_leader && lp.active {
            if lp.hoist_mem {
                skip_until_pc = lp.tail_pc;
                jit_emit_hoisted_loop(b, rc, jit.pc_offsets, lp, ir, mv, lbits);
                continue;
            }
            jit_emit_loop_preheader(b.code, rc, lp);
        }
        prev_was_cold = jit_emit_ir_instr(b, rc, jit.pc_offsets, lp, ir, mv, lbits, pc, ins, cur_is_leader, next_is_leader);

        if lp.active && pc >= lp.tail_pc {
            lp.active = false;
        }
    }

    // End-of-IR sentinel offset
    rc_flush_all_and_clear(b.code, rc);
    jit.pc_offsets.push(b.code.len as! u32);
    jit_emit_exit_now(b, ir.len as! u32, JIT_TRAP_NONE, RUN_DONE);

    // Emit out-of-line promoted loop fuel bailouts BEFORE patching `b.bail_fixups` so every
    // fuel check inside loop exit stubs and resumed `BrIf*` trampolines is patched cleanly.
    jit_emit_loop_bail_stubs(b, jit.pc_offsets);

    // Emit out-of-line cold bailouts and CallInternal combined csp/flush checks
    for &bf in b.bail_fixups {
        patch_rel32(b.code, bf.disp_off, b.code.len);
        if bf.status == JIT_BAIL_CSP_CHECK {
            x64_cmp_rm_disp(b.code, true, RBP, RBX, CTX_FRAMES_LEN);
            let oob_csp = x64_jcc_rel32(b.code, CC_AE);
            let fl_c = x64_call_rel32(b.code);
            jit_add_pc_fixup(b, fl_c, JIT_FIXUP_FLUSH);
            let ret_j = x64_jmp_rel32(b.code);
            patch_rel32(b.code, ret_j, bf.resume_off);
            patch_rel32(b.code, oob_csp, b.code.len);
            jit_emit_exit_now(b, bf.resume_pc, JIT_TRAP_CALL_STK, RUN_TRAP);
        } else {
            jit_emit_exit_now(b, bf.resume_pc, bf.trap, bf.status, bf.restore_fuel);
        }
    }

    // Emit shared runtime stubs and exit epilogue, then patch all fixups
    let flush_off = jit_emit_flush_native_stub(b);
    let slow_r0_off, slow_r1_off = jit_emit_slow_ret_stubs(b);
    let exit_off = jit_emit_epilogue(b, is_sysv);
    guard b.code.len <= 0x7FFFF000 else {
        jit_free(jit);
        return false;
    }

    for &pf in b.pc_fixups {
        if pf.target_pc == JIT_FIXUP_EXIT {
            patch_rel32(b.code, pf.disp_off, exit_off);
        } else if pf.target_pc == JIT_FIXUP_FLUSH {
            patch_rel32(b.code, pf.disp_off, flush_off);
        } else if pf.target_pc == JIT_FIXUP_SLOW_RET0 {
            patch_rel32(b.code, pf.disp_off, slow_r0_off);
        } else if pf.target_pc == JIT_FIXUP_SLOW_RET1 {
            patch_rel32(b.code, pf.disp_off, slow_r1_off);
        } else {
            let tpc: i64 = pf.target_pc;
            guard tpc >= 0 && tpc < jit.pc_offsets.len else {
                jit_free(jit);
                return false;
            }
            patch_rel32(b.code, pf.disp_off, jit.pc_offsets[tpc]);
        }
    }

    let rx = native_jit_alloc_rx(b.code[..]);
    guard rx != 0 else {
        jit_free(jit);
        return false;
    }
    jit.code_base = rx;
    jit.code_len = b.code.len;
    jit.ready = true;
    return true;
}

// Advances a Sans-IO execution cursor using the compiled x86-64 JIT backend
// (falls back transparently to the interpreter if `!jit.ready`).
inline fn jit_step(inst: Instance&, mod: const Module&, jit: const JitModule&, exec: ExecState&) -> StepEvent {
    if !jit.ready || jit.code_base == 0 {
        return step(inst, mod, exec);
    }
    let ev = step_exec(inst, mod, exec, jit.code_base, jit.pc_offsets[..]);
    if ev.kind == StepKind.Trap {
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
    }
    return ev;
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
            MemoryGrow => { complete_memory_grow_event(inst, ev); },
        }
    }
    return finish_export_call(inst, mod, ft, 0);
}
