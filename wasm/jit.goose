// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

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

inline fn jit_is_cold_op(op: IrOp) -> bool {
    return match op {
        CallImport, CallIndirect, ReturnCall, ReturnCallIndirect, CallExt,
        MovV128, MemoryGrow, MemoryGrowIdx, MemorySizeIdx, MemLoadIdx, MemStoreIdx,
        I32Popcnt, I64Popcnt, F32Unary, F32MinMax, F64Unary, F64MinMax, ConvCold,
        TableGet, TableSet, BulkOp, WideArith,
        V128Load, V128Store, V128Const, SimdOp, SimdShuffle, SimdBitselect,
        LocalGetExt, LocalSetExt => true,
        _ => false,
    };
}

// Single O(N) pass marking every basic-block leader into a stack-resident 65,536-PC bitset
// (zero data stacks; PCs >= 65,536 conservatively default to `true` in `jit_is_leader`).
fn jit_build_leader_bits(mod: const Module&, bs: u64[:]) {
    let n = mod.ir.len;
    jit_mark_leader(bs, 0, n);
    jit_mark_leader(bs, n, n);
    for &f in mod.funcs {
        jit_mark_leader(bs, f.ir_start, n);
    }
    for t in mod.br_targets {
        jit_mark_leader(bs, t, n);
    }
    for &ins, pc in mod.ir {
        if ins.op == IrOp.Br || jit_is_cond_branch_op(ins.op) {
            jit_mark_leader(bs, ins.imm, n);
        }
        if ins.op == IrOp.Br || ins.op == IrOp.BrTable || ins.op == IrOp.TrapUnreach
            || ins.op == IrOp.CallInternal || ins.op == IrOp.Ret0 || ins.op == IrOp.Ret1
            || ins.op == IrOp.RetI32Add || ins.op == IrOp.RetN || jit_is_cold_op(ins.op)
        {
            jit_mark_leader(bs, pc + 1, n);
        }
    }
}

// Emits a single IR instruction body inside `jit_compile_module` (shared by main loop and hoisted loop clones).
fn jit_emit_ir_instr(
    b:              JitBuilder&,
    rc:             RegCache&,
    pc_offsets:     u32[>..]&,
    lp:             const JitLoopPlan&,
    mod:            const Module&,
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
        jit_emit_call_internal(b, mod, lbits, cur_pc, ins);
    } else if ins.op == IrOp.Ret0 || ins.op == IrOp.Ret1 || ins.op == IrOp.RetI32Add || ins.op == IrOp.RetN {
        rc_flush_all_and_clear(b.code, rc);
        if pc < pc_offsets.len { pc_offsets[pc] = b.code.len as! u32; }
        jit_emit_return(b, cur_pc, ins);
    } else if jit_emit_branch_op(b, rc, pc_offsets, lp, mod, cur_pc, ins, cur_is_leader, next_is_leader) {
    } else if jit_emit_misc_op(b, rc, mod, cur_pc, ins) {
    } else if jit_emit_mem_op(b, rc, cur_pc, ins) {
    } else if jit_emit_i32_op(b, rc, cur_pc, ins) {
    } else if jit_emit_i64_op(b, rc, mod, cur_pc, ins) {
    } else if jit_emit_float_and_conv(b, rc, ins) {
    } else {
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
    mod:        const Module&,
    lbits:      const u64[:],
) {
    jit_emit_loop_preheader(b.code, rc, lp);
    let g_fixups = jit_emit_hoist_guard(b.code, rc, lp);
    lp.hot_off = b.code.len;
    rc.mchk_hoist_vreg = lp.hoist_idx;

    let head = lp.head_pc;
    let tail = lp.tail_pc;
    let ir_end = tail + 1;
    guard head >= 0 && head < ir_end && ir_end <= mod.ir.len else { return; }
    let body = mod.ir[head..ir_end];
    for &ins, off in body {
        let p = head + off;
        if off > 0 { pc_offsets.push(b.code.len as! u32); }
        let is_l = off == 0;
        let next_l = jit_is_leader(lbits, p + 1);
        let _ = jit_emit_ir_instr(b, rc, pc_offsets, lp, mod, lbits, p, ins, is_l, next_l);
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
        let _ = jit_emit_ir_instr(b, rc, pc_offsets, lp, mod, lbits, p, ins, is_l, next_l);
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
    var leader_bits = default<u64[128]>();
    let lbits = leader_bits[..];
    jit_build_leader_bits(mod, lbits);

    var b = JitBuilder { .. };
    jit_emit_prologue(b, is_sysv);

    var rc = RegCache { .. };
    rc_init(rc);
    var lp = JitLoopPlan { .. };
    var prev_was_cold = false;
    var skip_until_pc: i64 = -1;

    for &ins, pc in mod.ir {
        if pc <= skip_until_pc { continue; }
        let cur_is_leader = jit_is_leader(lbits, pc) || prev_was_cold;
        prev_was_cold = false;
        let next_is_leader = jit_is_leader(lbits, pc + 1);
        if cur_is_leader {
            rc_flush_all_and_clear(b.code, rc);
            lp = if b.loop_bails.len + 2 <= b.loop_bails.cap {
                jit_try_plan_inner_loop(mod, lbits, pc)
            } else {
                JitLoopPlan { .. }
            };
        }
        jit.pc_offsets.push(b.code.len as! u32);
        if cur_is_leader && lp.active {
            if lp.hoist_mem {
                skip_until_pc = lp.tail_pc;
                jit_emit_hoisted_loop(b, rc, jit.pc_offsets, lp, mod, lbits);
                continue;
            }
            jit_emit_loop_preheader(b.code, rc, lp);
        }
        prev_was_cold = jit_emit_ir_instr(b, rc, jit.pc_offsets, lp, mod, lbits, pc, ins, cur_is_leader, next_is_leader);

        if lp.active && pc >= lp.tail_pc {
            lp.active = false;
        }
    }

    // End-of-IR sentinel offset
    rc_flush_all_and_clear(b.code, rc);
    jit.pc_offsets.push(b.code.len as! u32);
    jit_emit_exit_now(b, mod.ir.len as! u32, JIT_TRAP_NONE, RUN_DONE);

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
            jit_emit_exit_now(b, bf.resume_pc, bf.trap, bf.status, bf.zero_fuel);
        }
    }

    // Emit out-of-line promoted loop fuel bailouts (and clean BrIf* back-edge resume trampolines)
    jit_emit_loop_bail_stubs(b, jit.pc_offsets);

    // Emit shared runtime stubs and exit epilogue, then patch all fixups
    let flush_off = jit_emit_flush_native_stub(b);
    let slow_r0_off, slow_r1_off, slow_r1_r0_off = jit_emit_slow_ret_stubs(b);
    let exit_off = jit_emit_epilogue(b, is_sysv);

    for &pf in b.pc_fixups {
        if pf.target_pc == JIT_FIXUP_EXIT {
            patch_rel32(b.code, pf.disp_off, exit_off);
        } else if pf.target_pc == JIT_FIXUP_FLUSH {
            patch_rel32(b.code, pf.disp_off, flush_off);
        } else if pf.target_pc == JIT_FIXUP_SLOW_RET0 {
            patch_rel32(b.code, pf.disp_off, slow_r0_off);
        } else if pf.target_pc == JIT_FIXUP_SLOW_RET1 {
            patch_rel32(b.code, pf.disp_off, slow_r1_off);
        } else if pf.target_pc == JIT_FIXUP_SLOW_RET1_R0 {
            patch_rel32(b.code, pf.disp_off, slow_r1_r0_off);
        } else {
            let tpc: i64 = pf.target_pc;
            guard tpc < jit.pc_offsets.len else {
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
                let prev = inst_memory_grow(inst, ev.grow_mem_idx, ev.grow_delta);
                let dst = ev.grow_dst;
                if dst >= 0 && dst < inst.regs.len {
                    inst.regs[dst] = prev as! u32;
                }
            },
        }
    }
    return finish_export_call(inst, mod, ft, 0);
}
