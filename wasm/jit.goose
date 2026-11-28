// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Baseline x86-64 JIT compiler and Sans-IO execution bridge for gosling.
// Lowers validated 8-byte register IR (`Module.ir`) into strict W^X RX native code
// while falling back to `step_exec()` for cold/host/SIMD/bulk instructions.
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
import .jit_emit;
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

// Compiles a validated `Module`'s register IR into a strict W^X RX x86-64 code buffer.
// Returns `false` if the host is not x86-64, `mod` is unvalidated, or allocation fails.
fn jit_compile_module(jit: JitModule&, mod: const Module&) -> bool {
    jit_free(jit);
    guard mod.validated && native_jit_is_supported() != 0 else { return false; }

    var b = JitBuilder { .. };
    jit_emit_prologue(b, native_jit_abi() != 0);

    for &ins, pc in mod.ir {
        jit.pc_offsets.push(b.code.len as! u32);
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
    jit.pc_offsets.push(b.code.len as! u32);
    jit_emit_exit_now(b, mod.ir.len as! u32, JIT_TRAP_NONE, RUN_DONE);

    // Emit out-of-line cold bailout stubs (keeps hot L1i code dense)
    for &bf in b.bail_fixups {
        patch_rel32(b.code, bf.disp_off, b.code.len);
        jit_emit_exit_now(b, bf.resume_pc, bf.trap, bf.status, bf.zero_fuel);
    }

    // Emit shared exit epilogue and patch all exit & branch fixups
    let exit_off = jit_emit_epilogue(b);
    for &pf in b.pc_fixups {
        if pf.target_pc == JIT_FIXUP_EXIT {
            patch_rel32(b.code, pf.disp_off, exit_off);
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
                let prev = memory_grow(inst.mem, ev.grow_delta);
                let dst = ev.grow_dst;
                if dst >= 0 && dst < inst.regs.len {
                    inst.regs[dst] = prev as! u32;
                }
            },
        }
    }
    return finish_export_call(inst, mod, ft, 0);
}
