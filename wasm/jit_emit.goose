// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// x86-64 ABI prologue/epilogue, call/return, div/rem, bit-scan, and FP comparison helpers
// for gosling's strict W^X baseline JIT (`wasm/jit.goose`).
// Uses pinned registers:
//   rbx = GoslingJitCtx*
//   r12 = &regs[fp]  (current 256-slot frame)
//   r13 = mem_base
//   r14 = mem_len
//   r15 = fuel       (0x7FFFFFFFFFFFFFFF when fuel disabled)
//   rbp = csp        (current call stack depth)
namespace gosling;

import std;
import .types;
import .ir;
import .module;
import .state;
import .jit_x64;

// Byte offsets matching `GoslingJitCtx` in `shim/jit.c`.
const CTX_REGS:        i32 = 0;
const CTX_REGS_LIMIT:  i32 = 8;
const CTX_MEM:         i32 = 16;
const CTX_MEM_LEN:     i32 = 24;
const CTX_GLOBALS:     i32 = 32;
const CTX_GLOBALS_LEN: i32 = 40;
const CTX_CONSTS:      i32 = 48;
const CTX_FRAMES:      i32 = 56;
const CTX_FRAMES_LEN:  i32 = 64;
const CTX_BR_TARGETS:  i32 = 72;
const CTX_PC_TABLE:    i32 = 80;
const CTX_CODE_BASE:   i32 = 88;
const CTX_PC:          i32 = 96;
const CTX_FP:          i32 = 104;
const CTX_CSP:         i32 = 112;
const CTX_FUEL:        i32 = 120;
const CTX_FUEL_ON:     i32 = 128;
const CTX_OUT_TRAP:    i32 = 136;
const CTX_OUT_STATUS:  i32 = 144;

// Explicit trap codes exchanged with `shim/jit.c` (independent of Goose enum tags).
const JIT_TRAP_NONE:     u32 = 0;
const JIT_TRAP_UNREACH:  u32 = 1;
const JIT_TRAP_MEM_OOB:  u32 = 2;
const JIT_TRAP_DIV0:     u32 = 3;
const JIT_TRAP_OVF:      u32 = 4;
const JIT_TRAP_CALL_STK: u32 = 5;
const JIT_TRAP_VAL_STK:  u32 = 6;
const JIT_TRAP_FUEL:     u32 = 7;
const JIT_TRAP_GLOB:     u32 = 8;

const JIT_FIXUP_EXIT: u32 = 0xFFFFFFFF;

struct JitPcFixup {
    disp_off:  u32 = 0,
    target_pc: u32 = 0, // JIT_FIXUP_EXIT patches to shared exit epilogue
}

struct JitBailFixup {
    disp_off:  u32  = 0,
    resume_pc: u32  = 0,
    trap:      u32  = 0,
    status:    u8   = RUN_TRAP,
    zero_fuel: bool = false,
}

root struct JitBuilder {
    code:        u8[>..]           = [],
    pc_fixups:   JitPcFixup[>..]   = [],
    bail_fixups: JitBailFixup[>..] = [],
}

inline fn jit_reg_off(r: u8) -> i32 {
    return (r as i32) * 8;
}

inline fn jit_add_pc_fixup(b: JitBuilder&, disp_off: i64, target_pc: u32) {
    b.pc_fixups.push(JitPcFixup { disp_off: disp_off as! u32, target_pc: target_pc });
}

inline fn jit_add_bail(b: JitBuilder&, disp_off: i64, resume_pc: u32, trap: u32, status: u8, zero_fuel: bool = false) {
    b.bail_fixups.push(JitBailFixup {
        disp_off:  disp_off as! u32,
        resume_pc: resume_pc,
        trap:      trap,
        status:    status,
        zero_fuel: zero_fuel,
    });
}

inline fn jit_emit_exit_now(b: JitBuilder&, pc: u32, trap: u32, status: u8, zero_fuel: bool = false) {
    if zero_fuel {
        x64_mov_ri32(b.code, R15, 0);
    }
    x64_mov_ri32(b.code, RAX, pc);
    x64_mov_ri32(b.code, RCX, trap);
    x64_mov_ri32(b.code, RDX, status);
    let d = x64_jmp_rel32(b.code);
    jit_add_pc_fixup(b, d, JIT_FIXUP_EXIT);
}

inline fn jit_emit_fuel_check(b: JitBuilder&, cost: u8, resume_pc: u32) {
    let c: i32 = cost;
    x64_alu_ri(b.code, true, 5, R15, c); // sub r15, cost
    let d = x64_jcc_rel32(b.code, CC_B);
    jit_add_bail(b, d, resume_pc, JIT_TRAP_FUEL, RUN_TRAP, true);
}

inline fn jit_emit_fuel_jump(b: JitBuilder&, cost: u8, resume_pc: u32, target_pc: u32) {
    jit_emit_fuel_check(b, cost, resume_pc);
    let d = x64_jmp_rel32(b.code);
    jit_add_pc_fixup(b, d, target_pc);
}

// Emits `if !(cond) skip; fuel_check; jmp target_pc; skip:` using `inv_cc`.
inline fn jit_emit_cond_fuel_branch(b: JitBuilder&, inv_cc: u8, cost: u8, resume_pc: u32, target_pc: u32) {
    let skip = x64_jcc_rel32(b.code, inv_cc);
    jit_emit_fuel_jump(b, cost, resume_pc, target_pc);
    patch_rel32(b.code, skip, b.code.len);
}

// Loads `consts[idx]` into `dst` (64-bit) via `[rbx + CTX_CONSTS]`.
inline fn jit_load_const64(c: u8[>..]&, dst: u8, idx: u32) {
    x64_load_disp(c, true, R10, RBX, CTX_CONSTS);
    x64_load_disp(c, true, dst, R10, (idx as! i32) * 8);
}

// Loads `consts[idx]` into `xmm` (f64).
inline fn jit_load_const_f64(c: u8[>..]&, xmm: u8, idx: u32) {
    x64_load_disp(c, true, R10, RBX, CTX_CONSTS);
    x64_xmm_load_disp(c, true, xmm, R10, (idx as! i32) * 8);
}

// Emits `r12` + `r13..r15` + `rbp` common entry prologue at offset 0.
fn jit_emit_prologue(b: JitBuilder&, is_sysv: bool) {
    let c .= b.code;
    x64_push(c, RBX);
    x64_push(c, RBP);
    x64_push(c, R12);
    x64_push(c, R13);
    x64_push(c, R14);
    x64_push(c, R15);
    x64_alu_ri(c, true, 5, RSP, 8); // sub rsp, 8 (16-byte stack alignment)

    x64_mov_rr(c, true, RBX, if is_sysv { RDI } else { RCX });
    x64_load_disp(c, true, R12, RBX, CTX_REGS);
    x64_load_disp(c, true, RAX, RBX, CTX_FP);
    x64_shift_imm(c, true, 4, RAX, 3); // shl rax, 3
    x64_alu_rr(c, true, 0x01, R12, RAX); // r12 = &regs[fp]
    x64_load_disp(c, true, R13, RBX, CTX_MEM);
    x64_load_disp(c, true, R14, RBX, CTX_MEM_LEN);
    x64_load_disp(c, true, RBP, RBX, CTX_CSP);

    // Load fuel, or 0x7FFFFFFFFFFFFFFF when fuel_on == 0
    x64_load_disp(c, true, R15, RBX, CTX_FUEL);
    x64_load_disp(c, true, RAX, RBX, CTX_FUEL_ON);
    x64_test_rr(c, true, RAX, RAX);
    let fuel_ok = x64_jcc_rel32(c, CC_NE);
    x64_mov_ri64(c, R15, 0x7FFFFFFFFFFFFFFF);
    patch_rel32(c, fuel_ok, c.len);

    // Jump to pc_table[ctx.pc] + code_base
    x64_load_disp(c, true, RAX, RBX, CTX_PC);
    x64_load_disp(c, true, RDX, RBX, CTX_PC_TABLE);
    x64_load_sib(c, false, RAX, RDX, RAX, 2); // mov eax, [rdx + rax*4]
    x64_load_disp(c, true, RDX, RBX, CTX_CODE_BASE);
    x64_alu_rr(c, true, 0x01, RAX, RDX);
    x64_jmp_reg(c, RAX);
}

// Emits common exit epilogue (expects `rax=pc`, `rcx=trap`, `rdx=status`).
fn jit_emit_epilogue(b: JitBuilder&) -> i64 {
    let c .= b.code;
    let exit_off = c.len;
    x64_store_disp(c, true, RBX, CTX_PC, RAX);
    x64_store_disp(c, true, RBX, CTX_OUT_TRAP, RCX);
    x64_store_disp(c, true, RBX, CTX_OUT_STATUS, RDX);
    x64_store_disp(c, true, RBX, CTX_CSP, RBP);

    // fp = (r12 - ctx.regs) >> 3
    x64_mov_rr(c, true, RAX, R12);
    x64_load_disp(c, true, RDX, RBX, CTX_REGS);
    x64_alu_rr(c, true, 0x29, RAX, RDX);
    x64_shift_imm(c, true, 5, RAX, 3);
    x64_store_disp(c, true, RBX, CTX_FP, RAX);

    // Save fuel only when fuel_on != 0
    x64_load_disp(c, true, RAX, RBX, CTX_FUEL_ON);
    x64_test_rr(c, true, RAX, RAX);
    let skip_f = x64_jcc_rel32(c, CC_E);
    x64_store_disp(c, true, RBX, CTX_FUEL, R15);
    patch_rel32(c, skip_f, c.len);

    x64_alu_ri(c, true, 0, RSP, 8); // add rsp, 8
    x64_pop(c, R15);
    x64_pop(c, R14);
    x64_pop(c, R13);
    x64_pop(c, R12);
    x64_pop(c, RBP);
    x64_pop(c, RBX);
    x64_ret(c);
    return exit_off;
}

// Emits `dst = &frames[rbp]` (`sizeof(FastCallFrame) == 12`).
inline fn jit_emit_frame_ptr(c: u8[>..]&, dst: u8) {
    x64_lea_sib(c, dst, RBP, RBP, 1); // dst = rbp * 3
    x64_shift_imm(c, true, 4, dst, 2); // dst = rbp * 12
    x64_load_disp(c, true, R10, RBX, CTX_FRAMES);
    x64_alu_rr(c, true, 0x01, dst, R10);
}

// Emits indirect jump to `pc_table[eax] + code_base` (clobbers `rax`, `rdx`).
inline fn jit_emit_jmp_pc_eax(c: u8[>..]&) {
    x64_load_disp(c, true, RDX, RBX, CTX_PC_TABLE);
    x64_load_sib(c, false, RAX, RDX, RAX, 2);
    x64_load_disp(c, true, RDX, RBX, CTX_CODE_BASE);
    x64_alu_rr(c, true, 0x01, RAX, RDX);
    x64_jmp_reg(c, RAX);
}

// Emits a `rcx`-element 8-byte copy loop from `[rsi]` to `[rdi]`.
fn jit_emit_copy_qwords(c: u8[>..]&) {
    let lp = c.len;
    x64_test_rr(c, false, RCX, RCX);
    let done = x64_jcc_rel32(c, CC_E);
    x64_load_disp(c, true, RAX, RSI, 0);
    x64_store_disp(c, true, RDI, 0, RAX);
    x64_alu_ri(c, true, 0, RSI, 8);
    x64_alu_ri(c, true, 0, RDI, 8);
    x64_alu_ri(c, false, 5, RCX, 1);
    let back = x64_jmp_rel32(c);
    patch_rel32(c, back, lp);
    patch_rel32(c, done, c.len);
}

fn jit_emit_call_internal(b: JitBuilder&, mod: const Module&, cur_pc: u32, ins: IrInstr) {
    let ci: i64 = ins.imm;
    guard ci < mod.funcs.len else {
        jit_emit_exit_now(b, cur_pc, JIT_TRAP_NONE, RUN_COLD);
        return;
    }
    let c .= b.code;
    jit_emit_fuel_check(b, ins.r1, cur_pc);

    // Check csp < frames_len
    x64_cmp_rm_disp(c, true, RBP, RBX, CTX_FRAMES_LEN);
    let oob_csp = x64_jcc_rel32(c, CC_AE);
    jit_add_bail(b, oob_csp, cur_pc + 1, JIT_TRAP_CALL_STK, RUN_TRAP);

    // new_fregs = r12 + ins.r0 * 8; check <= regs_limit
    x64_lea_disp(c, R8, R12, jit_reg_off(ins.r0));
    x64_cmp_rm_disp(c, true, R8, RBX, CTX_REGS_LIMIT);
    let need_grow = x64_jcc_rel32(c, CC_A);
    jit_add_bail(b, need_grow, cur_pc, JIT_TRAP_NONE, RUN_GROW_REGS);

    // Save FastCallFrame { return_pc: cur_pc + 1, prev_fp, ret_slot: ins.r0 }
    jit_emit_frame_ptr(c, R9);
    x64_store_imm_disp(c, false, R9, 0, (cur_pc + 1) as! i32);
    x64_mov_rr(c, true, RAX, R12);
    x64_load_disp(c, true, R10, RBX, CTX_REGS);
    x64_alu_rr(c, true, 0x29, RAX, R10);
    x64_shift_imm(c, true, 5, RAX, 3);
    x64_store_disp(c, false, R9, 4, RAX);
    x64_mov_ri32(c, RAX, ins.r0);
    x64_store8_disp(c, R9, 8, RAX);

    // csp += 1; fregs = new_fregs
    x64_alu_ri(c, true, 0, RBP, 1);
    x64_mov_rr(c, true, R12, R8);

    let callee = mod.funcs[ci];
    if callee.non_param_locals > 0 {
        if callee.has_ref_locals {
            jit_emit_exit_now(b, callee.ir_start, JIT_TRAP_NONE, RUN_INIT_REF_LOCALS);
            return;
        }
        let l_base: i64 = callee.param_count;
        let l_cnt:  i64 = callee.non_param_locals;
        if l_cnt <= 8 {
            for k in l_cnt {
                x64_store_imm_disp(c, true, R12, ((l_base + k) as! i32) * 8, 0);
            }
        } else {
            x64_lea_disp(c, RDI, R12, (l_base as! i32) * 8);
            x64_mov_ri32(c, RCX, l_cnt as! u32);
            x64_mov_ri32(c, RAX, 0);
            let zloop = c.len;
            x64_store_disp(c, true, RDI, 0, RAX);
            x64_alu_ri(c, true, 0, RDI, 8);
            x64_alu_ri(c, false, 5, RCX, 1);
            let back = x64_jcc_rel32(c, CC_NE);
            patch_rel32(c, back, zloop);
        }
    }
    let j = x64_jmp_rel32(c);
    jit_add_pc_fixup(b, j, callee.ir_start);
}

// Emits `Ret0`, `Ret1`, `RetI32Add`, or `RetN`.
fn jit_emit_return(b: JitBuilder&, cur_pc: u32, ins: IrInstr) {
    let c .= b.code;
    jit_emit_fuel_check(b, ins.r2, cur_pc);

    if ins.op == IrOp.Ret0 {
        x64_test_rr(c, true, RBP, RBP);
        let done_j = x64_jcc_rel32(c, CC_LE);
        jit_add_bail(b, done_j, cur_pc + 1, JIT_TRAP_NONE, RUN_DONE);

        x64_alu_ri(c, true, 5, RBP, 1);
        jit_emit_frame_ptr(c, R9);
        x64_load_disp(c, false, RCX, R9, 4); // prev_fp
        x64_load_disp(c, true, R12, RBX, CTX_REGS);
        x64_lea_sib(c, R12, R12, RCX, 3);
        x64_load_disp(c, false, RAX, R9, 0); // return_pc
        jit_emit_jmp_pc_eax(c);
        return;
    }

    if ins.op == IrOp.Ret1 || ins.op == IrOp.RetI32Add {
        if ins.op == IrOp.Ret1 {
            x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
        } else {
            x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
            x64_load_disp(c, false, RCX, R12, jit_reg_off(ins.r1));
            x64_alu_rr(c, false, 0x01, RAX, RCX);
        }
        x64_test_rr(c, true, RBP, RBP);
        let not_root = x64_jcc_rel32(c, CC_G);
        x64_store_disp(c, true, R12, 0, RAX);
        jit_emit_exit_now(b, cur_pc + 1, JIT_TRAP_NONE, RUN_DONE);

        patch_rel32(c, not_root, c.len);
        x64_alu_ri(c, true, 5, RBP, 1);
        jit_emit_frame_ptr(c, R9);
        x64_load_disp(c, false, RCX, R9, 4); // prev_fp
        x64_load_disp(c, true, R12, RBX, CTX_REGS);
        x64_lea_sib(c, R12, R12, RCX, 3);
        x64_load8u_disp(c, RDX, R9, 8); // ret_slot
        x64_store_sib(c, true, R12, RDX, 3, RAX);
        x64_load_disp(c, false, RAX, R9, 0); // return_pc
        jit_emit_jmp_pc_eax(c);
        return;
    }

    // RetN: copy `ins.r0` values from `r12 + ins.r1*8` to root `regs[0..]` or `prev_fregs[ret_slot..]`
    x64_lea_disp(c, RSI, R12, jit_reg_off(ins.r1));
    x64_mov_ri32(c, RCX, ins.r0);
    x64_test_rr(c, true, RBP, RBP);
    let not_root = x64_jcc_rel32(c, CC_G);
    x64_load_disp(c, true, RDI, RBX, CTX_REGS);
    jit_emit_copy_qwords(c);
    jit_emit_exit_now(b, cur_pc + 1, JIT_TRAP_NONE, RUN_DONE);

    patch_rel32(c, not_root, c.len);
    x64_alu_ri(c, true, 5, RBP, 1);
    jit_emit_frame_ptr(c, R9);
    x64_load_disp(c, false, RDX, R9, 4); // prev_fp
    x64_load_disp(c, true, R12, RBX, CTX_REGS);
    x64_lea_sib(c, R12, R12, RDX, 3);
    x64_load8u_disp(c, RDX, R9, 8); // ret_slot
    x64_lea_sib(c, RDI, R12, RDX, 3);
    jit_emit_copy_qwords(c);
    x64_load_disp(c, false, RAX, R9, 0); // return_pc
    jit_emit_jmp_pc_eax(c);
}

// Emits signed/unsigned division or remainder for 32-bit (`w=false`) or 64-bit (`w=true`).
fn jit_emit_div_rem(b: JitBuilder&, cur_pc: u32, ins: IrInstr, w: bool, signed_op: bool, is_rem: bool) {
    let c .= b.code;
    x64_load_disp(c, w, RAX, R12, jit_reg_off(ins.r1));
    x64_load_disp(c, w, RCX, R12, jit_reg_off(ins.r2));
    x64_test_rr(c, w, RCX, RCX);
    let div0 = x64_jcc_rel32(c, CC_E);
    jit_add_bail(b, div0, cur_pc + 1, JIT_TRAP_DIV0, RUN_TRAP);

    if signed_op {
        x64_alu_ri(c, w, 7, RCX, -1); // cmp rcx, -1
        let not_m1 = x64_jcc_rel32(c, CC_NE);
        if w {
            x64_mov_ri64(c, R8, 0x8000000000000000);
            x64_alu_rr(c, true, 0x39, RAX, R8);
        } else {
            x64_alu_ri(c, false, 7, RAX, -2147483647 - 1);
        }
        if is_rem {
            let not_min = x64_jcc_rel32(c, CC_NE);
            x64_store_imm_disp(c, true, R12, jit_reg_off(ins.r0), 0);
            let done_j = x64_jmp_rel32(c);
            patch_rel32(c, not_m1, c.len);
            patch_rel32(c, not_min, c.len);
            x64_cdq(c, w);
            x64_div_r(c, w, true, RCX);
            if !w { x64_mov_rr(c, false, RDX, RDX); }
            x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RDX);
            patch_rel32(c, done_j, c.len);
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
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), res_r);
}

// Emits baseline x86-64 `clz` / `ctz` using `bsr`/`bsf` (no BMI/LZCNT dependency).
fn jit_emit_bit_scan(c: u8[>..]&, ins: IrInstr, w: bool, is_clz: bool) {
    let bits: u32 = if w { 64 } else { 32 };
    x64_load_disp(c, w, RAX, R12, jit_reg_off(ins.r1));
    x64_test_rr(c, w, RAX, RAX);
    let nz = x64_jcc_rel32(c, CC_NE);
    x64_mov_ri32(c, RAX, bits);
    let done = x64_jmp_rel32(c);
    patch_rel32(c, nz, c.len);
    if is_clz {
        x64_bsr(c, w, RAX, RAX);
        x64_alu_ri(c, false, 6, RAX, (bits - 1) as! i32); // xor eax, bits-1
    } else {
        x64_bsf(c, w, RAX, RAX);
    }
    patch_rel32(c, done, c.len);
    x64_store_disp(c, true, R12, jit_reg_off(ins.r0), RAX);
}

// Emits IEEE-754 `f32`/`f64` comparison (`FCMP_*`) with exact NaN handling into `fregs[dst]`.
fn jit_emit_fp_cmp(c: u8[>..]&, is_f64: bool, fc: u32, dst: u8) {
    // Assumes lhs in xmm0, rhs in xmm1.
    match fc {
        FCMP_EQ => {
            x64_ucomi(c, is_f64, 0, 1);
            x64_setcc(c, CC_NP, RAX);
            x64_setcc(c, CC_E, RCX);
            x64_alu_rr(c, false, 0x21, RAX, RCX);
        },
        FCMP_NE => {
            x64_ucomi(c, is_f64, 0, 1);
            x64_setcc(c, CC_P, RAX);
            x64_setcc(c, CC_NE, RCX);
            x64_alu_rr(c, false, 0x09, RAX, RCX);
        },
        FCMP_LT => { x64_ucomi(c, is_f64, 1, 0); x64_setcc(c, CC_A, RAX); },
        FCMP_GT => { x64_ucomi(c, is_f64, 0, 1); x64_setcc(c, CC_A, RAX); },
        FCMP_LE => { x64_ucomi(c, is_f64, 1, 0); x64_setcc(c, CC_AE, RAX); },
        _ => { x64_ucomi(c, is_f64, 0, 1); x64_setcc(c, CC_AE, RAX); },
    }
    x64_movzx_r_r8(c, RAX, RAX);
    x64_store_disp(c, true, R12, jit_reg_off(dst), RAX);
}
