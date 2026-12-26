// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// x86-64 ABI prologue/epilogue, native RSB call/return fast path with combined `fast_csp_limit`,
// and shared runtime stubs for gosling's strict W^X JIT (`wasm/jit.goose`).
// Pinned runtime registers:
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
const CTX_SAVED_RSP:   i32 = 152;
const CTX_CSP_LIMIT:   i32 = 160; // min(frames_len, base_csp + 512) -> single-cmp call guard!
const CTX_V128_HI:     i32 = 168;
const CTX_V128_HI_LEN: i32 = 176;

// Cap native host stack recursion at 512 frames (8 KiB); deeper calls flush lazily to ctx.frames.
const JIT_MAX_NATIVE_DEPTH: i32 = 512;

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

// Host x86-64 ISA feature bits returned by `gosling_jit_cpu_features()`.
const CPU_FEAT_SSE41:  i32 = 1;
const CPU_FEAT_POPCNT: i32 = 2;
const CPU_FEAT_AVX:    i32 = 4;
const CPU_FEAT_SSSE3:  i32 = 8;

// Sentinel fixup targets patched to shared out-of-line runtime stubs.
const JIT_FIXUP_EXIT:      u32 = 0xFFFFFFFF;
const JIT_FIXUP_FLUSH:     u32 = 0xFFFFFFFE;
const JIT_FIXUP_SLOW_RET0: u32 = 0xFFFFFFFD;
const JIT_FIXUP_SLOW_RET1: u32 = 0xFFFFFFFC;
const JIT_BAIL_CSP_CHECK:  u8  = 0xFF; // out-of-line CallInternal csp-limit/flush check

struct JitPcFixup {
    disp_off:  u32 = 0,
    target_pc: u32 = 0, // PC index or JIT_FIXUP_* shared stub sentinel
}

struct JitBailFixup {
    disp_off:     u32 = 0,
    resume_pc:    u32 = 0,
    resume_off:   u32 = 0, // non-zero only for JIT_BAIL_CSP_CHECK return offset
    trap:         u32 = 0,
    status:       u8  = RUN_TRAP,
    restore_fuel: u8  = 0,
}

// Out-of-line fuel bailout or mid-loop exit stub for a promoted inner loop.
struct JitLoopBail {
    disp_off:      u32   = 0,
    resume_pc:     u32   = 0,
    target_pc:     u32   = 0,
    cost:          u8    = 0,
    need_res:      bool  = false, // true when resume_pc == B (BrIf*), false when resume_pc == L
    is_exit:       bool  = false, // true for out-of-line mid-loop exit (flush dirty regs + fuel jump)
    g_cnt:         u8    = 0,
    x_cnt:         u8    = 0,
    x_is_f64_mask: u8    = 0,
    g_vreg:        u8[6] = [0, 0, 0, 0, 0, 0],
    g_slot:        u8[6] = [0, 0, 0, 0, 0, 0],
    x_vreg:        u8[8] = [0, 0, 0, 0, 0, 0, 0, 0],
    x_slot:        u8[8] = [0, 0, 0, 0, 0, 0, 0, 0],
}

// Read-only slice view of `Module` passed as a single pointer (avoids 42-arg `root struct` ABI).
struct JitModView {
    const64:      const u64[:],
    br_tables:    const BrTableDesc[:],
    br_targets:   const u32[:],
    funcs:        const FunctionBody[:],
    exn_handlers: const ExnHandler[:],
}

root struct JitBuilder {
    cpu_feats:   i32               = 0,
    code:        u8[>..]           = [],
    pc_fixups:   JitPcFixup[>..]   = [],
    bail_fixups: JitBailFixup[>..] = [],
    loop_bails:  JitLoopBail[..64] = [],
}

inline fn jit_reg_off(r: u8) -> i32 {
    return (r as i32) * 8;
}

inline fn jit_add_pc_fixup(b: JitBuilder&, disp_off: i64, target_pc: u32) {
    b.pc_fixups.push(JitPcFixup { disp_off: disp_off as! u32, target_pc: target_pc });
}

inline fn jit_add_bail(
    b:            JitBuilder&,
    disp_off:     i64,
    resume_pc:    u32,
    trap:         u32,
    status:       u8,
    restore_fuel: u8 = 0,
) {
    b.bail_fixups.push(JitBailFixup {
        disp_off:     disp_off as! u32,
        resume_pc:    resume_pc,
        trap:         trap,
        status:       status,
        restore_fuel: restore_fuel,
        ..
    });
}

inline fn jit_emit_exit_now(b: JitBuilder&, pc: u32, trap: u32, status: u8, restore_fuel: u8 = 0) {
    if restore_fuel > 0 { x64_alu_ri(b.code, true, 0, R15, restore_fuel); }
    x64_mov_ri32(b.code, RAX, pc);
    x64_mov_ri32(b.code, RCX, trap);
    x64_mov_ri32(b.code, RDX, status);
    let d = x64_jmp_rel32(b.code);
    jit_add_pc_fixup(b, d, JIT_FIXUP_EXIT);
}

inline fn jit_emit_fuel_check(b: JitBuilder&, cost: u8, resume_pc: u32) {
    if cost == 0 { return; }
    let c: i32 = cost;
    x64_alu_ri(b.code, true, 5, R15, c);
    let d = x64_jcc_rel32(b.code, CC_B);
    jit_add_bail(b, d, resume_pc, JIT_TRAP_FUEL, RUN_TRAP, cost);
}

inline fn jit_emit_fuel_jump(b: JitBuilder&, cost: u8, resume_pc: u32, target_pc: u32) {
    jit_emit_fuel_check(b, cost, resume_pc);
    let d = x64_jmp_rel32(b.code);
    jit_add_pc_fixup(b, d, target_pc);
}

inline fn jit_load_const64(c: u8[>..]&, dst: u8, idx: u32) {
    x64_load_disp(c, true, RDX, RBX, CTX_CONSTS);
    x64_load_disp(c, true, dst, RDX, (idx as! i32) * 8);
}

inline fn jit_load_const_f64(c: u8[>..]&, xmm: u8, idx: u32) {
    x64_load_disp(c, true, RDX, RBX, CTX_CONSTS);
    x64_xmm_load_disp(c, true, xmm, RDX, (idx as! i32) * 8);
}

// Updates `[rbx + CTX_CSP_LIMIT] = min(ctx.frames_len, rbp + 512)`. Clobbers `rax`, `rdx`.
inline fn jit_emit_update_fast_csp_limit(c: u8[>..]&) {
    x64_lea_disp(c, RAX, RBP, JIT_MAX_NATIVE_DEPTH);
    x64_load_disp(c, true, RDX, RBX, CTX_FRAMES_LEN);
    x64_alu_rr(c, true, 0x39, RDX, RAX);
    x64_cmovcc(c, true, CC_B, RAX, RDX);
    x64_store_disp(c, true, RBX, CTX_CSP_LIMIT, RAX);
}

// Emits ABI-compliant entry prologue at offset 0 (saves Win64 RSI/RDI/XMM6..XMM9, pushes sentinel ret1).
fn jit_emit_prologue(b: JitBuilder&, is_sysv: bool, uses_v128: bool = false) {
    let c .= b.code;
    x64_push(c, RBX);
    x64_push(c, RBP);
    if !is_sysv {
        x64_push(c, RSI);
        x64_push(c, RDI);
    }
    x64_push(c, R12);
    x64_push(c, R13);
    x64_push(c, R14);
    x64_push(c, R15);
    if !is_sysv {
        x64_alu_ri(c, true, 5, RSP, 64);
        x64_movdqu_store_disp(c, RSP, 0, 6);
        x64_movdqu_store_disp(c, RSP, 16, 7);
        x64_movdqu_store_disp(c, RSP, 32, 8);
        x64_movdqu_store_disp(c, RSP, 48, 9);
    }
    if (b.cpu_feats & CPU_FEAT_AVX) != 0 {
        x64_vzeroupper(c);
    }

    // Push sentinel return address for branch-free `Ret1`/`RetI32Add` fast path (`rsp % 16 == 0`).
    let sent_d = x64_lea_rip_rel32(c, RAX);
    jit_add_pc_fixup(b, sent_d, JIT_FIXUP_SLOW_RET1);
    x64_push(c, RAX);

    x64_mov_rr(c, true, RBX, if is_sysv { RDI } else { RCX });
    x64_store_disp(c, true, RBX, CTX_SAVED_RSP, RSP);

    x64_load_disp(c, true, R12, RBX, CTX_REGS);
    x64_load_disp(c, true, RAX, RBX, CTX_FP);
    x64_shift_imm(c, true, 4, RAX, 3);
    x64_alu_rr(c, true, 0x01, R12, RAX);
    x64_load_disp(c, true, R13, RBX, CTX_MEM);
    x64_load_disp(c, true, R14, RBX, CTX_MEM_LEN);
    x64_load_disp(c, true, RBP, RBX, CTX_CSP);
    jit_emit_update_fast_csp_limit(c);

    x64_load_disp(c, true, R15, RBX, CTX_FUEL);
    x64_load_disp(c, true, RAX, RBX, CTX_FUEL_ON);
    x64_test_rr(c, true, RAX, RAX);
    let fuel_ok = x64_jcc_rel32(c, CC_NE);
    x64_mov_ri64(c, R15, 0x7FFFFFFFFFFFFFFF);
    patch_rel32(c, fuel_ok, c.len);

    if uses_v128 {
        x64_load_disp(c, true, RAX, RBX, CTX_V128_HI);
        x64_test_rr(c, true, RAX, RAX);
        let hi_ok = x64_jcc_rel32(c, CC_NE);
        x64_load_disp(c, true, RAX, RBX, CTX_PC);
        x64_mov_ri32(c, RCX, JIT_TRAP_NONE);
        x64_mov_ri32(c, RDX, RUN_COLD);
        let bail_d = x64_jmp_rel32(c);
        jit_add_pc_fixup(b, bail_d, JIT_FIXUP_EXIT);
        patch_rel32(c, hi_ok, c.len);
    }

    x64_load_disp(c, true, RAX, RBX, CTX_PC);
    x64_load_disp(c, true, RDX, RBX, CTX_PC_TABLE);
    x64_load_sib(c, false, RAX, RDX, RAX, 2);
    x64_load_disp(c, true, RDX, RBX, CTX_CODE_BASE);
    x64_alu_rr(c, true, 0x01, RAX, RDX);
    x64_jmp_reg(c, RAX);
}

// Shared out-of-line helper: materializes native frames `[rsp..saved_rsp]` into `ctx.frames`,
// resets `rsp = saved_rsp`, and refreshes `CTX_CSP_LIMIT`. Preserves `rbx, rbp, r8, r12..r15`.
fn jit_emit_flush_native_stub(b: JitBuilder&) -> i64 {
    let c .= b.code;
    let stub_off = c.len;
    x64_pop(c, RDI);
    x64_load_disp(c, true, RSI, RBX, CTX_SAVED_RSP);
    x64_alu_rr(c, true, 0x39, RSP, RSI);
    let already_empty = x64_jcc_rel32(c, CC_AE);

    x64_load_disp(c, true, R9, RBX, CTX_FRAMES);
    x64_mov_rr(c, true, R10, R12);
    x64_load_disp(c, true, RDX, RBX, CTX_REGS);
    x64_alu_rr(c, true, 0x29, R10, RDX);
    x64_shift_imm(c, true, 5, R10, 3);
    x64_mov_rr(c, true, R11, RBP);

    let loop_off = c.len;
    x64_alu_ri(c, true, 5, R11, 1);
    x64_load_disp(c, false, RAX, RSP, 8);
    x64_mov_rr(c, false, RCX, RAX);
    x64_alu_ri(c, false, 4, RCX, 0x00FFFFFF);
    x64_shift_imm(c, false, 5, RAX, 24);
    x64_alu_rr(c, true, 0x29, R10, RAX);

    x64_lea_sib(c, RDX, R11, R11, 1);
    x64_shift_imm(c, true, 4, RDX, 2);
    x64_alu_rr(c, true, 0x01, RDX, R9);
    x64_store_disp(c, false, RDX, 0, RCX);
    x64_store_disp(c, false, RDX, 4, R10);
    x64_store8_disp(c, RDX, 8, RAX);

    x64_alu_ri(c, true, 0, RSP, 16);
    x64_alu_rr(c, true, 0x39, RSP, RSI);
    let back = x64_jcc_rel32(c, CC_B);
    patch_rel32(c, back, loop_off);

    patch_rel32(c, already_empty, c.len);
    jit_emit_update_fast_csp_limit(c);
    x64_jmp_reg(c, RDI);
    return stub_off;
}

// Emits common exit epilogue (expects `rax=pc`, `rcx=trap`, `rdx=status`).
fn jit_emit_epilogue(b: JitBuilder&, is_sysv: bool) -> i64 {
    let c .= b.code;
    let exit_off = c.len;
    x64_store_disp(c, true, RBX, CTX_PC, RAX);
    x64_store_disp(c, true, RBX, CTX_OUT_TRAP, RCX);
    x64_store_disp(c, true, RBX, CTX_OUT_STATUS, RDX);
    x64_store_disp(c, true, RBX, CTX_CSP, RBP);

    x64_mov_rr(c, true, RAX, R12);
    x64_load_disp(c, true, RDX, RBX, CTX_REGS);
    x64_alu_rr(c, true, 0x29, RAX, RDX);
    x64_shift_imm(c, true, 5, RAX, 3);
    x64_store_disp(c, true, RBX, CTX_FP, RAX);

    x64_load_disp(c, true, RAX, RBX, CTX_FUEL_ON);
    x64_test_rr(c, true, RAX, RAX);
    let skip_f = x64_jcc_rel8(c, CC_E);
    x64_store_disp(c, true, RBX, CTX_FUEL, R15);
    patch_rel8(c, skip_f, c.len);

    x64_cmp_rm_disp(c, true, RSP, RBX, CTX_SAVED_RSP);
    let skip_fl = x64_jcc_rel8(c, CC_E);
    let fl_call = x64_call_rel32(c);
    jit_add_pc_fixup(b, fl_call, JIT_FIXUP_FLUSH);
    patch_rel8(c, skip_fl, c.len);

    if (b.cpu_feats & CPU_FEAT_AVX) != 0 {
        x64_vzeroupper(c);
    }
    x64_alu_ri(c, true, 0, RSP, 8); // pop sentinel return address
    if !is_sysv {
        x64_movdqu_load_disp(c, 6, RSP, 0);
        x64_movdqu_load_disp(c, 7, RSP, 16);
        x64_movdqu_load_disp(c, 8, RSP, 32);
        x64_movdqu_load_disp(c, 9, RSP, 48);
        x64_alu_ri(c, true, 0, RSP, 64);
    }
    x64_pop(c, R15);
    x64_pop(c, R14);
    x64_pop(c, R13);
    x64_pop(c, R12);
    if !is_sysv {
        x64_pop(c, RDI);
        x64_pop(c, RSI);
    }
    x64_pop(c, RBP);
    x64_pop(c, RBX);
    x64_ret(c);
    return exit_off;
}

inline fn jit_emit_frame_ptr(c: u8[>..]&, dst: u8) {
    x64_lea_sib(c, dst, RBP, RBP, 1);
    x64_shift_imm(c, true, 4, dst, 2);
    x64_load_disp(c, true, RDX, RBX, CTX_FRAMES);
    x64_alu_rr(c, true, 0x01, dst, RDX);
}

inline fn jit_emit_jmp_pc_eax(c: u8[>..]&) {
    x64_load_disp(c, true, RDX, RBX, CTX_PC_TABLE);
    x64_load_sib(c, false, RAX, RDX, RAX, 2);
    x64_load_disp(c, true, RDX, RBX, CTX_CODE_BASE);
    x64_alu_rr(c, true, 0x01, RAX, RDX);
    x64_jmp_reg(c, RAX);
}

// Emits shared slow/root return stubs for `Ret0` and sentinel-landed `Ret1`/`RetI32Add`.
fn jit_emit_slow_ret_stubs(b: JitBuilder&) -> i64, i64 {
    let c .= b.code;

    let slow_ret0 = c.len;
    x64_test_rr(c, true, RBP, RBP);
    let r0_nr = x64_jcc_rel32(c, CC_G);
    jit_emit_exit_now(b, 0, JIT_TRAP_NONE, RUN_DONE);
    patch_rel32(c, r0_nr, c.len);
    x64_alu_ri(c, true, 5, RBP, 1);
    jit_emit_frame_ptr(c, R9);
    x64_load_disp(c, false, RCX, R9, 4);
    x64_load_disp(c, true, R12, RBX, CTX_REGS);
    x64_lea_sib(c, R12, R12, RCX, 3);
    jit_emit_update_fast_csp_limit(c);
    x64_load_disp(c, false, RAX, R9, 0);
    jit_emit_jmp_pc_eax(c);

    // Sentinel landing for branch-free `Ret1`/`RetI32Add`: `ret` already popped sentinel, `rbp` already decremented,
    // and `[r12 + 0]` already holds the 64-bit return value.
    let slow_ret1 = c.len;
    let re_d = x64_lea_rip_rel32(c, RDX);
    patch_rel32(c, re_d, slow_ret1);
    x64_push(c, RDX);
    x64_test_rr(c, true, RBP, RBP);
    let r1_nr = x64_jcc_rel32(c, CC_GE);
    x64_mov_ri32(c, RBP, 0);
    jit_emit_exit_now(b, 0, JIT_TRAP_NONE, RUN_DONE);
    patch_rel32(c, r1_nr, c.len);
    x64_load_disp(c, true, RAX, R12, 0);
    jit_emit_frame_ptr(c, R9);
    x64_load_disp(c, false, RCX, R9, 4);
    x64_load_disp(c, true, R12, RBX, CTX_REGS);
    x64_lea_sib(c, R12, R12, RCX, 3);
    x64_load8u_disp(c, RDX, R9, 8);
    x64_store_sib(c, true, R12, RDX, 3, RAX);
    jit_emit_update_fast_csp_limit(c);
    x64_load_disp(c, false, RAX, R9, 0);
    jit_emit_jmp_pc_eax(c);

    return slow_ret0, slow_ret1;
}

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

// Computes a bitmask of non-param locals `0..min(8, non_param_locals)-1` that may be read before write.
// Locals proven to be written before any read on every path skip redundant zero-stores in `CallInternal`.
fn jit_callee_zero_mask(ir: const IrInstr[:], callee: FunctionBody, lbits: const u64[:]) -> u8 {
    let l_cnt: i64 = callee.non_param_locals;
    guard l_cnt > 0 && l_cnt <= 8 && !callee.has_ref_locals && !callee.ext_locals else { return 0xFF; }
    let l_base: i64 = callee.param_count;
    let start:  i64 = callee.ir_start;
    let end:    i64 = start + callee.ir_len;
    guard start >= 0 && start < end && end <= ir.len else { return 0xFF; }

    var entry_def: u8   = 0;
    var block_def: u8   = 0;
    var needs_z:   u8   = 0;
    var in_entry:  bool = true;

    for &ins, off in ir[start..end] {
        let pc = start + off;
        if off > 0 {
            let w = pc >> 6;
            let is_leader = if w >= 0 && w < lbits.len {
                (lbits[w] & ((1 as u64) << ((pc & 63) as! u64))) != 0
            } else {
                true
            };
            if is_leader {
                in_entry = false;
                block_def = entry_def;
            }
        }
        // Determine definite pure-destination writes (r0 written without reading r0) vs reads.
        var pure_wr_r0 = false;
        var rd_r0 = false;
        var rd_r1 = false;
        var rd_r2 = false;
        var rd_imm_reg = false;
        match ins.op {
            Nop => {},
            ConstU32, Const64, RefFunc, RefNull, GlobalGet, MemorySize => { pure_wr_r0 = true; },
            Mov, I32Eqz, I32Clz, I32Ctz, I32Popcnt, I64Eqz, I64Clz, I64Ctz, I64Popcnt, RefIsNull,
            F32Unary, F64Unary,
            I32AddImm, I32SubImm, I32MulImm, I32AndImm, I32OrImm, I32XorImm,
            I32ShlImm, I32ShrSImm, I32ShrUImm, I32RotlImm, I32RotrImm,
            I32EqImm, I32NeImm, I32LtSImm, I32LtUImm, I32GtSImm, I32GtUImm,
            I32LeSImm, I32LeUImm, I32GeSImm, I32GeUImm, I64MulConst, I64ShrUImm,
            F64AddConst, F64SubConst, F64MulConst, F64CmpConst,
            I32WrapI64, I64ExtendI32S, I64ExtendI32U, I32Extend8S, I32Extend16S,
            I64Extend8S, I64Extend16S, I64Extend32S, F64ConvertI32S, F64ConvertI32U,
            F32ConvertI32S, F32ConvertI32U, F64PromoteF32, F32DemoteF64,
            I32Load, I32LoadAdd, I64Load, F32Load, F64Load, I32Load8S, I32Load8U, I32Load8UAdd,
            I32Load16S, I32Load16U, I64Load8S, I64Load8U, I64Load16S, I64Load16U, I64Load32S, I64Load32U => {
                pure_wr_r0 = true; rd_r1 = true;
            },
            I32Add, I32Sub, I32Mul, I32DivS, I32DivU, I32RemS, I32RemU, I32And, I32Or, I32Xor,
            I32Shl, I32ShrS, I32ShrU, I32Rotl, I32Rotr, I32XorRotlImm, I32AddRotlImm, I32XorShrUImm,
            I32Eq, I32Ne, I32LtS, I32LtU, I32GtS, I32GtU, I32LeS, I32LeU, I32GeS, I32GeU,
            I64Add, I64Sub, I64Mul, I64XorMulConst, I64DivS, I64DivU, I64RemS, I64RemU,
            I64And, I64Or, I64Xor, I64Shl, I64ShrS, I64ShrU, I64Rotl, I64Rotr,
            I64Eq, I64Ne, I64LtS, I64LtU, I64GtS, I64GtU, I64LeS, I64LeU, I64GeS, I64GeU,
            F32Add, F32Sub, F32Mul, F32Div, F32Cmp, F32MinMax, F64Add, F64Sub, F64Mul, F64Div, F64Cmp, F64MinMax => {
                pure_wr_r0 = true; rd_r1 = true; rd_r2 = true;
            },
            Select, F64MulAdd, F64SubAdd => {
                pure_wr_r0 = true; rd_r1 = true; rd_r2 = true; rd_imm_reg = true;
            },
            I32Store, I32StoreAdd, I64Store, I32Store8, I64Store8, I32Store16, I64Store16, I64Store32 => {
                rd_r1 = true; rd_r2 = true;
            },
            I32Store8Imm, I32Store8ImmAdd, GlobalSet => { rd_r1 = true; },
            Br, Ret0, TrapUnreach => { in_entry = false; },
            Ret1 => { rd_r1 = true; in_entry = false; },
            RetI32Add => { rd_r0 = true; rd_r1 = true; in_entry = false; },
            BrIf, BrIfZero, BrIfI32EqImm, BrIfI32NeImm, BrIfI32LtSImm, BrIfI32LtUImm,
            BrIfI32GtSImm, BrIfI32GtUImm, BrIfI32LeSImm, BrIfI32LeUImm, BrIfI32GeSImm, BrIfI32GeUImm,
            BrIfF64LtConst, BrIfF64GtConst, BrIfF64LeConst, BrIfF64GeConst,
            BrIfNotF64LtConst, BrIfNotF64GtConst, BrIfNotF64LeConst, BrIfNotF64GeConst, BrTable => {
                rd_r1 = true; in_entry = false;
            },
            BrIfI32Eq, BrIfI32Ne, BrIfI32LtS, BrIfI32LtU, BrIfI32GtS, BrIfI32GtU,
            BrIfI32LeS, BrIfI32LeU, BrIfI32GeS, BrIfI32GeU,
            BrIfF64Lt, BrIfF64Gt, BrIfF64Le, BrIfF64Ge,
            BrIfNotF64Lt, BrIfNotF64Gt, BrIfNotF64Le, BrIfNotF64Ge => {
                rd_r1 = true; rd_r2 = true; in_entry = false;
            },
            F64AddBrIfGtConst => { rd_r0 = true; rd_r1 = true; in_entry = false; },
            I32AddBrIfLeS, I32AddBrIfLtS, I32AddBrIfLeU, I32AddBrIfLtU, I32AddBrIfNe => {
                rd_r0 = true; rd_r1 = true; rd_r2 = true; in_entry = false;
            },
            I32IncBrIfLtS, I32IncBrIfLeS, I32IncBrIfLtU, I32IncBrIfLeU, I32IncBrIfNe, I32AddImmBrIfNe => {
                rd_r0 = true; rd_r1 = true; in_entry = false;
            },
            I32DecBrIf => { rd_r0 = true; in_entry = false; },
            CallInternal => {
                // Arguments sit at `r0..r0 + param_count - 1`; conservatively treat all slots >= r0 as read if < l_base+l_cnt
                let r0_i: i64 = ins.r0;
                for k in l_cnt {
                    if l_base + k >= r0_i {
                        let b = ((1 as u32) << (k as! u32)) as! u8;
                        if (block_def & b) == 0 { needs_z |= b; }
                    }
                }
                in_entry = false;
            },
            _ => { return 0xFF; },
        }

        if rd_r0 {
            let k = ins.r0 - l_base;
            if k >= 0 && k < l_cnt {
                let b = ((1 as u32) << (k as! u32)) as! u8;
                if (block_def & b) == 0 { needs_z |= b; }
            }
        }
        if rd_r1 {
            let k = ins.r1 - l_base;
            if k >= 0 && k < l_cnt {
                let b = ((1 as u32) << (k as! u32)) as! u8;
                if (block_def & b) == 0 { needs_z |= b; }
            }
        }
        if rd_r2 {
            let k = ins.r2 - l_base;
            if k >= 0 && k < l_cnt {
                let b = ((1 as u32) << (k as! u32)) as! u8;
                if (block_def & b) == 0 { needs_z |= b; }
            }
        }
        if rd_imm_reg {
            let k = (ins.imm as! u8) - l_base;
            if k >= 0 && k < l_cnt {
                let b = ((1 as u32) << (k as! u32)) as! u8;
                if (block_def & b) == 0 { needs_z |= b; }
            }
        }
        if pure_wr_r0 {
            let k = ins.r0 - l_base;
            if k >= 0 && k < l_cnt {
                let b = ((1 as u32) << (k as! u32)) as! u8;
                block_def |= b;
                if in_entry { entry_def |= b; }
            }
        }
    }
    return needs_z;
}

// Emits native `call rel32` fast path for `CallInternal` with single-cmp combined csp/depth guard.
fn jit_emit_call_internal(
    b:      JitBuilder&,
    ir:     const IrInstr[:],
    funcs:  const FunctionBody[:],
    lbits:  const u64[:],
    cur_pc: u32,
    ins:    IrInstr,
) {
    let ci: i64 = ins.imm;
    guard ci >= 0 && ci < funcs.len else {
        jit_emit_exit_now(b, cur_pc, JIT_TRAP_NONE, RUN_COLD);
        return;
    }
    let callee .= funcs[ci];
    let c .= b.code;
    jit_emit_fuel_check(b, ins.r1, cur_pc);

    // Single combined guard: checks BOTH `csp < frames_len` AND `native_depth < 512`
    x64_cmp_rm_disp(c, true, RBP, RBX, CTX_CSP_LIMIT);
    let csp_slow = x64_jcc_rel32(c, CC_AE);
    let csp_ok_off = c.len;
    b.bail_fixups.push(JitBailFixup {
        disp_off:     csp_slow as! u32,
        resume_pc:    cur_pc + 1,
        resume_off:   csp_ok_off as! u32,
        trap:         JIT_TRAP_CALL_STK,
        status:       JIT_BAIL_CSP_CHECK,
        restore_fuel: 0,
    });

    // new_fregs = r12 + ins.r0 * 8; check <= regs_limit
    let off = jit_reg_off(ins.r0);
    x64_lea_disp(c, R8, R12, off);
    x64_cmp_rm_disp(c, true, R8, RBX, CTX_REGS_LIMIT);
    let need_grow = x64_jcc_rel32(c, CC_A);
    jit_add_bail(b, need_grow, cur_pc, JIT_TRAP_NONE, RUN_GROW_REGS, ins.r1);

    // Push 8-byte unwind metadata `(ret_slot << 24) | (cur_pc + 1)`
    let meta: u32 = ((ins.r0 as u32) << 24) | (cur_pc + 1);
    x64_push_imm32(c, meta as! i32);

    if callee.non_param_locals > 0 && callee.has_ref_locals {
        x64_push_imm32(c, 0);
        x64_alu_ri(c, true, 0, RBP, 1);
        if off != 0 { x64_mov_rr(c, true, R12, R8); }
        jit_emit_exit_now(b, callee.ir_start, JIT_TRAP_NONE, RUN_INIT_REF_LOCALS);
        return;
    }

    x64_alu_ri(c, true, 0, RBP, 1);
    if off != 0 { x64_mov_rr(c, true, R12, R8); }

    if callee.non_param_locals > 0 {
        let l_base: i64 = callee.param_count;
        let l_cnt:  i64 = callee.non_param_locals;
        if l_cnt <= 8 {
            let zmask = jit_callee_zero_mask(ir, callee, lbits);
            for k in l_cnt {
                if (zmask & (((1 as u32) << (k as! u32)) as! u8)) != 0 {
                    x64_store_imm_disp(c, true, R12, ((l_base + k) as! i32) * 8, 0);
                }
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

    let call_d = x64_call_rel32(c);
    jit_add_pc_fixup(b, call_d, callee.ir_start);

    // Native return landing pad (skipped automatically when resuming at `pc_table[cur_pc + 1]`)
    x64_alu_ri(c, true, 0, RSP, 8);
    if off != 0 { x64_alu_ri(c, true, 5, R12, off); }
}

// Emits `Ret0`, `Ret1`, `RetI32Add`, or `RetN` using native hardware `ret` when `rsp != saved_rsp`.
fn jit_emit_return(b: JitBuilder&, cur_pc: u32, ins: IrInstr, ret_gpr: u8 = RC_NO_PROTECT) {
    let c .= b.code;
    jit_emit_fuel_check(b, ins.r2, cur_pc);

    if ins.op == IrOp.Ret0 {
        x64_cmp_rm_disp(c, true, RSP, RBX, CTX_SAVED_RSP);
        let slow = x64_jcc_rel32(c, CC_E);
        jit_add_pc_fixup(b, slow, JIT_FIXUP_SLOW_RET0);
        x64_alu_ri(c, true, 5, RBP, 1);
        x64_ret(c);
        return;
    }

    if ins.op == IrOp.Ret1 {
        if ins.r1 != 0 {
            if ret_gpr != RC_NO_PROTECT {
                x64_store_disp(c, true, R12, 0, ret_gpr);
            } else {
                x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1));
                x64_store_disp(c, true, R12, 0, RAX);
            }
        }
        x64_alu_ri(c, true, 5, RBP, 1);
        x64_ret(c);
        return;
    }

    if ins.op == IrOp.RetI32Add {
        x64_load_disp(c, false, RAX, R12, jit_reg_off(ins.r0));
        x64_alu_rm_disp(c, false, 0x03, RAX, R12, jit_reg_off(ins.r1));
        x64_store_disp(c, true, R12, 0, RAX);
        x64_alu_ri(c, true, 5, RBP, 1);
        x64_ret(c);
        return;
    }

    x64_cmp_rm_disp(c, true, RSP, RBX, CTX_SAVED_RSP);
    let slow_rn = x64_jcc_rel32(c, CC_E);
    if ins.r1 != 0 && ins.r0 > 0 {
        let cnt: i64 = ins.r0;
        if cnt <= 4 {
            for k in cnt {
                x64_load_disp(c, true, RAX, R12, jit_reg_off(ins.r1) + (k as! i32) * 8);
                x64_store_disp(c, true, R12, (k as! i32) * 8, RAX);
            }
        } else {
            x64_lea_disp(c, RSI, R12, jit_reg_off(ins.r1));
            x64_mov_rr(c, true, RDI, R12);
            x64_mov_ri32(c, RCX, ins.r0);
            jit_emit_copy_qwords(c);
        }
    }
    x64_alu_ri(c, true, 5, RBP, 1);
    x64_ret(c);

    patch_rel32(c, slow_rn, c.len);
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
    x64_load_disp(c, false, RDX, R9, 4);
    x64_load_disp(c, true, R12, RBX, CTX_REGS);
    x64_lea_sib(c, R12, R12, RDX, 3);
    x64_load8u_disp(c, RDX, R9, 8);
    x64_lea_sib(c, RDI, R12, RDX, 3);
    jit_emit_copy_qwords(c);
    jit_emit_update_fast_csp_limit(c);
    x64_load_disp(c, false, RAX, R9, 0);
    jit_emit_jmp_pc_eax(c);
}
