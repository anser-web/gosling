// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// WebAssembly Threads & Atomics (0xFE) validation and IR lowering.
// Conforms to W3C WebAssembly Threads Proposal (strict natural alignment, seq_cst).
namespace gosling;

import std;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .module;
import .ir_builder;

const ATOMIC_OFF_MASK: u32 = 0x000FFFFF;

// Returns `(val_type, natural_align_log2)` for atomic load/store/rmw/cmpxchg sub-opcodes `0x10..0x4E`.
checkfree inline fn atomic_rw_sig(sub_op: u32) -> ValType, u32 {
    let k = (sub_op - OP_FE_I32_ATOMIC_LOAD) % 7;
    match k {
        0 => { return ValType.I32, 2; },
        1 => { return ValType.I64, 3; },
        2 => { return ValType.I32, 0; },
        3 => { return ValType.I32, 1; },
        4 => { return ValType.I64, 0; },
        5 => { return ValType.I64, 1; },
        _ => { return ValType.I64, 2; },
    }
}

// Decodes a Wasm Threads atomic memarg requiring exact natural alignment (`align == nat_align`).
// Supports multi-memory (`0x40` flag) and Memory64 offsets without altering `decode_memarg`.
fn decode_atomic_memarg(
    memories:  const MemoryType[:],
    code:      const u8[:],
    ip:        i64&,
    nat_align: u32,
) -> u32, u64, bool, bool {
    let align_raw, ok_a = decode_u32_leb(code, ip);
    guard ok_a && align_raw < 128 else { return 0, 0, false, false; }
    let has_mem_idx = (align_raw & 0x40) != 0;
    let align = align_raw & 0x3F;
    guard align == nat_align else { return 0, 0, false, false; }
    var mem_idx: u32 = 0;
    if has_mem_idx {
        let mi, ok_m = decode_u32_leb(code, ip);
        guard ok_m else { return 0, 0, false, false; }
        mem_idx = mi;
    }
    let mi_i: i64 = mem_idx;
    guard mi_i >= 0 && mi_i < memories.len && mem_idx < 16 else { return 0, 0, false, false; }
    if memories[mi_i].limits.is_mem64 {
        let off64, ok_o = decode_u64_leb(code, ip);
        guard ok_o else { return 0, 0, false, false; }
        return mem_idx, off64, true, true;
    }
    let offset, ok_o = decode_u32_leb(code, ip);
    guard ok_o else { return 0, 0, false, false; }
    return mem_idx, offset, false, true;
}

checkfree inline fn pack_atomic_imm(sub_op: u32, mem_idx: u32, cidx: u32) -> u32 {
    return (sub_op << 24) | ((mem_idx & 0xF) << 20) | (cidx & ATOMIC_OFF_MASK);
}

fn compile_atomic_tri(
    mod:     Module&,
    st:      CompState&,
    sub_op:  u32,
    mem_idx: u32,
    off64:   u64,
    addr_vt: ValType,
    arg1_vt: ValType,
    arg2_vt: ValType,
    res_vt:  ValType,
) -> WasmError {
    let arg2_v, ok3 = pop_typed(st, arg2_vt);
    let arg1_v, ok2 = pop_typed(st, arg1_vt);
    let addr_v, ok1 = pop_typed(st, addr_vt);
    guard ok1 && ok2 && ok3 else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: res_vt, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let s0 = home_slot(st, base_d);
    let s1 = home_slot(st, base_d + 1);
    let s2 = home_slot(st, base_d + 2);
    guard !st.slot_overflow && s1 == s0 + 1 && s2 == s0 + 2 else { return WasmError.ValidationFailed; }
    let r_a = ensure_in_reg(mod.ir, mod.const64, st, addr_v, base_d);
    let r_1 = ensure_in_reg(mod.ir, mod.const64, st, arg1_v, base_d + 1);
    let r_2 = ensure_in_reg(mod.ir, mod.const64, st, arg2_v, base_d + 2);
    if r_a != s0 { let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Mov, r0: s0, r1: r_a, .. }); }
    if r_1 != s1 { let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Mov, r0: s1, r1: r_1, .. }); }
    if r_2 != s2 { let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Mov, r0: s2, r1: r_2, .. }); }
    let cidx = add_const64(mod.const64, off64);
    guard cidx <= ATOMIC_OFF_MASK else { return WasmError.ValidationFailed; }
    return emit_push(
        mod.ir,
        st,
        IrInstr { op: IrOp.AtomicOp, r0: s0, r1: s0, r2: 0, imm: pack_atomic_imm(sub_op, mem_idx, cidx) },
        res_vt,
    );
}

// Validates and lowers WebAssembly Threads & Atomics (`0xFE`) instructions to `IrOp.AtomicOp`.
fn compile_fe_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }

    if sub_op == OP_FE_ATOMIC_FENCE {
        let p = ip;
        guard p >= 0 && p < code.len && code[p] == 0x00 else { return WasmError.ValidationFailed; }
        ip = p + 1;
        if !cur_dead(st) {
            let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.AtomicOp, imm: OP_FE_ATOMIC_FENCE << 24, .. });
        }
        return WasmError.Ok;
    }

    if sub_op == OP_FE_MEMORY_ATOMIC_NOTIFY {
        let mem_idx, off64, is_m64, ok_ma = decode_atomic_memarg(mod.memories[..], code, ip, 2);
        guard ok_ma else { return WasmError.ValidationFailed; }
        let addr_vt = if is_m64 { ValType.I64 } else { ValType.I32 };
        let addr_v, cnt_v, ok = pop2_typed(st, addr_vt, ValType.I32);
        guard ok else { return WasmError.TypeValidationFailed; }
        if cur_dead(st) {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I32, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
        let base_d = st.vstack.len;
        let r_addr = ensure_in_reg(mod.ir, mod.const64, st, addr_v, base_d);
        let r_cnt = ensure_in_reg(mod.ir, mod.const64, st, cnt_v, base_d + 1);
        let dst = home_slot(st, base_d);
        let cidx = add_const64(mod.const64, off64);
        guard cidx <= ATOMIC_OFF_MASK else { return WasmError.ValidationFailed; }
        return emit_push(
            mod.ir,
            st,
            IrInstr { op: IrOp.AtomicOp, r0: dst, r1: r_addr, r2: r_cnt, imm: pack_atomic_imm(sub_op, mem_idx, cidx) },
            ValType.I32,
        );
    }

    if sub_op == OP_FE_MEMORY_ATOMIC_WAIT32 || sub_op == OP_FE_MEMORY_ATOMIC_WAIT64 {
        let is_w64 = sub_op == OP_FE_MEMORY_ATOMIC_WAIT64;
        let nat_align: u32 = if is_w64 { 3 } else { 2 };
        let mem_idx, off64, is_m64, ok_ma = decode_atomic_memarg(mod.memories[..], code, ip, nat_align);
        guard ok_ma else { return WasmError.ValidationFailed; }
        let addr_vt = if is_m64 { ValType.I64 } else { ValType.I32 };
        let exp_vt = if is_w64 { ValType.I64 } else { ValType.I32 };
        return compile_atomic_tri(mod, st, sub_op, mem_idx, off64, addr_vt, exp_vt, ValType.I64, ValType.I32);
    }

    guard sub_op >= OP_FE_I32_ATOMIC_LOAD && sub_op <= OP_FE_I64_ATOMIC_RMW32_CMPXCHG_U else {
        return WasmError.ValidationFailed;
    }
    let val_vt, nat_align = atomic_rw_sig(sub_op);
    let mem_idx, off64, is_m64, ok_ma = decode_atomic_memarg(mod.memories[..], code, ip, nat_align);
    guard ok_ma else { return WasmError.ValidationFailed; }
    let addr_vt = if is_m64 { ValType.I64 } else { ValType.I32 };
    let group = (sub_op - OP_FE_I32_ATOMIC_LOAD) / 7;

    if group == 0 {
        let addr_v, ok = pop_typed(st, addr_vt);
        guard ok else { return WasmError.TypeValidationFailed; }
        if cur_dead(st) {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: val_vt, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
        let base_d = st.vstack.len;
        let r_addr = ensure_in_reg(mod.ir, mod.const64, st, addr_v, base_d);
        let dst = home_slot(st, base_d);
        let cidx = add_const64(mod.const64, off64);
        guard cidx <= ATOMIC_OFF_MASK else { return WasmError.ValidationFailed; }
        return emit_push(
            mod.ir,
            st,
            IrInstr { op: IrOp.AtomicOp, r0: dst, r1: r_addr, r2: 0, imm: pack_atomic_imm(sub_op, mem_idx, cidx) },
            val_vt,
        );
    }

    if group == 1 {
        let addr_v, val_v, ok = pop2_typed(st, addr_vt, val_vt);
        guard ok else { return WasmError.TypeValidationFailed; }
        guard !cur_dead(st) else { return WasmError.Ok; }
        let base_d = st.vstack.len;
        let r_addr = ensure_in_reg(mod.ir, mod.const64, st, addr_v, base_d);
        let r_val = ensure_in_reg(mod.ir, mod.const64, st, val_v, base_d + 1);
        let cidx = add_const64(mod.const64, off64);
        guard cidx <= ATOMIC_OFF_MASK else { return WasmError.ValidationFailed; }
        let _ = emit_ir(
            mod.ir,
            st,
            IrInstr { op: IrOp.AtomicOp, r0: 0, r1: r_addr, r2: r_val, imm: pack_atomic_imm(sub_op, mem_idx, cidx) },
        );
        return WasmError.Ok;
    }

    if group >= 2 && group <= 7 {
        let addr_v, val_v, ok = pop2_typed(st, addr_vt, val_vt);
        guard ok else { return WasmError.TypeValidationFailed; }
        if cur_dead(st) {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: val_vt, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
        let base_d = st.vstack.len;
        let r_addr = ensure_in_reg(mod.ir, mod.const64, st, addr_v, base_d);
        let r_val = ensure_in_reg(mod.ir, mod.const64, st, val_v, base_d + 1);
        let dst = home_slot(st, base_d);
        let cidx = add_const64(mod.const64, off64);
        guard cidx <= ATOMIC_OFF_MASK else { return WasmError.ValidationFailed; }
        return emit_push(
            mod.ir,
            st,
            IrInstr { op: IrOp.AtomicOp, r0: dst, r1: r_addr, r2: r_val, imm: pack_atomic_imm(sub_op, mem_idx, cidx) },
            val_vt,
        );
    }

    // group == 8: atomic.rmw.cmpxchg
    return compile_atomic_tri(mod, st, sub_op, mem_idx, off64, addr_vt, val_vt, val_vt, val_vt);
}
