// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly 2.0/3.0 128-bit SIMD (0xFD) and Wide Arithmetic (0xFC 0x13..0x16) lowering to IR.
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .memory;
import .module;
import .ir_builder;

// Lowers Wasm 3.0 Wide Arithmetic instructions (`0xFC 19..22`) returning 2 i64 results `(lo, hi)`.
fn compile_wide_arith(mod: Module&, st: CompState&, sub_op: u32) -> WasmError {
    if sub_op == OP_FC_I64_ADD128 || sub_op == OP_FC_I64_SUB128 {
        let b_hi, ok4 = pop_typed(st, ValType.I64);
        let b_lo, ok3 = pop_typed(st, ValType.I64);
        let a_hi, ok2 = pop_typed(st, ValType.I64);
        let a_lo, ok1 = pop_typed(st, ValType.I64);
        guard ok1 && ok2 && ok3 && ok4 else { return WasmError.TypeValidationFailed; }
        if cur_dead(st) {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, .. })
                && push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, .. })
            else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
        let base_d = st.vstack.len;
        let r_alo = ensure_in_reg(mod.ir, mod.const64, st, a_lo, base_d);
        let r_ahi = ensure_in_reg(mod.ir, mod.const64, st, a_hi, base_d + 1);
        let r_blo = ensure_in_reg(mod.ir, mod.const64, st, b_lo, base_d + 2);
        let r_bhi = ensure_in_reg(mod.ir, mod.const64, st, b_hi, base_d + 3);
        let dst0 = home_slot(st, base_d);
        let dst1 = home_slot(st, base_d + 1);
        guard !st.slot_overflow && dst1 == dst0 + 1 else { return WasmError.ValidationFailed; }
        touch_reg(st, dst0);
        touch_reg(st, dst1);
        let imm = (sub_op << 16) | ((r_bhi as u32) << 8) | r_blo;
        let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.WideArith, r0: dst0, r1: r_alo, r2: r_ahi, imm: imm });
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, reg: dst0, .. })
            && push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, reg: dst1, .. })
        else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }

    let a, b, ok = pop2_typed(st, ValType.I64, ValType.I64);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, .. })
            && push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, .. })
        else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let r_a = ensure_in_reg(mod.ir, mod.const64, st, a, base_d);
    let r_b = ensure_in_reg(mod.ir, mod.const64, st, b, base_d + 1);
    let dst0 = home_slot(st, base_d);
    let dst1 = home_slot(st, base_d + 1);
    guard !st.slot_overflow && dst1 == dst0 + 1 else { return WasmError.ValidationFailed; }
    touch_reg(st, dst0);
    touch_reg(st, dst1);
    let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.WideArith, r0: dst0, r1: r_a, r2: r_b, imm: sub_op << 16 });
    guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, reg: dst0, .. })
        && push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, reg: dst1, .. })
    else {
        return WasmError.ValidationFailed;
    }
    return WasmError.Ok;
}

fn compile_fc_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }

    if sub_op <= OP_FC_I64_TRUNC_SAT_F64_U {
        let in_vt = if sub_op == OP_FC_I32_TRUNC_SAT_F32_S || sub_op == OP_FC_I32_TRUNC_SAT_F32_U
            || sub_op == OP_FC_I64_TRUNC_SAT_F32_S || sub_op == OP_FC_I64_TRUNC_SAT_F32_U
        {
            ValType.F32
        } else {
            ValType.F64
        };
        let out_vt = if sub_op <= OP_FC_I32_TRUNC_SAT_F64_U { ValType.I32 } else { ValType.I64 };
        return emit_unary_op(mod.ir, mod.const64, st, IrOp.ConvCold, in_vt, out_vt, 200 + sub_op);
    }
    if sub_op >= OP_FC_I64_ADD128 && sub_op <= OP_FC_I64_MUL_WIDE_U {
        return compile_wide_arith(mod, st, sub_op);
    }
    match sub_op {
        OP_FC_MEMORY_INIT => {
            let data_idx, ok_di = decode_u32_leb(code, ip);
            let mem_idx, ok_mi = decode_u32_leb(code, ip);
            guard ok_di && ok_mi && mod.data_count >= 0 && mem_idx < mod.memories.len
                && data_idx < mod.data_segments.len && data_idx <= 0x000FFFFF
            else {
                return WasmError.ValidationFailed;
            }
            return emit_bulk3(mod.ir, mod.const64, st, (sub_op << 24) | ((mem_idx & 0xF) << 20) | data_idx);
        },
        OP_FC_DATA_DROP => {
            let data_idx, ok_di = decode_u32_leb(code, ip);
            guard ok_di && mod.data_count >= 0 && data_idx < mod.data_segments.len && data_idx <= 0x00FFFFFF else {
                return WasmError.ValidationFailed;
            }
            let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.BulkOp, imm: (sub_op << 24) | data_idx, .. });
            return WasmError.Ok;
        },
        OP_FC_MEMORY_COPY => {
            let dst_m, ok_dm = decode_u32_leb(code, ip);
            let src_m, ok_sm = decode_u32_leb(code, ip);
            guard ok_dm && ok_sm && dst_m < mod.memories.len && src_m < mod.memories.len else {
                return WasmError.ValidationFailed;
            }
            return emit_bulk3(mod.ir, mod.const64, st, (sub_op << 24) | ((dst_m & 0xF) << 4) | (src_m & 0xF));
        },
        OP_FC_MEMORY_FILL => {
            let mem_idx, ok_mi = decode_u32_leb(code, ip);
            guard ok_mi && mem_idx < mod.memories.len else { return WasmError.ValidationFailed; }
            return emit_bulk3(mod.ir, mod.const64, st, (sub_op << 24) | (mem_idx & 0xF));
        },
        OP_FC_TABLE_INIT => {
            let elem_idx, ok_ei = decode_u32_leb(code, ip);
            let tbl_idx, ok_ti = decode_u32_leb(code, ip);
            guard ok_ei && ok_ti && elem_idx < mod.elem_segments.len && elem_idx <= 0xFFFF
                && tbl_idx < mod.tables.len && tbl_idx <= 0xFF
            else {
                return WasmError.ValidationFailed;
            }
            guard mod.elem_segments[elem_idx as i64].elem_type == mod.tables[tbl_idx as i64].elem_type else {
                return WasmError.TypeValidationFailed;
            }
            return emit_bulk3(mod.ir, mod.const64, st, (sub_op << 24) | ((tbl_idx & 0xFF) << 16) | (elem_idx & 0xFFFF));
        },
        OP_FC_ELEM_DROP => {
            let elem_idx, ok_ei = decode_u32_leb(code, ip);
            guard ok_ei && elem_idx < mod.elem_segments.len && elem_idx <= 0x00FFFFFF else {
                return WasmError.ValidationFailed;
            }
            let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.BulkOp, imm: (sub_op << 24) | elem_idx, .. });
            return WasmError.Ok;
        },
        OP_FC_TABLE_COPY => {
            let dst_t, ok_dt = decode_u32_leb(code, ip);
            let src_t, ok_st = decode_u32_leb(code, ip);
            let dt_i: i64 = dst_t;
            let st_i: i64 = src_t;
            guard ok_dt && ok_st && dt_i < mod.tables.len && st_i < mod.tables.len
                && dst_t <= 0xFF && src_t <= 0xFF
            else {
                return WasmError.ValidationFailed;
            }
            guard mod.tables[dt_i].elem_type == mod.tables[st_i].elem_type else {
                return WasmError.TypeValidationFailed;
            }
            return emit_bulk3(mod.ir, mod.const64, st, (sub_op << 24) | ((dst_t & 0xFF) << 8) | (src_t & 0xFF));
        },
        OP_FC_TABLE_GROW, OP_FC_TABLE_SIZE, OP_FC_TABLE_FILL => {
            let tbl_idx, ok_ti = decode_u32_leb(code, ip);
            let ti: i64 = tbl_idx;
            guard ok_ti && ti < mod.tables.len else { return WasmError.ValidationFailed; }
            let elem_vt = mod.tables[ti].elem_type;
            if sub_op == OP_FC_TABLE_SIZE {
                let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
                return emit_push(mod.ir, st, IrInstr { op: IrOp.BulkOp, r0: dst, imm: (sub_op << 24) | tbl_idx, .. }, ValType.I32);
            }
            if sub_op == OP_FC_TABLE_GROW {
                return emit_binary_op(mod.ir, mod.const64, st, IrOp.BulkOp, elem_vt, ValType.I32, ValType.I32, (sub_op << 24) | tbl_idx);
            }
            return emit_bulk3(mod.ir, mod.const64, st, (sub_op << 24) | tbl_idx, ValType.I32, elem_vt);
        },
        _ => { return WasmError.ValidationFailed; },
    }
}

fn compile_simd_lane_op(mod: Module&, st: CompState&, sub_op: u32, code: const u8[:], ip: i64&) -> WasmError {
    let p = ip;
    guard p >= 0 && p < code.len else { return WasmError.ValidationFailed; }
    let lane = code[p];
    ip = p + 1;

    let max_lanes: u8 = match sub_op {
        OP_SIMD_I8X16_EXTRACT_S, OP_SIMD_I8X16_EXTRACT_U, OP_SIMD_I8X16_REPLACE => 16,
        OP_SIMD_I16X8_EXTRACT_S, OP_SIMD_I16X8_EXTRACT_U, OP_SIMD_I16X8_REPLACE => 8,
        OP_SIMD_I32X4_EXTRACT, OP_SIMD_I32X4_REPLACE, OP_SIMD_F32X4_EXTRACT, OP_SIMD_F32X4_REPLACE => 4,
        _ => 2,
    };
    guard lane < max_lanes else { return WasmError.ValidationFailed; }
    let imm = ((lane as u32) << 16) | sub_op;

    return match sub_op {
        OP_SIMD_I8X16_EXTRACT_S, OP_SIMD_I8X16_EXTRACT_U, OP_SIMD_I16X8_EXTRACT_S, OP_SIMD_I16X8_EXTRACT_U,
        OP_SIMD_I32X4_EXTRACT => emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.I32, imm),
        OP_SIMD_I64X2_EXTRACT => emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.I64, imm),
        OP_SIMD_F32X4_EXTRACT => emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.F32, imm),
        OP_SIMD_F64X2_EXTRACT => emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.F64, imm),
        OP_SIMD_I8X16_REPLACE, OP_SIMD_I16X8_REPLACE, OP_SIMD_I32X4_REPLACE =>
            emit_binary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.I32, ValType.V128, imm),
        OP_SIMD_I64X2_REPLACE => emit_binary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.I64, ValType.V128, imm),
        OP_SIMD_F32X4_REPLACE => emit_binary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.F32, ValType.V128, imm),
        OP_SIMD_F64X2_REPLACE => emit_binary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.F64, ValType.V128, imm),
        _ => WasmError.ValidationFailed,
    };
}

fn compile_simd_shuffle(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let p = ip;
    guard p >= 0 && p <= code.len - 16 else { return WasmError.ValidationFailed; }
    for k in 16 {
        guard code[p + k] < 32 else { return WasmError.ValidationFailed; }
    }
    let mlo = core::read_le_u64(code, p);
    let mhi = core::read_le_u64(code, p + 8);
    ip = p + 16;

    let a, b, ok = pop2_typed(st, ValType.V128, ValType.V128);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.V128, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let r_a = ensure_in_reg(mod.ir, mod.const64, st, a, base_d);
    let r_b = ensure_in_reg(mod.ir, mod.const64, st, b, base_d + 1);
    let dst = home_slot(st, base_d);
    let cidx = mod.const64.len as! u32;
    mod.const64.push(mlo);
    mod.const64.push(mhi);
    return emit_push(mod.ir, st, IrInstr { op: IrOp.SimdShuffle, r0: dst, r1: r_a, r2: r_b, imm: cidx }, ValType.V128);
}

fn compile_simd_bitselect(mod: Module&, st: CompState&) -> WasmError {
    let c_v, ok3 = pop_typed(st, ValType.V128);
    let v2, ok2 = pop_typed(st, ValType.V128);
    let v1, ok1 = pop_typed(st, ValType.V128);
    guard ok1 && ok2 && ok3 else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.V128, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let r_v1 = ensure_in_reg(mod.ir, mod.const64, st, v1, base_d);
    let r_v2 = ensure_in_reg(mod.ir, mod.const64, st, v2, base_d + 1);
    let r_c = ensure_in_reg(mod.ir, mod.const64, st, c_v, base_d + 2);
    let dst = home_slot(st, base_d);
    return emit_push(mod.ir, st, IrInstr { op: IrOp.SimdBitselect, r0: dst, r1: r_v1, r2: r_v2, imm: r_c }, ValType.V128);
}

fn simd_mem_align_and_lanes(sub_op: u32) -> u32, u8 {
    match sub_op {
        OP_SIMD_V128_LOAD, OP_SIMD_V128_STORE => { return 4, 0; },
        OP_SIMD_V128_LOAD8_SPLAT => { return 0, 0; },
        OP_SIMD_V128_LOAD16_SPLAT => { return 1, 0; },
        OP_SIMD_V128_LOAD32_SPLAT, OP_SIMD_V128_LOAD32_ZERO => { return 2, 0; },
        OP_SIMD_V128_LOAD8_LANE, OP_SIMD_V128_STORE8_LANE => { return 0, 16; },
        OP_SIMD_V128_LOAD16_LANE, OP_SIMD_V128_STORE16_LANE => { return 1, 8; },
        OP_SIMD_V128_LOAD32_LANE, OP_SIMD_V128_STORE32_LANE => { return 2, 4; },
        OP_SIMD_V128_LOAD64_LANE, OP_SIMD_V128_STORE64_LANE => { return 3, 2; },
        _ => { return 3, 0; },
    }
}

fn compile_simd_mem(mod: Module&, st: CompState&, sub_op: u32, code: const u8[:], ip: i64&) -> WasmError {
    let max_align, max_lanes = simd_mem_align_and_lanes(sub_op);
    let mem_idx, offset, ok_ma = decode_memarg(mod.memories.len, code, ip, max_align);
    guard ok_ma else { return WasmError.ValidationFailed; }

    var lane: u8 = 0;
    if max_lanes > 0 {
        let p = ip;
        guard p >= 0 && p < code.len else { return WasmError.ValidationFailed; }
        lane = code[p];
        ip = p + 1;
        guard lane < max_lanes else { return WasmError.ValidationFailed; }
    }

    let meta: u64 = offset | ((lane as u64) << 32) | ((mem_idx as u64) << 40) | ((sub_op as u64) << 48);
    let is_store = sub_op == OP_SIMD_V128_STORE
        || (sub_op >= OP_SIMD_V128_STORE8_LANE && sub_op <= OP_SIMD_V128_STORE64_LANE);
    let is_lane_load = sub_op >= OP_SIMD_V128_LOAD8_LANE && sub_op <= OP_SIMD_V128_LOAD64_LANE;

    if is_store || is_lane_load {
        let base_v, vec_v, ok = pop2_typed(st, ValType.I32, ValType.V128);
        guard ok else { return WasmError.TypeValidationFailed; }
        if cur_dead(st) {
            if is_lane_load {
                guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.V128, .. }) else {
                    return WasmError.ValidationFailed;
                }
            }
            return WasmError.Ok;
        }
        let base_d = st.vstack.len;
        let r_base = ensure_in_reg(mod.ir, mod.const64, st, base_v, base_d);
        let r_vec = ensure_in_reg(mod.ir, mod.const64, st, vec_v, base_d + 1);
        let cidx = add_const64(mod.const64, meta);
        if is_lane_load {
            let dst = home_slot(st, base_d);
            return emit_push(mod.ir, st, IrInstr { op: IrOp.SimdMem, r0: dst, r1: r_base, r2: r_vec, imm: cidx }, ValType.V128);
        }
        let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.SimdMem, r0: 0, r1: r_base, r2: r_vec, imm: cidx });
        return WasmError.Ok;
    }

    let base_v, ok = pop_typed(st, ValType.I32);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.V128, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    let depth = st.vstack.len;
    let r_base = ensure_in_reg(mod.ir, mod.const64, st, base_v, depth);
    let dst = home_slot(st, depth);
    let cidx = add_const64(mod.const64, meta);
    return emit_push(mod.ir, st, IrInstr { op: IrOp.SimdMem, r0: dst, r1: r_base, r2: 0, imm: cidx }, ValType.V128);
}

fn compile_fd_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }
    mod.uses_v128 = true;

    if sub_op <= OP_SIMD_V128_STORE
        || (sub_op >= OP_SIMD_V128_LOAD8_LANE && sub_op <= OP_SIMD_V128_LOAD64_ZERO)
    {
        return compile_simd_mem(mod, st, sub_op, code, ip);
    }
    if sub_op == OP_SIMD_V128_CONST {
        let p = ip;
        guard p >= 0 && p <= code.len - 16 else { return WasmError.ValidationFailed; }
        let lo = core::read_le_u64(code, p);
        let hi = core::read_le_u64(code, p + 8);
        ip = p + 16;
        var cidx: u32 = 0;
        if !cur_dead(st) {
            cidx = mod.const64.len as! u32;
            mod.const64.push(lo);
            mod.const64.push(hi);
            mod.uses_v128 = true;
        }
        guard push_vslot(st, VSlot { kind: VK_CONST128, vt: ValType.V128, bits: cidx, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_I8X16_SHUFFLE { return compile_simd_shuffle(mod, st, code, ip); }
    if sub_op == OP_SIMD_V128_BITSELECT { return compile_simd_bitselect(mod, st); }
    if sub_op >= OP_SIMD_I8X16_EXTRACT_S && sub_op <= OP_SIMD_F64X2_REPLACE {
        return compile_simd_lane_op(mod, st, sub_op, code, ip);
    }

    return match sub_op {
        OP_SIMD_I8X16_SPLAT, OP_SIMD_I16X8_SPLAT, OP_SIMD_I32X4_SPLAT =>
            emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.I32, ValType.V128, sub_op),
        OP_SIMD_I64X2_SPLAT => emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.I64, ValType.V128, sub_op),
        OP_SIMD_F32X4_SPLAT => emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.F32, ValType.V128, sub_op),
        OP_SIMD_F64X2_SPLAT => emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.F64, ValType.V128, sub_op),
        OP_SIMD_V128_ANY_TRUE,
        OP_SIMD_I8X16_ALL_TRUE, OP_SIMD_I8X16_BITMASK,
        OP_SIMD_I16X8_ALL_TRUE, OP_SIMD_I16X8_BITMASK,
        OP_SIMD_I32X4_ALL_TRUE, OP_SIMD_I32X4_BITMASK,
        OP_SIMD_I64X2_ALL_TRUE, OP_SIMD_I64X2_BITMASK =>
            emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.I32, sub_op),
        OP_SIMD_V128_NOT, OP_SIMD_F32X4_DEMOTE_F64X2_Z, OP_SIMD_F64X2_PROMOTE_LOW_F32,
        OP_SIMD_I8X16_ABS, OP_SIMD_I8X16_NEG, OP_SIMD_I8X16_POPCNT,
        OP_SIMD_F32X4_CEIL, OP_SIMD_F32X4_FLOOR, OP_SIMD_F32X4_TRUNC, OP_SIMD_F32X4_NEAREST,
        OP_SIMD_F64X2_CEIL, OP_SIMD_F64X2_FLOOR, OP_SIMD_F64X2_TRUNC, OP_SIMD_F64X2_NEAREST,
        OP_SIMD_I16X8_EXTADD_PW_I8_S, OP_SIMD_I16X8_EXTADD_PW_I8_U,
        OP_SIMD_I32X4_EXTADD_PW_I16_S, OP_SIMD_I32X4_EXTADD_PW_I16_U,
        OP_SIMD_I16X8_ABS, OP_SIMD_I16X8_NEG,
        OP_SIMD_I16X8_EXTEND_LO_I8_S, OP_SIMD_I16X8_EXTEND_HI_I8_S,
        OP_SIMD_I16X8_EXTEND_LO_I8_U, OP_SIMD_I16X8_EXTEND_HI_I8_U,
        OP_SIMD_I32X4_ABS, OP_SIMD_I32X4_NEG,
        OP_SIMD_I32X4_EXTEND_LO_I16_S, OP_SIMD_I32X4_EXTEND_HI_I16_S,
        OP_SIMD_I32X4_EXTEND_LO_I16_U, OP_SIMD_I32X4_EXTEND_HI_I16_U,
        OP_SIMD_I64X2_ABS, OP_SIMD_I64X2_NEG,
        OP_SIMD_I64X2_EXTEND_LO_I32_S, OP_SIMD_I64X2_EXTEND_HI_I32_S,
        OP_SIMD_I64X2_EXTEND_LO_I32_U, OP_SIMD_I64X2_EXTEND_HI_I32_U,
        OP_SIMD_F32X4_ABS, OP_SIMD_F32X4_NEG, OP_SIMD_F32X4_SQRT,
        OP_SIMD_F64X2_ABS, OP_SIMD_F64X2_NEG, OP_SIMD_F64X2_SQRT,
        OP_SIMD_I32X4_TRUNC_SAT_F_S, OP_SIMD_I32X4_TRUNC_SAT_F_U,
        OP_SIMD_F32X4_CONVERT_I_S, OP_SIMD_F32X4_CONVERT_I_U,
        OP_SIMD_I32X4_TRUNC_SAT_F64_SZ, OP_SIMD_I32X4_TRUNC_SAT_F64_UZ,
        OP_SIMD_F64X2_CONVERT_LO_I32_S, OP_SIMD_F64X2_CONVERT_LO_I32_U =>
            emit_unary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.V128, sub_op),
        OP_SIMD_I8X16_SHL, OP_SIMD_I8X16_SHR_S, OP_SIMD_I8X16_SHR_U,
        OP_SIMD_I16X8_SHL, OP_SIMD_I16X8_SHR_S, OP_SIMD_I16X8_SHR_U,
        OP_SIMD_I32X4_SHL, OP_SIMD_I32X4_SHR_S, OP_SIMD_I32X4_SHR_U,
        OP_SIMD_I64X2_SHL, OP_SIMD_I64X2_SHR_S, OP_SIMD_I64X2_SHR_U =>
            emit_binary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.I32, ValType.V128, sub_op),
        OP_SIMD_I8X16_SWIZZLE,
        OP_SIMD_I8X16_EQ, OP_SIMD_I8X16_NE, OP_SIMD_I8X16_LT_S, OP_SIMD_I8X16_LT_U,
        OP_SIMD_I8X16_GT_S, OP_SIMD_I8X16_GT_U, OP_SIMD_I8X16_LE_S, OP_SIMD_I8X16_LE_U,
        OP_SIMD_I8X16_GE_S, OP_SIMD_I8X16_GE_U,
        OP_SIMD_I16X8_EQ, OP_SIMD_I16X8_NE, OP_SIMD_I16X8_LT_S, OP_SIMD_I16X8_LT_U,
        OP_SIMD_I16X8_GT_S, OP_SIMD_I16X8_GT_U, OP_SIMD_I16X8_LE_S, OP_SIMD_I16X8_LE_U,
        OP_SIMD_I16X8_GE_S, OP_SIMD_I16X8_GE_U,
        OP_SIMD_I32X4_EQ, OP_SIMD_I32X4_NE, OP_SIMD_I32X4_LT_S, OP_SIMD_I32X4_LT_U,
        OP_SIMD_I32X4_GT_S, OP_SIMD_I32X4_GT_U, OP_SIMD_I32X4_LE_S, OP_SIMD_I32X4_LE_U,
        OP_SIMD_I32X4_GE_S, OP_SIMD_I32X4_GE_U,
        OP_SIMD_F32X4_EQ, OP_SIMD_F32X4_NE, OP_SIMD_F32X4_LT, OP_SIMD_F32X4_GT, OP_SIMD_F32X4_LE, OP_SIMD_F32X4_GE,
        OP_SIMD_F64X2_EQ, OP_SIMD_F64X2_NE, OP_SIMD_F64X2_LT, OP_SIMD_F64X2_GT, OP_SIMD_F64X2_LE, OP_SIMD_F64X2_GE,
        OP_SIMD_V128_AND, OP_SIMD_V128_ANDNOT, OP_SIMD_V128_OR, OP_SIMD_V128_XOR,
        OP_SIMD_I8X16_NARROW_I16_S, OP_SIMD_I8X16_NARROW_I16_U,
        OP_SIMD_I8X16_ADD, OP_SIMD_I8X16_ADD_SAT_S, OP_SIMD_I8X16_ADD_SAT_U,
        OP_SIMD_I8X16_SUB, OP_SIMD_I8X16_SUB_SAT_S, OP_SIMD_I8X16_SUB_SAT_U,
        OP_SIMD_I8X16_MIN_S, OP_SIMD_I8X16_MIN_U, OP_SIMD_I8X16_MAX_S, OP_SIMD_I8X16_MAX_U, OP_SIMD_I8X16_AVGR_U,
        OP_SIMD_I16X8_Q15MULR_SAT_S, OP_SIMD_I16X8_NARROW_I32_S, OP_SIMD_I16X8_NARROW_I32_U,
        OP_SIMD_I16X8_ADD, OP_SIMD_I16X8_ADD_SAT_S, OP_SIMD_I16X8_ADD_SAT_U,
        OP_SIMD_I16X8_SUB, OP_SIMD_I16X8_SUB_SAT_S, OP_SIMD_I16X8_SUB_SAT_U,
        OP_SIMD_I16X8_MUL, OP_SIMD_I16X8_MIN_S, OP_SIMD_I16X8_MIN_U, OP_SIMD_I16X8_MAX_S, OP_SIMD_I16X8_MAX_U,
        OP_SIMD_I16X8_AVGR_U,
        OP_SIMD_I16X8_EXTMUL_LO_I8_S, OP_SIMD_I16X8_EXTMUL_HI_I8_S,
        OP_SIMD_I16X8_EXTMUL_LO_I8_U, OP_SIMD_I16X8_EXTMUL_HI_I8_U,
        OP_SIMD_I32X4_ADD, OP_SIMD_I32X4_SUB, OP_SIMD_I32X4_MUL,
        OP_SIMD_I32X4_MIN_S, OP_SIMD_I32X4_MIN_U, OP_SIMD_I32X4_MAX_S, OP_SIMD_I32X4_MAX_U,
        OP_SIMD_I32X4_DOT_I16_S,
        OP_SIMD_I32X4_EXTMUL_LO_I16_S, OP_SIMD_I32X4_EXTMUL_HI_I16_S,
        OP_SIMD_I32X4_EXTMUL_LO_I16_U, OP_SIMD_I32X4_EXTMUL_HI_I16_U,
        OP_SIMD_I64X2_ADD, OP_SIMD_I64X2_SUB, OP_SIMD_I64X2_MUL,
        OP_SIMD_I64X2_EQ, OP_SIMD_I64X2_NE, OP_SIMD_I64X2_LT_S,
        OP_SIMD_I64X2_GT_S, OP_SIMD_I64X2_LE_S, OP_SIMD_I64X2_GE_S,
        OP_SIMD_I64X2_EXTMUL_LO_I32_S, OP_SIMD_I64X2_EXTMUL_HI_I32_S,
        OP_SIMD_I64X2_EXTMUL_LO_I32_U, OP_SIMD_I64X2_EXTMUL_HI_I32_U,
        OP_SIMD_F32X4_ADD, OP_SIMD_F32X4_SUB, OP_SIMD_F32X4_MUL, OP_SIMD_F32X4_DIV,
        OP_SIMD_F32X4_MIN, OP_SIMD_F32X4_MAX, OP_SIMD_F32X4_PMIN, OP_SIMD_F32X4_PMAX,
        OP_SIMD_F64X2_ADD, OP_SIMD_F64X2_SUB, OP_SIMD_F64X2_MUL, OP_SIMD_F64X2_DIV,
        OP_SIMD_F64X2_MIN, OP_SIMD_F64X2_MAX, OP_SIMD_F64X2_PMIN, OP_SIMD_F64X2_PMAX =>
            emit_binary_op(mod.ir, mod.const64, st, IrOp.SimdOp, ValType.V128, ValType.V128, ValType.V128, sub_op),
        _ => WasmError.ValidationFailed,
    };
}
