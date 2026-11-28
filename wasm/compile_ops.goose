// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly 1.0/2.0 calls, locals, globals, tables, refs, memory, bulk (0xFC), and SIMD (0xFD) lowering to IR.
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .module;
import .ir_builder;
import .compile_ctrl;
import .compile_numeric;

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
        return emit_unary_op(mod, st, IrOp.ConvCold, in_vt, out_vt, 200 + sub_op);
    }
    match sub_op {
        OP_FC_MEMORY_INIT => {
            let data_idx, ok_di = decode_u32_leb(code, ip);
            let p = ip;
            guard ok_di && p >= 0 && p < code.len && code[p] == 0x00 else { return WasmError.ValidationFailed; }
            ip = p + 1;
            guard mod.data_count >= 0 && mod.memories.len > 0 && data_idx < mod.data_segments.len
                && data_idx <= 0x00FFFFFF
            else {
                return WasmError.ValidationFailed;
            }
            return emit_bulk3(mod, st, (sub_op << 24) | data_idx);
        },
        OP_FC_DATA_DROP => {
            let data_idx, ok_di = decode_u32_leb(code, ip);
            guard ok_di && mod.data_count >= 0 && data_idx < mod.data_segments.len && data_idx <= 0x00FFFFFF else {
                return WasmError.ValidationFailed;
            }
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, imm: (sub_op << 24) | data_idx, .. });
            return WasmError.Ok;
        },
        OP_FC_MEMORY_COPY => {
            let p = ip;
            guard p >= 0 && p <= code.len - 2 && code[p] == 0x00 && code[p + 1] == 0x00 else {
                return WasmError.ValidationFailed;
            }
            ip = p + 2;
            guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
            return emit_bulk3(mod, st, sub_op << 24);
        },
        OP_FC_MEMORY_FILL => {
            let p = ip;
            guard p >= 0 && p < code.len && code[p] == 0x00 else { return WasmError.ValidationFailed; }
            ip = p + 1;
            guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
            return emit_bulk3(mod, st, sub_op << 24);
        },
        OP_FC_TABLE_INIT => {
            let elem_idx, ok_ei = decode_u32_leb(code, ip);
            let tbl_idx, ok_ti = decode_u32_leb(code, ip);
            guard ok_ei && ok_ti && elem_idx < mod.elem_segments.len && elem_idx <= 0x000FFFFF
                && tbl_idx < mod.tables.len
            else {
                return WasmError.ValidationFailed;
            }
            guard mod.elem_segments[elem_idx as i64].elem_type == mod.tables[tbl_idx as i64].elem_type else {
                return WasmError.TypeValidationFailed;
            }
            return emit_bulk3(mod, st, (sub_op << 24) | ((tbl_idx & 0xF) << 20) | elem_idx);
        },
        OP_FC_ELEM_DROP => {
            let elem_idx, ok_ei = decode_u32_leb(code, ip);
            guard ok_ei && elem_idx < mod.elem_segments.len && elem_idx <= 0x00FFFFFF else {
                return WasmError.ValidationFailed;
            }
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, imm: (sub_op << 24) | elem_idx, .. });
            return WasmError.Ok;
        },
        OP_FC_TABLE_COPY => {
            let dst_t, ok_dt = decode_u32_leb(code, ip);
            let src_t, ok_st = decode_u32_leb(code, ip);
            let dt_i: i64 = dst_t;
            let st_i: i64 = src_t;
            guard ok_dt && ok_st && dt_i < mod.tables.len && st_i < mod.tables.len else {
                return WasmError.ValidationFailed;
            }
            guard mod.tables[dt_i].elem_type == mod.tables[st_i].elem_type else {
                return WasmError.TypeValidationFailed;
            }
            return emit_bulk3(mod, st, (sub_op << 24) | (dst_t << 4) | src_t);
        },
        OP_FC_TABLE_GROW, OP_FC_TABLE_SIZE, OP_FC_TABLE_FILL => {
            let tbl_idx, ok_ti = decode_u32_leb(code, ip);
            let ti: i64 = tbl_idx;
            guard ok_ti && ti < mod.tables.len else { return WasmError.ValidationFailed; }
            let elem_vt = mod.tables[ti].elem_type;
            if sub_op == OP_FC_TABLE_SIZE {
                let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
                return emit_push(mod, st, IrInstr { op: IrOp.BulkOp, r0: dst, imm: (sub_op << 24) | tbl_idx, .. }, ValType.I32);
            }
            if sub_op == OP_FC_TABLE_GROW {
                return emit_binary_op(mod, st, IrOp.BulkOp, elem_vt, ValType.I32, ValType.I32, (sub_op << 24) | tbl_idx);
            }
            return emit_bulk3(mod, st, (sub_op << 24) | tbl_idx, ValType.I32, elem_vt);
        },
        _ => { return WasmError.ValidationFailed; },
    }
}

fn compile_fd_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }
    mod.uses_v128 = true;

    if sub_op == OP_SIMD_V128_LOAD || sub_op == OP_SIMD_V128_STORE {
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        let align, ok_a = decode_u32_leb(code, ip);
        let offset, ok_o = decode_u32_leb(code, ip);
        guard ok_a && ok_o && align <= 4 else { return WasmError.ValidationFailed; }
        if sub_op == OP_SIMD_V128_LOAD {
            return emit_unary_op(mod, st, IrOp.V128Load, ValType.I32, ValType.V128, offset);
        }
        let base_v, val_v, ok = pop2_typed(st, ValType.I32, ValType.V128);
        guard ok else { return WasmError.TypeValidationFailed; }
        if !cur_dead(st) {
            let base_d = st.vstack.len;
            let r_base = ensure_in_reg(mod, st, base_v, base_d);
            let r_val = ensure_in_reg(mod, st, val_v, base_d + 1);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.V128Store, r1: r_base, r2: r_val, imm: offset, .. });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_V128_CONST {
        let p = ip;
        guard p >= 0 && p <= code.len - 16 else { return WasmError.ValidationFailed; }
        let lo = core::read_le_u64(code, p);
        let hi = core::read_le_u64(code, p + 8);
        ip = p + 16;
        guard push_vslot(st, VSlot { kind: VK_CONST128, vt: ValType.V128, bits: lo, bits_hi: hi, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    return match sub_op {
        OP_SIMD_I8X16_SPLAT, OP_SIMD_I16X8_SPLAT, OP_SIMD_I32X4_SPLAT =>
            emit_unary_op(mod, st, IrOp.SimdOp, ValType.I32, ValType.V128, sub_op),
        OP_SIMD_I64X2_SPLAT => emit_unary_op(mod, st, IrOp.SimdOp, ValType.I64, ValType.V128, sub_op),
        OP_SIMD_V128_NOT => emit_unary_op(mod, st, IrOp.SimdOp, ValType.V128, ValType.V128, sub_op),
        OP_SIMD_I8X16_BITMASK => emit_unary_op(mod, st, IrOp.SimdOp, ValType.V128, ValType.I32, sub_op),
        OP_SIMD_I8X16_EQ, OP_SIMD_I8X16_NE, OP_SIMD_V128_AND, OP_SIMD_V128_ANDNOT, OP_SIMD_V128_OR, OP_SIMD_V128_XOR,
        OP_SIMD_I8X16_ADD, OP_SIMD_I8X16_SUB, OP_SIMD_I32X4_ADD, OP_SIMD_I32X4_SUB, OP_SIMD_I64X2_ADD,
        OP_SIMD_I64X2_SUB => emit_binary_op(mod, st, IrOp.SimdOp, ValType.V128, ValType.V128, ValType.V128, sub_op),
        _ => WasmError.ValidationFailed,
    };
}

fn compile_memory_op(mod: Module&, st: CompState&, op: u8, code: const u8[:], ip: i64&) -> WasmError {
    guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
    let align, ok_a = decode_u32_leb(code, ip);
    let offset, ok_o = decode_u32_leb(code, ip);
    guard ok_a && ok_o && align <= mem_natural_align_log2(op) else { return WasmError.ValidationFailed; }

    let lidx = st.last_dst_ir;
    if op >= OP_I32_STORE && op <= OP_I64_STORE32 {
        let val_vt = match op {
            OP_I64_STORE, OP_I64_STORE8, OP_I64_STORE16, OP_I64_STORE32 => ValType.I64,
            OP_F32_STORE => ValType.F32,
            OP_F64_STORE => ValType.F64,
            _ => ValType.I32,
        };
        let base_v, val_v, ok = pop2_typed(st, ValType.I32, val_vt);
        guard ok else { return WasmError.TypeValidationFailed; }
        guard !cur_dead(st) else { return WasmError.Ok; }
        let base_d = st.vstack.len;
        let can_fuse_add = offset == 0 && base_v.kind == VK_TEMP && is_last_ir(lidx, mod.ir.len)
            && mod.ir[lidx].op == IrOp.I32AddImm && mod.ir[lidx].r0 == base_v.reg;
        if op == OP_I32_STORE8 && val_v.kind == VK_CONST32 {
            if can_fuse_add && lidx >= 0 && lidx < mod.ir.len {
                let prev = mod.ir[lidx];
                mod.ir[lidx] = IrInstr {
                    op: IrOp.I32Store8ImmAdd, r0: (val_v.bits & 0xFF) as! u8, r1: prev.r1, imm: prev.imm, ..
                };
                clear_peephole(st);
                return WasmError.Ok;
            }
            let r_base = ensure_in_reg(mod, st, base_v, base_d);
            let _ = emit_ir(mod, st, IrInstr {
                op: IrOp.I32Store8Imm, r0: (val_v.bits & 0xFF) as! u8, r1: r_base, imm: offset, ..
            });
            return WasmError.Ok;
        }
        if (op == OP_I32_STORE || op == OP_F32_STORE) && can_fuse_add && lidx >= 0 && lidx < mod.ir.len
            && (val_v.kind == VK_LOCAL || val_v.kind == VK_TEMP) && val_v.reg != base_v.reg
        {
            let prev = mod.ir[lidx];
            mod.ir[lidx] = IrInstr {
                op: IrOp.I32StoreAdd, r1: prev.r1, r2: val_v.reg, imm: prev.imm, ..
            };
            clear_peephole(st);
            return WasmError.Ok;
        }
        let r_base = ensure_in_reg(mod, st, base_v, base_d);
        let r_val = ensure_in_reg(mod, st, val_v, base_d + 1);
        let ir_op = match op {
            OP_I32_STORE, OP_F32_STORE => IrOp.I32Store,
            OP_I64_STORE, OP_F64_STORE => IrOp.I64Store,
            OP_I32_STORE8 => IrOp.I32Store8,
            OP_I32_STORE16 => IrOp.I32Store16,
            OP_I64_STORE8 => IrOp.I64Store8,
            OP_I64_STORE16 => IrOp.I64Store16,
            _ => IrOp.I64Store32,
        };
        let _ = emit_ir(mod, st, IrInstr { op: ir_op, r1: r_base, r2: r_val, imm: offset, .. });
        return WasmError.Ok;
    }

    let load_vt = match op {
        OP_I64_LOAD, OP_I64_LOAD8_S, OP_I64_LOAD8_U, OP_I64_LOAD16_S, OP_I64_LOAD16_U, OP_I64_LOAD32_S,
        OP_I64_LOAD32_U => ValType.I64,
        OP_F32_LOAD => ValType.F32,
        OP_F64_LOAD => ValType.F64,
        _ => ValType.I32,
    };
    let base_v, ok = pop_typed(st, ValType.I32);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: load_vt, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let dst = home_slot(st, base_d);
    if (op == OP_I32_LOAD8_U || op == OP_I32_LOAD || op == OP_F32_LOAD) && offset == 0
        && base_v.kind == VK_TEMP && is_last_ir(lidx, mod.ir.len)
        && mod.ir[lidx].op == IrOp.I32AddImm && mod.ir[lidx].r0 == base_v.reg
    {
        let prev = mod.ir[lidx];
        let fused = if op == OP_I32_LOAD8_U { IrOp.I32Load8UAdd } else { IrOp.I32LoadAdd };
        return finish_fused(mod, st, IrInstr { op: fused, r0: dst, r1: prev.r1, imm: prev.imm, .. }, load_vt);
    }
    let r_base = ensure_in_reg(mod, st, base_v, base_d);
    let ir_op = match op {
        OP_I32_LOAD => IrOp.I32Load,
        OP_I64_LOAD => IrOp.I64Load,
        OP_F32_LOAD => IrOp.F32Load,
        OP_F64_LOAD => IrOp.F64Load,
        OP_I32_LOAD8_S => IrOp.I32Load8S,
        OP_I32_LOAD8_U => IrOp.I32Load8U,
        OP_I32_LOAD16_S => IrOp.I32Load16S,
        OP_I32_LOAD16_U => IrOp.I32Load16U,
        OP_I64_LOAD8_S => IrOp.I64Load8S,
        OP_I64_LOAD8_U => IrOp.I64Load8U,
        OP_I64_LOAD16_S => IrOp.I64Load16S,
        OP_I64_LOAD16_U => IrOp.I64Load16U,
        OP_I64_LOAD32_S => IrOp.I64Load32S,
        _ => IrOp.I64Load32U,
    };
    return emit_push(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_base, imm: offset, .. }, load_vt);
}

fn pop_call_params(mod: const Module&, st: CompState&, ft: FuncType, arg_start: i64&) -> bool {
    let p_cnt: i64 = ft.param_len;
    let ps_i:  i64 = ft.param_start;
    let p_end = ps_i + p_cnt;
    guard ps_i >= 0 && ps_i <= p_end && p_end <= mod.type_vals.len else { return false; }
    let pvals = mod.type_vals[ps_i..p_end];
    if !cur_unreach(st) {
        let base = cur_base_depth(st);
        let vlen = st.vstack.len;
        guard vlen >= base + p_cnt else { return false; }
        let start = vlen - p_cnt;
        guard start >= 0 && start <= vlen else { return false; }
        for &v, j in st.vstack[start..vlen] {
            if !v.poly && v.vt != pvals[j] { return false; }
        }
        arg_start = start;
        return true;
    }
    for k in p_cnt {
        let _, ok = pop_typed(st, pvals[p_cnt - 1 - k]);
        guard ok else { return false; }
    }
    arg_start = st.vstack.len;
    return true;
}

fn compile_call(mod: Module&, st: CompState&, target_func: u32) -> WasmError {
    guard target_func < st.total_funcs else { return WasmError.ValidationFailed; }
    let type_idx = if target_func < mod.import_func_count {
        let ii: i64 = target_func;
        guard ii < mod.import_funcs.len else { return WasmError.ValidationFailed; }
        mod.import_funcs[ii].type_idx
    } else {
        let fi: i64 = target_func - mod.import_func_count;
        guard fi < mod.funcs.len else { return WasmError.ValidationFailed; }
        mod.funcs[fi].type_idx
    };
    let ti: i64 = type_idx;
    guard ti < mod.types.len else { return WasmError.ValidationFailed; }
    let ft = mod.types[ti];
    var arg_start: i64 = 0;
    guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }

    var call_base: u8 = 0;
    if !cur_dead(st) {
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        call_base = home_slot(st, arg_start);
        let cb_i: i64 = call_base;
        guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        let arg_end = arg_start + p_cnt;
        guard arg_start >= 0 && arg_start <= arg_end && arg_end <= st.vstack.len else {
            return WasmError.ValidationFailed;
        }
        for j in p_cnt {
            emit_move_to(mod, st, call_base + (j as! u8), st.vstack[arg_start + j]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        if target_func < mod.import_func_count {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.CallImport, r0: call_base, r1: fuel, imm: target_func, .. });
        } else {
            let callee_idx = target_func - mod.import_func_count;
            let ci: i64 = callee_idx;
            guard ci < mod.funcs.len else { return WasmError.ValidationFailed; }
            let callee_total = p_cnt + mod.funcs[ci].total_locals;
            let call_op = if st.ext_locals || callee_total > 192 { IrOp.CallExt } else { IrOp.CallInternal };
            let _ = emit_ir(mod, st, IrInstr { op: call_op, r0: call_base, r1: fuel, imm: callee_idx, .. });
        }
    }
    return push_call_results(mod, st, ft, call_base, arg_start);
}

fn compile_call_indirect(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let type_idx, ok_ti = decode_u32_leb(code, ip);
    let tbl_idx, ok_tb = decode_u32_leb(code, ip);
    let ti: i64 = type_idx;
    let tb: i64 = tbl_idx;
    guard ok_ti && ok_tb && ti < mod.types.len && tb < mod.tables.len else {
        return WasmError.ValidationFailed;
    }
    guard mod.tables[tb].elem_type == ValType.FuncRef else { return WasmError.TypeValidationFailed; }
    let elem_v, ok_e = pop_typed(st, ValType.I32);
    guard ok_e else { return WasmError.TypeValidationFailed; }
    let ft = mod.types[ti];
    var arg_start: i64 = 0;
    guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }
    var call_base: u8 = 0;
    if !cur_dead(st) {
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        call_base = home_slot(st, arg_start);
        let cb_i: i64 = call_base;
        guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        let r_elem = ensure_in_reg(mod, st, elem_v, st.vstack.len);
        let arg_end = arg_start + p_cnt;
        guard arg_start >= 0 && arg_start <= arg_end && arg_end <= st.vstack.len else {
            return WasmError.ValidationFailed;
        }
        for j in p_cnt {
            emit_move_to(mod, st, call_base + (j as! u8), st.vstack[arg_start + j]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        let enc_imm = (tbl_idx << 24) | (type_idx & 0x00FFFFFF);
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.CallIndirect, r0: call_base, r1: r_elem, r2: fuel, imm: enc_imm });
    }
    return push_call_results(mod, st, ft, call_base, arg_start);
}

fn compile_select(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, is_typed: bool) -> WasmError {
    var forced_vt = ValType.EmptyBlock;
    if is_typed {
        let cnt, ok_c = decode_u32_leb(code, ip);
        let p = ip;
        guard ok_c && cnt == 1 && p >= 0 && p < code.len else { return WasmError.ValidationFailed; }
        let vt, ok_vt = parse_val_type(code[p]);
        ip = p + 1;
        guard ok_vt && vt != ValType.EmptyBlock else { return WasmError.ValidationFailed; }
        forced_vt = vt;
    }
    let c_v, ok1 = pop_typed(st, ValType.I32);
    guard ok1 else { return WasmError.TypeValidationFailed; }
    var v1 = VSlot { .. };
    var v2 = VSlot { .. };
    var res_vt = forced_vt;
    var res_poly = false;
    if is_typed {
        let a, b, ok23 = pop2_typed(st, forced_vt, forced_vt);
        guard ok23 else { return WasmError.TypeValidationFailed; }
        v1 = a;
        v2 = b;
    } else {
        let b, ok2 = pop_any(st);
        let a, ok3 = pop_any(st);
        guard ok2 && ok3 else { return WasmError.TypeValidationFailed; }
        if !a.poly && (a.vt == ValType.FuncRef || a.vt == ValType.ExternRef) {
            return WasmError.TypeValidationFailed;
        }
        if !b.poly && (b.vt == ValType.FuncRef || b.vt == ValType.ExternRef) {
            return WasmError.TypeValidationFailed;
        }
        if !a.poly && !b.poly && a.vt != b.vt { return WasmError.TypeValidationFailed; }
        v1 = a;
        v2 = b;
        if !a.poly { res_vt = a.vt; }
        else if !b.poly { res_vt = b.vt; }
        else { res_poly = true; }
    }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: res_vt, poly: res_poly, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let r_v1 = ensure_in_reg(mod, st, v1, base_d);
    let r_v2 = ensure_in_reg(mod, st, v2, base_d + 1);
    let r_c = ensure_in_reg(mod, st, c_v, base_d + 2);
    let dst = home_slot(st, base_d);
    return emit_push(mod, st, IrInstr { op: IrOp.Select, r0: dst, r1: r_v1, r2: r_v2, imm: r_c }, res_vt);
}

fn compile_local_set_tee(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, is_tee: bool) -> WasmError {
    let l_idx, ok_l = decode_u32_leb(code, ip);
    let li: i64 = l_idx;
    let lvt, ok_vt = lookup_local_type(mod, st, li);
    guard ok_l && ok_vt else { return WasmError.ValidationFailed; }
    let val, ok = pop_typed(st, lvt);
    guard ok else { return WasmError.TypeValidationFailed; }
    if st.ext_locals {
        if !cur_dead(st) {
            let r_val = ensure_in_reg(mod, st, val, st.vstack.len);
            let _ = emit_ir(mod, st, IrInstr { imm: (MAX_FRAME_SLOTS + li) as! u32, op: IrOp.LocalSetExt, r1: r_val, .. });
            if is_tee {
                guard push_vslot(st, VSlot { kind: VK_TEMP, vt: lvt, reg: r_val, .. }) else { return WasmError.ValidationFailed; }
            }
        } else if is_tee {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: lvt, reg: 0, .. }) else { return WasmError.ValidationFailed; }
        }
        return WasmError.Ok;
    }
    let k = l_idx as! u8;
    if !cur_dead(st) {
        let preserved = preserve_local(mod, st, k, st.vstack.len);
        let lidx = st.last_dst_ir;
        if !preserved && val.kind == VK_TEMP && is_last_ir(lidx, mod.ir.len) && mod.ir[lidx].r0 == val.reg {
            mod.ir[lidx].r0 = k;
            st.last_dst_ir = -1;
            st.last_cmp_ir = -1;
            st.last_tee_ir = lidx;
        } else {
            emit_move_to(mod, st, k, val);
        }
    }
    if is_tee {
        guard push_vslot(st, VSlot { kind: VK_LOCAL, vt: lvt, reg: k, .. }) else { return WasmError.ValidationFailed; }
    }
    return WasmError.Ok;
}

fn compile_const_or_ref(mod: const Module&, st: CompState&, code: const u8[:], ip: i64&, op: u8) -> WasmError {
    var kind: u8 = VK_CONST32;
    var vt = ValType.I32;
    var bits: u64 = 0;
    match op {
        OP_I32_CONST => {
            let val, ok_v = decode_i32_leb(code, ip);
            guard ok_v else { return WasmError.ValidationFailed; }
            bits = val as! u32;
        },
        OP_I64_CONST => {
            let val, ok_v = decode_i64_leb(code, ip);
            guard ok_v else { return WasmError.ValidationFailed; }
            kind = VK_CONST64; vt = ValType.I64; bits = val as! u64;
        },
        OP_F32_CONST => {
            let p = ip;
            guard p >= 0 && p <= code.len - 4 else { return WasmError.ValidationFailed; }
            vt = ValType.F32; bits = core::read_le_u32(code, p); ip = p + 4;
        },
        OP_F64_CONST => {
            let p = ip;
            guard p >= 0 && p <= code.len - 8 else { return WasmError.ValidationFailed; }
            kind = VK_CONST64; vt = ValType.F64; bits = core::read_le_u64(code, p); ip = p + 8;
        },
        OP_REF_NULL => {
            let p = ip;
            guard p >= 0 && p < code.len else { return WasmError.ValidationFailed; }
            let rvt, ok_vt = parse_val_type(code[p]);
            ip = p + 1;
            guard ok_vt && (rvt == ValType.FuncRef || rvt == ValType.ExternRef) else { return WasmError.ValidationFailed; }
            vt = rvt; bits = REF_NULL_BITS;
        },
        _ => {
            let f_idx, ok_f = decode_u32_leb(code, ip);
            guard ok_f && f_idx < st.total_funcs && f_idx < mod.func_declared.len
                && mod.func_declared[f_idx as i64]
            else {
                return WasmError.ValidationFailed;
            }
            vt = ValType.FuncRef; bits = f_idx;
        },
    }
    guard push_vslot(st, VSlot { kind: kind, vt: vt, bits: bits, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn compile_non_ctrl_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, op: u8) -> WasmError {
    if op >= OP_I32_LOAD && op <= OP_I64_STORE32 { return compile_memory_op(mod, st, op, code, ip); }
    if op >= OP_I32_EQZ && op <= OP_I64_EXTEND32_S { return compile_numeric_op(mod, st, op); }

    match op {
        OP_UNREACHABLE => {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.TrapUnreach, .. });
            mark_unreachable(st);
            return WasmError.Ok;
        },
        OP_NOP => { return WasmError.Ok; },
        OP_RETURN => {
            guard st.ctrl.len > 0 else { return WasmError.ValidationFailed; }
            let func_f = st.ctrl[0];
            guard validate_ctrl_types(mod, st, func_f, false, false) else { return WasmError.TypeValidationFailed; }
            if !cur_dead(st) {
                let fuel = ir_fuel_byte(st.block_ops);
                st.block_ops = 0;
                guard emit_return_epilogue(mod, st, func_f.results_arity, fuel) else {
                    return WasmError.ValidationFailed;
                }
            }
            mark_unreachable(st);
            return WasmError.Ok;
        },
        OP_BR, OP_BR_IF => {
            let depth, ok_d = decode_u32_leb(code, ip);
            guard ok_d && depth < st.ctrl.len else { return WasmError.ValidationFailed; }
            return compile_branch(mod, st, depth, op == OP_BR_IF);
        },
        OP_BR_TABLE => { return compile_br_table(mod, st, code, ip); },
        OP_CALL => {
            let f_idx, ok_f = decode_u32_leb(code, ip);
            guard ok_f && f_idx < st.total_funcs else { return WasmError.ValidationFailed; }
            return compile_call(mod, st, f_idx);
        },
        OP_CALL_INDIRECT => { return compile_call_indirect(mod, st, code, ip); },
        OP_DROP => {
            let _, ok = pop_any(st);
            guard ok else { return WasmError.TypeValidationFailed; }
            return WasmError.Ok;
        },
        OP_SELECT, OP_SELECT_TYPED => { return compile_select(mod, st, code, ip, op == OP_SELECT_TYPED); },
        OP_LOCAL_GET => {
            let l_idx, ok_l = decode_u32_leb(code, ip);
            let li: i64 = l_idx;
            let lvt, ok_vt = lookup_local_type(mod, st, li);
            guard ok_l && ok_vt else { return WasmError.ValidationFailed; }
            if st.ext_locals {
                let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
                let slot_off = (MAX_FRAME_SLOTS + li) as! u32;
                return emit_push(mod, st, IrInstr { op: IrOp.LocalGetExt, r0: dst, imm: slot_off, .. }, lvt);
            }
            guard push_vslot(st, VSlot { kind: VK_LOCAL, vt: lvt, reg: l_idx as! u8, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        },
        OP_LOCAL_SET, OP_LOCAL_TEE => { return compile_local_set_tee(mod, st, code, ip, op == OP_LOCAL_TEE); },
        OP_GLOBAL_GET => {
            let g_idx, ok_g = decode_u32_leb(code, ip);
            let gi: i64 = g_idx;
            guard ok_g && gi < mod.globals.len else { return WasmError.ValidationFailed; }
            let gvt = mod.globals[gi].global_type.val_type;
            let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
            return emit_push(mod, st, IrInstr { op: IrOp.GlobalGet, r0: dst, imm: g_idx, .. }, gvt);
        },
        OP_GLOBAL_SET => {
            let g_idx, ok_g = decode_u32_leb(code, ip);
            let gi: i64 = g_idx;
            guard ok_g && gi < mod.globals.len && mod.globals[gi].global_type.is_mut else {
                return WasmError.ValidationFailed;
            }
            let gvt = mod.globals[gi].global_type.val_type;
            let val, ok = pop_typed(st, gvt);
            guard ok else { return WasmError.TypeValidationFailed; }
            if !cur_dead(st) {
                let r_v = ensure_in_reg(mod, st, val, st.vstack.len);
                let _ = emit_ir(mod, st, IrInstr { op: IrOp.GlobalSet, r1: r_v, imm: g_idx, .. });
            }
            return WasmError.Ok;
        },
        OP_TABLE_GET, OP_TABLE_SET => {
            let tbl_idx, ok_t = decode_u32_leb(code, ip);
            let ti: i64 = tbl_idx;
            guard ok_t && ti < mod.tables.len else { return WasmError.ValidationFailed; }
            let elem_vt = mod.tables[ti].elem_type;
            if op == OP_TABLE_GET { return emit_unary_op(mod, st, IrOp.TableGet, ValType.I32, elem_vt, tbl_idx); }
            let iv, rv, ok = pop2_typed(st, ValType.I32, elem_vt);
            guard ok else { return WasmError.TypeValidationFailed; }
            if !cur_dead(st) {
                let base_d = st.vstack.len;
                let r_i = ensure_in_reg(mod, st, iv, base_d);
                let r_r = ensure_in_reg(mod, st, rv, base_d + 1);
                let _ = emit_ir(mod, st, IrInstr { op: IrOp.TableSet, r1: r_i, r2: r_r, imm: tbl_idx, .. });
            }
            return WasmError.Ok;
        },
        OP_MEMORY_SIZE, OP_MEMORY_GROW => {
            let p = ip;
            guard mod.memories.len > 0 && p >= 0 && p < code.len && code[p] == 0x00 else {
                return WasmError.ValidationFailed;
            }
            ip = p + 1;
            if op == OP_MEMORY_SIZE {
                let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
                return emit_push(mod, st, IrInstr { op: IrOp.MemorySize, r0: dst, .. }, ValType.I32);
            }
            return emit_unary_op(mod, st, IrOp.MemoryGrow, ValType.I32, ValType.I32);
        },
        OP_I32_CONST, OP_I64_CONST, OP_F32_CONST, OP_F64_CONST, OP_REF_NULL, OP_REF_FUNC => {
            return compile_const_or_ref(mod, st, code, ip, op);
        },
        OP_REF_IS_NULL => {
            let v, ok = pop_any(st);
            guard ok && (v.poly || v.vt == ValType.FuncRef || v.vt == ValType.ExternRef) else {
                return WasmError.TypeValidationFailed;
            }
            let depth = st.vstack.len;
            let r_v = ensure_in_reg(mod, st, v, depth);
            let dst = if cur_dead(st) { 0 } else { home_slot(st, depth) };
            return emit_push(mod, st, IrInstr { op: IrOp.RefIsNull, r0: dst, r1: r_v, .. }, ValType.I32);
        },
        OP_PREFIX_FC => { return compile_fc_op(mod, st, code, ip); },
        OP_PREFIX_FD => { return compile_fd_op(mod, st, code, ip); },
        _ => { return WasmError.ValidationFailed; },
    }
}
