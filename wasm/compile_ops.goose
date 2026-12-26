// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// WebAssembly 1.0/2.0 calls, locals, globals, tables, refs, memory, bulk (0xFC), and SIMD (0xFD) lowering to IR.
namespace gosling;

import std;
import core.math;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .module;
import .ir_builder;
import .compile_ctrl;
import .compile_numeric;
import .compile_simd;
import .compile_atomics;

fn compile_memory_op(
    ir:       IrInstr[>..<]&,
    const64:  u64[>..]&,
    memories: const MemoryType[:],
    st:       CompState&,
    op:       u8,
    code:     const u8[:],
    ip:       i64&,
) -> WasmError {
    let mem_idx, offset64, is_m64, ok_ma = decode_memarg(memories, code, ip, mem_natural_align_log2(op));
    guard ok_ma else { return WasmError.ValidationFailed; }
    let addr_vt = if is_m64 { ValType.I64 } else { ValType.I32 };
    let offset = offset64 as! u32;

    let lidx = st.last_dst_ir;
    if op >= OP_I32_STORE && op <= OP_I64_STORE32 {
        let val_vt = match op {
            OP_I64_STORE, OP_I64_STORE8, OP_I64_STORE16, OP_I64_STORE32 => ValType.I64,
            OP_F32_STORE => ValType.F32,
            OP_F64_STORE => ValType.F64,
            _ => ValType.I32,
        };
        let base_v, val_v, ok = pop2_typed(st, addr_vt, val_vt);
        guard ok else { return WasmError.TypeValidationFailed; }
        guard !cur_dead(st) else { return WasmError.Ok; }
        let base_d = st.vstack.len;
        if is_m64 {
            let r_base = ensure_in_reg(ir, const64, st, base_v, base_d);
            let r_val = ensure_in_reg(ir, const64, st, val_v, base_d + 1);
            let tag = (((mem_idx & 0xF) << 4) | (op - OP_I32_STORE)) as! u8;
            let cidx = add_const64(const64, offset64);
            let _ = emit_ir(ir, st, IrInstr { op: IrOp.MemStore64, r0: tag, r1: r_base, r2: r_val, imm: cidx });
            return WasmError.Ok;
        }
        if mem_idx > 0 {
            let r_base = ensure_in_reg(ir, const64, st, base_v, base_d);
            let r_val = ensure_in_reg(ir, const64, st, val_v, base_d + 1);
            let tag = (((mem_idx & 0xF) << 4) | (op - OP_I32_STORE)) as! u8;
            let _ = emit_ir(ir, st, IrInstr { op: IrOp.MemStoreIdx, r0: tag, r1: r_base, r2: r_val, imm: offset });
            return WasmError.Ok;
        }
        // Invariant(peephole-add-fusion): Fuses a preceding I32AddImm into store-add only when !st.for_linking, offset == 0, and lidx == ir.len - 1; I32StoreAdd also requires val_v.reg != base_v.reg (I32Store8ImmAdd fuses when val_v.kind == VK_CONST32).
        // Cost: dropped memarg offsets, corrupted store values when value aliases address temp, or stale rewritten IR.
        var can_fuse_add = false;
        if !st.for_linking && offset == 0 && base_v.kind == VK_TEMP && lidx >= 0 && lidx < ir.len && lidx == ir.len - 1 {
            let prev_chk = ir[lidx];
            can_fuse_add = prev_chk.op == IrOp.I32AddImm && prev_chk.r0 == base_v.reg;
        }
        if !st.for_linking && op == OP_I32_STORE8 && val_v.kind == VK_CONST32 {
            if can_fuse_add && lidx >= 0 && lidx < ir.len {
                let prev = ir[lidx];
                ir[lidx] = IrInstr {
                    op: IrOp.I32Store8ImmAdd, r0: (val_v.bits & 0xFF) as! u8, r1: prev.r1, imm: prev.imm, ..
                };
                clear_peephole(st);
                return WasmError.Ok;
            }
            let r_base = ensure_in_reg(ir, const64, st, base_v, base_d);
            let _ = emit_ir(ir, st, IrInstr {
                op: IrOp.I32Store8Imm, r0: (val_v.bits & 0xFF) as! u8, r1: r_base, imm: offset, ..
            });
            return WasmError.Ok;
        }
        if !st.for_linking && (op == OP_I32_STORE || op == OP_F32_STORE) && can_fuse_add && lidx >= 0 && lidx < ir.len
            && (val_v.kind == VK_LOCAL || val_v.kind == VK_TEMP) && val_v.reg != base_v.reg
        {
            let prev = ir[lidx];
            ir[lidx] = IrInstr {
                op: IrOp.I32StoreAdd, r1: prev.r1, r2: val_v.reg, imm: prev.imm, ..
            };
            clear_peephole(st);
            return WasmError.Ok;
        }
        let r_base = ensure_in_reg(ir, const64, st, base_v, base_d);
        let r_val = ensure_in_reg(ir, const64, st, val_v, base_d + 1);
        let ir_op = match op {
            OP_I32_STORE, OP_F32_STORE => IrOp.I32Store,
            OP_I64_STORE, OP_F64_STORE => IrOp.I64Store,
            OP_I32_STORE8 => IrOp.I32Store8,
            OP_I32_STORE16 => IrOp.I32Store16,
            OP_I64_STORE8 => IrOp.I64Store8,
            OP_I64_STORE16 => IrOp.I64Store16,
            _ => IrOp.I64Store32,
        };
        let _ = emit_ir(ir, st, IrInstr { op: ir_op, r1: r_base, r2: r_val, imm: offset, .. });
        return WasmError.Ok;
    }

    let load_vt = match op {
        OP_I64_LOAD, OP_I64_LOAD8_S, OP_I64_LOAD8_U, OP_I64_LOAD16_S, OP_I64_LOAD16_U, OP_I64_LOAD32_S,
        OP_I64_LOAD32_U => ValType.I64,
        OP_F32_LOAD => ValType.F32,
        OP_F64_LOAD => ValType.F64,
        _ => ValType.I32,
    };
    let base_v, ok = pop_typed(st, addr_vt);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: load_vt, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let dst = home_slot(st, base_d);
    if is_m64 {
        let r_base = ensure_in_reg(ir, const64, st, base_v, base_d);
        let tag = (((mem_idx & 0xF) << 4) | (op - OP_I32_LOAD)) as! u8;
        let cidx = add_const64(const64, offset64);
        return emit_push(ir, st, IrInstr { op: IrOp.MemLoad64, r0: dst, r1: r_base, r2: tag, imm: cidx }, load_vt);
    }
    if mem_idx > 0 {
        let r_base = ensure_in_reg(ir, const64, st, base_v, base_d);
        let tag = (((mem_idx & 0xF) << 4) | (op - OP_I32_LOAD)) as! u8;
        return emit_push(ir, st, IrInstr { op: IrOp.MemLoadIdx, r0: dst, r1: r_base, r2: tag, imm: offset }, load_vt);
    }
    if !st.for_linking && (op == OP_I32_LOAD8_U || op == OP_I32_LOAD || op == OP_F32_LOAD) && offset == 0
        && base_v.kind == VK_TEMP && lidx >= 0 && lidx < ir.len && lidx == ir.len - 1
    {
        let prev = ir[lidx];
        if prev.op == IrOp.I32AddImm && prev.r0 == base_v.reg {
            let fused = if op == OP_I32_LOAD8_U { IrOp.I32Load8UAdd } else { IrOp.I32LoadAdd };
            return finish_fused(ir, st, IrInstr { op: fused, r0: dst, r1: prev.r1, imm: prev.imm, .. }, load_vt);
        }
    }
    let r_base = ensure_in_reg(ir, const64, st, base_v, base_d);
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
    return emit_push(ir, st, IrInstr { op: ir_op, r0: dst, r1: r_base, imm: offset, .. }, load_vt);
}

fn pop_call_params(mod: const Module&, st: CompState&, ft: FuncType, arg_start: i64&) -> bool {
    let p_cnt: i64 = ft.param_len;
    let ps_i:  i64 = ft.param_start;
    let p_end = ps_i + p_cnt;
    guard ps_i >= 0 && ps_i <= p_end && p_end <= mod.type_vals.len && p_end <= mod.type_quals.len else { return false; }
    let pvals = mod.type_vals[ps_i..p_end];
    let pquals = mod.type_quals[ps_i..p_end];
    guard pvals.len == p_cnt && pquals.len == p_cnt else { return false; }
    if !cur_unreach(st) {
        let base = cur_base_depth(st);
        let vlen = st.vstack.len;
        guard vlen >= base + p_cnt else { return false; }
        let start = vlen - p_cnt;
        guard start >= 0 && start <= vlen else { return false; }
        let vslice = st.vstack[start..vlen];
        guard vslice.len == pvals.len else { return false; }
        for j in vslice.len {
            let v = vslice[j];
            if !v.poly && !ref_type_matches(mod, v.vt, v.rq, pvals[j], pquals[j]) { return false; }
        }
        arg_start = start;
        return true;
    }
    for k in p_cnt {
        let pidx = p_cnt - 1 - k;
        guard pidx >= 0 && pidx < pvals.len && pidx < pquals.len else { return false; }
        let _, ok = pop_typed_rq(mod, st, pvals[pidx], pquals[pidx]);
        guard ok else { return false; }
    }
    arg_start = st.vstack.len;
    return true;
}

fn compile_call(mod: Module&, st: CompState&, target_func: u32) -> WasmError {
    guard target_func < st.total_funcs else { return WasmError.ValidationFailed; }
    let type_idx = if target_func < mod.import_func_count {
        let ii: i64 = target_func;
        guard ii >= 0 && ii < mod.import_funcs.len else { return WasmError.ValidationFailed; }
        mod.import_funcs[ii].type_idx
    } else {
        let fi: i64 = target_func - mod.import_func_count;
        guard fi >= 0 && fi < mod.funcs.len else { return WasmError.ValidationFailed; }
        mod.funcs[fi].type_idx
    };
    let ti: i64 = type_idx;
    guard ti >= 0 && ti < mod.types.len else { return WasmError.ValidationFailed; }
    let ft = mod.types[ti];
    var arg_start: i64 = 0;
    guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }

    var call_base: u8 = 0;
    if !cur_dead(st) {
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        call_base = home_slot(st, arg_start);
        let cb_i: i64 = call_base;
        // Defense(frame-window-bound): Checks call_base + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS before emitting argument moves into the 256-slot frame window.
        // Cost: out-of-window register writes and broken BCE assumptions during callee argument or result marshaling.
        guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        let arg_end = arg_start + p_cnt;
        guard arg_start >= 0 && arg_start <= arg_end && arg_end <= st.vstack.len else {
            return WasmError.ValidationFailed;
        }
        for j in p_cnt {
            let ai = arg_start + j;
            guard ai >= 0 && ai < st.vstack.len else { return WasmError.ValidationFailed; }
            emit_move_to(mod.ir, mod.const64, st, call_base + (j as! u8), st.vstack[ai]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        if target_func < mod.import_func_count {
            let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.CallImport, r0: call_base, r1: fuel, imm: target_func, .. });
        } else {
            let callee_idx = target_func - mod.import_func_count;
            let ci: i64 = callee_idx;
            guard ci >= 0 && ci < mod.funcs.len else { return WasmError.ValidationFailed; }
            let callee_total = p_cnt + mod.funcs[ci].total_locals;
            // Invariant(ext-locals-threshold): Routes direct calls through CallExt when caller uses ext_locals or callee param plus local count exceeds 192.
            // Cost: CallInternal would overflow the 256-slot frame window during expression evaluation inside large functions.
            let call_op = if st.ext_locals || callee_total > 192 { IrOp.CallExt } else { IrOp.CallInternal };
            let _ = emit_ir(mod.ir, st, IrInstr { op: call_op, r0: call_base, r1: fuel, imm: callee_idx, .. });
        }
    }
    return push_call_results(mod, st, ft, call_base, arg_start);
}

fn compile_call_indirect(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let type_idx, ok_ti = decode_u32_leb(code, ip);
    let tbl_idx, ok_tb = decode_u32_leb(code, ip);
    let ti: i64 = type_idx;
    let tb: i64 = tbl_idx;
    guard ok_ti && ok_tb && ti >= 0 && ti < mod.types.len && tb >= 0 && tb < mod.tables.len else {
        return WasmError.ValidationFailed;
    }
    guard mod.tables[tb].elem_type == ValType.FuncRef else { return WasmError.TypeValidationFailed; }
    let idx_vt = if mod.tables[tb].limits.is_mem64 { ValType.I64 } else { ValType.I32 };
    let elem_v, ok_e = pop_typed(st, idx_vt);
    guard ok_e else { return WasmError.TypeValidationFailed; }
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
        let r_elem = ensure_in_reg(mod.ir, mod.const64, st, elem_v, st.vstack.len);
        let arg_end = arg_start + p_cnt;
        guard arg_start >= 0 && arg_start <= arg_end && arg_end <= st.vstack.len else {
            return WasmError.ValidationFailed;
        }
        for j in p_cnt {
            let ai = arg_start + j;
            guard ai >= 0 && ai < st.vstack.len else { return WasmError.ValidationFailed; }
            emit_move_to(mod.ir, mod.const64, st, call_base + (j as! u8), st.vstack[ai]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        let enc_imm = (tbl_idx << 24) | (type_idx & 0x00FFFFFF);
        let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.CallIndirect, r0: call_base, r1: r_elem, r2: fuel, imm: enc_imm });
    }
    return push_call_results(mod, st, ft, call_base, arg_start);
}

// Verifies callee's result types satisfy Wasm 3.0 subtyping against the enclosing function's return signature (`st.ctrl[0]`).
checkfree fn validate_tail_call_results(mod: const Module&, st: const CompState&, ft: FuncType) -> bool {
    guard st.ctrl.len > 0 else { return false; }
    let func_f = st.ctrl[0];
    let r_cnt: i64 = ft.result_len;
    guard r_cnt == func_f.results_arity else { return false; }
    let rs_i: i64 = ft.result_start;
    let r_end = rs_i + r_cnt;
    guard rs_i >= 0 && rs_i <= r_end && r_end <= mod.type_vals.len && r_end <= mod.type_quals.len else { return false; }
    let rvs = mod.type_vals[rs_i..r_end];
    let rqs = mod.type_quals[rs_i..r_end];
    guard rvs.len == r_cnt && rqs.len == r_cnt else { return false; }
    for j in r_cnt {
        if !ref_type_matches(mod, rvs[j], rqs[j], ctrl_result_vt(mod, func_f, j), ctrl_result_rq(mod, func_f, j)) {
            return false;
        }
    }
    return true;
}

fn compile_return_call(mod: Module&, st: CompState&, target_func: u32) -> WasmError {
    guard target_func < st.total_funcs else { return WasmError.ValidationFailed; }
    let type_idx = if target_func < mod.import_func_count {
        let ii: i64 = target_func;
        guard ii >= 0 && ii < mod.import_funcs.len else { return WasmError.ValidationFailed; }
        mod.import_funcs[ii].type_idx
    } else {
        let fi: i64 = target_func - mod.import_func_count;
        guard fi >= 0 && fi < mod.funcs.len else { return WasmError.ValidationFailed; }
        mod.funcs[fi].type_idx
    };
    let ti: i64 = type_idx;
    guard ti >= 0 && ti < mod.types.len else { return WasmError.ValidationFailed; }
    let ft = mod.types[ti];
    guard validate_tail_call_results(mod, st, ft) else { return WasmError.TypeValidationFailed; }
    var arg_start: i64 = 0;
    guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }

    if !cur_dead(st) {
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        let call_base = home_slot(st, arg_start);
        let cb_i: i64 = call_base;
        guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        let arg_end = arg_start + p_cnt;
        guard arg_start >= 0 && arg_start <= arg_end && arg_end <= st.vstack.len else {
            return WasmError.ValidationFailed;
        }
        for j in p_cnt {
            let ai = arg_start + j;
            guard ai >= 0 && ai < st.vstack.len else { return WasmError.ValidationFailed; }
            emit_move_to(mod.ir, mod.const64, st, call_base + (j as! u8), st.vstack[ai]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.ReturnCall, r0: call_base, r1: fuel, imm: target_func, .. });
    }
    mark_unreachable(st);
    return WasmError.Ok;
}

fn compile_return_call_indirect(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let type_idx, ok_ti = decode_u32_leb(code, ip);
    let tbl_idx, ok_tb = decode_u32_leb(code, ip);
    let ti: i64 = type_idx;
    let tb: i64 = tbl_idx;
    guard ok_ti && ok_tb && ti >= 0 && ti < mod.types.len && tb >= 0 && tb < mod.tables.len else {
        return WasmError.ValidationFailed;
    }
    guard mod.tables[tb].elem_type == ValType.FuncRef else { return WasmError.TypeValidationFailed; }
    let ft = mod.types[ti];
    guard validate_tail_call_results(mod, st, ft) else { return WasmError.TypeValidationFailed; }
    let idx_vt = if mod.tables[tb].limits.is_mem64 { ValType.I64 } else { ValType.I32 };
    let elem_v, ok_e = pop_typed(st, idx_vt);
    guard ok_e else { return WasmError.TypeValidationFailed; }
    var arg_start: i64 = 0;
    guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }

    if !cur_dead(st) {
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        let call_base = home_slot(st, arg_start);
        let cb_i: i64 = call_base;
        guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        let r_elem = ensure_in_reg(mod.ir, mod.const64, st, elem_v, st.vstack.len);
        let arg_end = arg_start + p_cnt;
        guard arg_start >= 0 && arg_start <= arg_end && arg_end <= st.vstack.len else {
            return WasmError.ValidationFailed;
        }
        for j in p_cnt {
            let ai = arg_start + j;
            guard ai >= 0 && ai < st.vstack.len else { return WasmError.ValidationFailed; }
            emit_move_to(mod.ir, mod.const64, st, call_base + (j as! u8), st.vstack[ai]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        let enc_imm = (tbl_idx << 24) | (type_idx & 0x00FFFFFF);
        let _ = emit_ir(
            mod.ir, st, IrInstr { op: IrOp.ReturnCallIndirect, r0: call_base, r1: r_elem, r2: fuel, imm: enc_imm },
        );
    }
    mark_unreachable(st);
    return WasmError.Ok;
}

fn compile_call_ref(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, is_tail: bool) -> WasmError {
    let type_idx, ok_ti = decode_u32_leb(code, ip);
    let ti: i64 = type_idx;
    guard ok_ti && ti >= 0 && ti < mod.types.len else { return WasmError.ValidationFailed; }
    let ft = mod.types[ti];
    if is_tail {
        guard validate_tail_call_results(mod, st, ft) else { return WasmError.TypeValidationFailed; }
    }
    let ref_v, ok_r = pop_typed_rq(mod, st, ValType.FuncRef, REFQ_CONCRETE | (type_idx & REFQ_IDX_MASK));
    guard ok_r else { return WasmError.TypeValidationFailed; }
    var arg_start: i64 = 0;
    guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }
    var call_base: u8 = 0;
    if !cur_dead(st) {
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        call_base = home_slot(st, arg_start);
        let cb_i: i64 = call_base;
        guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        let r_ref = ensure_in_reg(mod.ir, mod.const64, st, ref_v, st.vstack.len);
        let arg_end = arg_start + p_cnt;
        guard arg_start >= 0 && arg_start <= arg_end && arg_end <= st.vstack.len else {
            return WasmError.ValidationFailed;
        }
        for j in p_cnt {
            let ai = arg_start + j;
            guard ai >= 0 && ai < st.vstack.len else { return WasmError.ValidationFailed; }
            emit_move_to(mod.ir, mod.const64, st, call_base + (j as! u8), st.vstack[ai]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        let ir_op = if is_tail { IrOp.ReturnCallRef } else { IrOp.CallRef };
        let _ = emit_ir(mod.ir, st, IrInstr { op: ir_op, r0: call_base, r1: r_ref, r2: fuel, imm: type_idx });
    }
    if is_tail {
        mark_unreachable(st);
        return WasmError.Ok;
    }
    return push_call_results(mod, st, ft, call_base, arg_start);
}

fn compile_throw(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let tag_idx, ok_t = decode_u32_leb(code, ip);
    let tgi: i64 = tag_idx;
    guard ok_t && tgi >= 0 && tgi < mod.tags.len else { return WasmError.ValidationFailed; }
    let ti: i64 = mod.tags[tgi].type_idx;
    guard ti >= 0 && ti < mod.types.len else { return WasmError.ValidationFailed; }
    let ft = mod.types[ti];
    var arg_start: i64 = 0;
    guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }
    if !cur_dead(st) {
        let p_cnt: i64 = ft.param_len;
        let base = home_slot(st, arg_start);
        let base_i: i64 = base;
        guard base_i + p_cnt <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        let arg_end = arg_start + p_cnt;
        guard arg_start >= 0 && arg_start <= arg_end && arg_end <= st.vstack.len else {
            return WasmError.ValidationFailed;
        }
        for j in p_cnt {
            let ai = arg_start + j;
            guard ai >= 0 && ai < st.vstack.len else { return WasmError.ValidationFailed; }
            emit_move_to(mod.ir, mod.const64, st, base + (j as! u8), st.vstack[ai]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Throw, r0: base, r1: p_cnt as! u8, r2: fuel, imm: tag_idx });
    }
    mark_unreachable(st);
    return WasmError.Ok;
}

fn compile_select(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, is_typed: bool) -> WasmError {
    var forced_vt = ValType.EmptyBlock;
    var forced_rq: u32 = 0;
    if is_typed {
        let cnt, ok_c = decode_u32_leb(code, ip);
        guard ok_c && cnt == 1 else { return WasmError.ValidationFailed; }
        let vt, rq, ok_vt = decode_val_type_ext(code, ip, mod.types.len);
        guard ok_vt else { return WasmError.ValidationFailed; }
        forced_vt = vt;
        forced_rq = rq;
    }
    let c_v, ok1 = pop_typed(st, ValType.I32);
    guard ok1 else { return WasmError.TypeValidationFailed; }
    var v1 = VSlot { .. };
    var v2 = VSlot { .. };
    var res_vt = forced_vt;
    var res_rq: u32 = forced_rq;
    var res_poly = false;
    if is_typed {
        let b, ok2 = pop_typed_rq(mod, st, forced_vt, forced_rq);
        let a, ok3 = pop_typed_rq(mod, st, forced_vt, forced_rq);
        guard ok2 && ok3 else { return WasmError.TypeValidationFailed; }
        v1 = a;
        v2 = b;
    } else {
        let b, ok2 = pop_any(st);
        let a, ok3 = pop_any(st);
        guard ok2 && ok3 else { return WasmError.TypeValidationFailed; }
        if (!a.poly && is_ref_type(a.vt)) || (a.rq & REFQ_POLY_REF) != 0 {
            return WasmError.TypeValidationFailed;
        }
        if (!b.poly && is_ref_type(b.vt)) || (b.rq & REFQ_POLY_REF) != 0 {
            return WasmError.TypeValidationFailed;
        }
        if !a.poly && !b.poly && a.vt != b.vt { return WasmError.TypeValidationFailed; }
        v1 = a;
        v2 = b;
        if !a.poly { res_vt = a.vt; res_rq = a.rq; }
        else if !b.poly { res_vt = b.vt; res_rq = b.rq; }
        else { res_poly = true; }
    }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: res_vt, rq: res_rq, poly: res_poly, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let r_v1 = ensure_in_reg(mod.ir, mod.const64, st, v1, base_d);
    let r_v2 = ensure_in_reg(mod.ir, mod.const64, st, v2, base_d + 1);
    let r_c = ensure_in_reg(mod.ir, mod.const64, st, c_v, base_d + 2);
    let dst = home_slot(st, base_d);
    let sel_op = if res_vt == ValType.V128 {
        mod.uses_v128 = true;
        IrOp.SelectV128
    } else {
        IrOp.Select
    };
    return emit_push(mod.ir, st, IrInstr { op: sel_op, r0: dst, r1: r_v1, r2: r_v2, imm: r_c }, res_vt, false, res_rq);
}

fn compile_local_set_tee(
    mod:    Module&,
    st:     CompState&,
    code:   const u8[:],
    ip:     i64&,
    is_tee: bool,
) -> WasmError {
    let l_idx, ok_l = decode_u32_leb(code, ip);
    let li: i64 = l_idx;
    let lvt, lrq, ok_vt = lookup_local_type(mod.type_vals[..], mod.type_quals[..], mod.local_decls[..], st, li);
    guard ok_l && ok_vt else { return WasmError.ValidationFailed; }
    let val, ok = pop_typed_rq(mod, st, lvt, lrq);
    guard ok else { return WasmError.TypeValidationFailed; }
    local_mark_init(st, li);
    if st.ext_locals {
        if !cur_dead(st) {
            let r_val = ensure_in_reg(mod.ir, mod.const64, st, val, st.vstack.len);
            let _ = emit_ir(mod.ir, st, IrInstr { imm: (MAX_FRAME_SLOTS + li) as! u32, op: IrOp.LocalSetExt, r1: r_val, .. });
            if is_tee {
                guard push_vslot(st, VSlot { kind: VK_TEMP, vt: lvt, rq: lrq, reg: r_val, .. }) else {
                    return WasmError.ValidationFailed;
                }
            }
        } else if is_tee {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: lvt, rq: lrq, reg: 0, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    let k = l_idx as! u8;
    if !cur_dead(st) {
        // Defense(local-tee-aliasing): Calls preserve_local before retargeting the preceding IR instruction destination to local k in place.
        // Cost: clobbering a live earlier value stacked from local k before the tee executes.
        let preserved = preserve_local(mod.ir, mod.const64, st, k, st.vstack.len);
        let lidx = st.last_dst_ir;
        var fused_tee = false;
        if !preserved && val.kind == VK_TEMP && lidx >= 0 && lidx < mod.ir.len && lidx == mod.ir.len - 1 {
            if mod.ir[lidx].r0 == val.reg {
                mod.ir[lidx].r0 = k;
                st.last_dst_ir = -1;
                st.last_cmp_ir = -1;
                st.last_tee_ir = lidx;
                fused_tee = true;
            }
        }
        if !fused_tee {
            emit_move_to(mod.ir, mod.const64, st, k, val);
        }
    }
    if is_tee {
        guard push_vslot(st, VSlot { kind: VK_LOCAL, vt: lvt, rq: lrq, reg: k, .. }) else {
            return WasmError.ValidationFailed;
        }
    }
    return WasmError.Ok;
}

fn compile_const_or_ref(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, op: u8) -> WasmError {
    var kind: u8 = VK_CONST32;
    var vt = ValType.I32;
    var rq:   u32 = 0;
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
            vt = ValType.F32; bits = read_le_u32(code, p); ip = p + 4;
        },
        OP_F64_CONST => {
            let p = ip;
            guard p >= 0 && p <= code.len - 8 else { return WasmError.ValidationFailed; }
            kind = VK_CONST64; vt = ValType.F64; bits = read_le_u64(code, p); ip = p + 8;
        },
        OP_REF_NULL => {
            let rvt, r_ti, ok_vt = decode_heap_type(code, ip, mod.types.len);
            guard ok_vt && is_ref_type(rvt) else { return WasmError.ValidationFailed; }
            vt = rvt;
            rq = if r_ti >= 0 { REFQ_CONCRETE | ((r_ti as! u32) & REFQ_IDX_MASK) } else { 0 };
            bits = REF_NULL_BITS;
        },
        _ => {
            let f_idx, ok_f = decode_u32_leb(code, ip);
            // Invariant(wasm-declared-funcs): Requires func_declared[f_idx] for ref.func operands and emits IrOp.RefFunc in linking mode instead of raw index constants.
            // Cost: accepting undeclared function references rejected by W3C validation or stale function indices after module linking.
            guard ok_f && f_idx < st.total_funcs && f_idx < mod.func_declared.len
                && mod.func_declared[f_idx as i64]
            else {
                return WasmError.ValidationFailed;
            }
            let f_ti: u32 = if f_idx < mod.import_func_count {
                let ii: i64 = f_idx;
                guard ii >= 0 && ii < mod.import_funcs.len else { return WasmError.ValidationFailed; }
                mod.import_funcs[ii].type_idx
            } else {
                let fi: i64 = f_idx - mod.import_func_count;
                guard fi >= 0 && fi < mod.funcs.len else { return WasmError.ValidationFailed; }
                mod.funcs[fi].type_idx
            };
            rq = REFQ_NON_NULL | REFQ_CONCRETE | (f_ti & REFQ_IDX_MASK);
            if st.for_linking {
                let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
                return emit_push(mod.ir, st, IrInstr { op: IrOp.RefFunc, r0: dst, imm: f_idx, .. }, ValType.FuncRef, false, rq);
            }
            vt = ValType.FuncRef; bits = f_idx;
        },
    }
    guard push_vslot(st, VSlot { kind: kind, vt: vt, rq: rq, bits: bits, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn compile_non_ctrl_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, op: u8) -> WasmError {
    if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
        return compile_memory_op(mod.ir, mod.const64, mod.memories[..], st, op, code, ip);
    }
    if op >= OP_I32_EQZ && op <= OP_I64_EXTEND32_S { return compile_numeric_op(mod.ir, mod.const64, st, op); }

    match op {
        OP_UNREACHABLE => {
            let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.TrapUnreach, .. });
            mark_unreachable(st);
            return WasmError.Ok;
        },
        OP_NOP => { return WasmError.Ok; },
        OP_THROW => { return compile_throw(mod, st, code, ip); },
        OP_THROW_REF => {
            let v, ok = pop_typed(st, ValType.ExnRef);
            guard ok else { return WasmError.TypeValidationFailed; }
            if !cur_dead(st) {
                let r_v = ensure_in_reg(mod.ir, mod.const64, st, v, st.vstack.len);
                let fuel = ir_fuel_byte(st.block_ops);
                st.block_ops = 0;
                let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.ThrowRef, r1: r_v, r2: fuel, .. });
            }
            mark_unreachable(st);
            return WasmError.Ok;
        },
        OP_RETURN => {
            guard st.ctrl.len > 0 else { return WasmError.ValidationFailed; }
            let func_f = st.ctrl[0];
            guard validate_ctrl_types(mod, st, func_f, false, false) else { return WasmError.TypeValidationFailed; }
            if !cur_dead(st) {
                let fuel = ir_fuel_byte(st.block_ops);
                st.block_ops = 0;
                guard emit_return_epilogue(mod.ir, mod.const64, st, func_f.results_arity, fuel) else {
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
        OP_RETURN_CALL => {
            let f_idx, ok_f = decode_u32_leb(code, ip);
            guard ok_f && f_idx < st.total_funcs else { return WasmError.ValidationFailed; }
            return compile_return_call(mod, st, f_idx);
        },
        OP_RETURN_CALL_INDIRECT => { return compile_return_call_indirect(mod, st, code, ip); },
        OP_CALL_REF, OP_RETURN_CALL_REF => {
            return compile_call_ref(mod, st, code, ip, op == OP_RETURN_CALL_REF);
        },
        OP_DROP => {
            let _, ok = pop_any(st);
            guard ok else { return WasmError.TypeValidationFailed; }
            return WasmError.Ok;
        },
        OP_SELECT, OP_SELECT_TYPED => { return compile_select(mod, st, code, ip, op == OP_SELECT_TYPED); },
        OP_LOCAL_GET => {
            let l_idx, ok_l = decode_u32_leb(code, ip);
            let li: i64 = l_idx;
            let lvt, lrq, ok_vt = lookup_local_type(mod.type_vals[..], mod.type_quals[..], mod.local_decls[..], st, li);
            guard ok_l && ok_vt else { return WasmError.ValidationFailed; }
            guard local_is_init(st, li, lrq) else { return WasmError.TypeValidationFailed; }
            if st.ext_locals {
                let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
                let slot_off = (MAX_FRAME_SLOTS + li) as! u32;
                return emit_push(mod.ir, st, IrInstr { op: IrOp.LocalGetExt, r0: dst, imm: slot_off, .. }, lvt, false, lrq);
            }
            guard push_vslot(st, VSlot { kind: VK_LOCAL, vt: lvt, rq: lrq, reg: l_idx as! u8, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        },
        OP_LOCAL_SET, OP_LOCAL_TEE => {
            return compile_local_set_tee(mod, st, code, ip, op == OP_LOCAL_TEE);
        },
        OP_GLOBAL_GET => {
            let g_idx, ok_g = decode_u32_leb(code, ip);
            let gi: i64 = g_idx;
            guard ok_g && gi < mod.globals.len else { return WasmError.ValidationFailed; }
            let gvt = mod.globals[gi].global_type.val_type;
            let grq = mod.globals[gi].global_type.ref_qual;
            let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
            let gop = if gvt == ValType.V128 {
                mod.uses_v128 = true;
                IrOp.GlobalGetV128
            } else {
                IrOp.GlobalGet
            };
            return emit_push(mod.ir, st, IrInstr { op: gop, r0: dst, imm: g_idx, .. }, gvt, false, grq);
        },
        OP_GLOBAL_SET => {
            let g_idx, ok_g = decode_u32_leb(code, ip);
            let gi: i64 = g_idx;
            guard ok_g && gi < mod.globals.len && mod.globals[gi].global_type.is_mut else {
                return WasmError.ValidationFailed;
            }
            let gvt = mod.globals[gi].global_type.val_type;
            let grq = mod.globals[gi].global_type.ref_qual;
            let val, ok = pop_typed_rq(mod, st, gvt, grq);
            guard ok else { return WasmError.TypeValidationFailed; }
            if !cur_dead(st) {
                let r_v = ensure_in_reg(mod.ir, mod.const64, st, val, st.vstack.len);
                let gop = if gvt == ValType.V128 {
                    mod.uses_v128 = true;
                    IrOp.GlobalSetV128
                } else {
                    IrOp.GlobalSet
                };
                let _ = emit_ir(mod.ir, st, IrInstr { op: gop, r1: r_v, imm: g_idx, .. });
            }
            return WasmError.Ok;
        },
        OP_TABLE_GET, OP_TABLE_SET => {
            let tbl_idx, ok_t = decode_u32_leb(code, ip);
            let ti: i64 = tbl_idx;
            guard ok_t && ti >= 0 && ti < mod.tables.len else { return WasmError.ValidationFailed; }
            let elem_vt = mod.tables[ti].elem_type;
            let elem_rq = mod.tables[ti].ref_qual;
            let idx_vt = if mod.tables[ti].limits.is_mem64 { ValType.I64 } else { ValType.I32 };
            if op == OP_TABLE_GET {
                let a, ok_a = pop_typed(st, idx_vt);
                guard ok_a else { return WasmError.TypeValidationFailed; }
                let depth = st.vstack.len;
                let r_a = ensure_in_reg(mod.ir, mod.const64, st, a, depth);
                let dst = if cur_dead(st) { 0 } else { home_slot(st, depth) };
                return emit_push(mod.ir, st, IrInstr { op: IrOp.TableGet, r0: dst, r1: r_a, imm: tbl_idx, .. }, elem_vt, false, elem_rq);
            }
            let rv, ok_r = pop_typed_rq(mod, st, elem_vt, elem_rq);
            let iv, ok_i = pop_typed(st, idx_vt);
            guard ok_r && ok_i else { return WasmError.TypeValidationFailed; }
            if !cur_dead(st) {
                let base_d = st.vstack.len;
                let r_i = ensure_in_reg(mod.ir, mod.const64, st, iv, base_d);
                let r_r = ensure_in_reg(mod.ir, mod.const64, st, rv, base_d + 1);
                let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.TableSet, r1: r_i, r2: r_r, imm: tbl_idx, .. });
            }
            return WasmError.Ok;
        },
        OP_MEMORY_SIZE, OP_MEMORY_GROW => {
            let mem_idx, ok_m = decode_u32_leb(code, ip);
            let mi: i64 = mem_idx;
            guard ok_m && mi >= 0 && mi < mod.memories.len else { return WasmError.ValidationFailed; }
            let is_m64 = mod.memories[mi].limits.is_mem64;
            let sz_vt = if is_m64 { ValType.I64 } else { ValType.I32 };
            if op == OP_MEMORY_SIZE {
                let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
                if mem_idx == 0 && !is_m64 {
                    return emit_push(mod.ir, st, IrInstr { op: IrOp.MemorySize, r0: dst, .. }, ValType.I32);
                }
                return emit_push(mod.ir, st, IrInstr { op: IrOp.MemorySizeIdx, r0: dst, imm: mem_idx, .. }, sz_vt);
            }
            if is_m64 {
                return emit_unary_op(mod.ir, mod.const64, st, IrOp.MemoryGrow64, ValType.I64, ValType.I64, mem_idx);
            }
            if mem_idx == 0 {
                return emit_unary_op(mod.ir, mod.const64, st, IrOp.MemoryGrow, ValType.I32, ValType.I32);
            }
            return emit_unary_op(mod.ir, mod.const64, st, IrOp.MemoryGrowIdx, ValType.I32, ValType.I32, mem_idx);
        },
        OP_I32_CONST, OP_I64_CONST, OP_F32_CONST, OP_F64_CONST, OP_REF_NULL, OP_REF_FUNC => {
            return compile_const_or_ref(mod, st, code, ip, op);
        },
        OP_REF_IS_NULL => {
            let v, ok = pop_any(st);
            guard ok && (v.poly || is_ref_type(v.vt)) else {
                return WasmError.TypeValidationFailed;
            }
            let depth = st.vstack.len;
            let r_v = ensure_in_reg(mod.ir, mod.const64, st, v, depth);
            let dst = if cur_dead(st) { 0 } else { home_slot(st, depth) };
            return emit_push(mod.ir, st, IrInstr { op: IrOp.RefIsNull, r0: dst, r1: r_v, .. }, ValType.I32);
        },
        OP_REF_AS_NON_NULL => {
            let v, ok = pop_any(st);
            guard ok && (v.poly || is_ref_type(v.vt)) else { return WasmError.TypeValidationFailed; }
            if v.poly {
                guard push_vslot(
                    st, VSlot { kind: VK_TEMP, vt: ValType.FuncRef, rq: REFQ_NON_NULL | REFQ_POLY_REF, poly: true, .. },
                ) else {
                    return WasmError.ValidationFailed;
                }
                return WasmError.Ok;
            }
            let depth = st.vstack.len;
            let r_v = ensure_in_reg(mod.ir, mod.const64, st, v, depth);
            let dst = if cur_dead(st) { 0 } else { home_slot(st, depth) };
            let out_rq = v.rq | REFQ_NON_NULL;
            return emit_push(mod.ir, st, IrInstr { op: IrOp.RefAsNonNull, r0: dst, r1: r_v, .. }, v.vt, false, out_rq);
        },
        OP_BR_ON_NULL, OP_BR_ON_NON_NULL => {
            let depth, ok_d = decode_u32_leb(code, ip);
            guard ok_d && depth < st.ctrl.len else { return WasmError.ValidationFailed; }
            return compile_br_on_null(mod, st, depth, op == OP_BR_ON_NON_NULL);
        },
        OP_PREFIX_FC => { return compile_fc_op(mod, st, code, ip); },
        OP_PREFIX_FD => { return compile_fd_op(mod, st, code, ip); },
        OP_PREFIX_FE => { return compile_fe_op(mod, st, code, ip); },
        _ => { return WasmError.ValidationFailed; },
    }
}
