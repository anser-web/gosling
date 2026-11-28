// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Single-pass WebAssembly 1.0/2.0 strictly-typed bytecode validator, control-flow compiler, and branch fuser.
// Conforms to W3C WebAssembly Core Specification Section 3 (Validation) including polymorphic stacks.
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .module;
import .ir_builder;
import .compile_ops;

// Attempts to fuse the immediately preceding comparison instruction with `br_if` (negate=false)
// or `if` (negate=true). Also fuses loop counter increment/add + compare + branch superinstructions.
// Returns the rewritten IR index, or -1 if fusion does not apply.
fn try_fuse_cmp_branch(
    mod:    Module&,
    st:     CompState&,
    cond:   VSlot,
    negate: bool,
    target: u32,
    fuel:   u8,
) -> i64 {
    guard !cur_unreach(st) && cond.kind == VK_TEMP && is_last_ir(st.last_cmp_ir, mod.ir.len) else { return -1; }
    let idx = st.last_cmp_ir;
    let prev = mod.ir[idx];
    guard prev.r0 == cond.reg else { return -1; }

    var fused_op = IrOp.Nop;
    var r1 = prev.r1;
    var r2 = prev.r2;

    if prev.op == IrOp.I32Eqz {
        fused_op = if negate { IrOp.BrIf } else { IrOp.BrIfZero };
        mod.ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, imm: target, .. };
        clear_peephole(st);
        return idx;
    }

    if prev.op == IrOp.I32Eq || prev.op == IrOp.I32Ne || prev.op == IrOp.I32LtS || prev.op == IrOp.I32LtU
        || prev.op == IrOp.I32GtS || prev.op == IrOp.I32GtU || prev.op == IrOp.I32LeS || prev.op == IrOp.I32LeU
        || prev.op == IrOp.I32GeS || prev.op == IrOp.I32GeU
    {
        fused_op = match prev.op {
            I32Eq => if negate { IrOp.BrIfI32Ne } else { IrOp.BrIfI32Eq },
            I32Ne => if negate { IrOp.BrIfI32Eq } else { IrOp.BrIfI32Ne },
            I32LtS => if negate { IrOp.BrIfI32GeS } else { IrOp.BrIfI32LtS },
            I32LtU => if negate { IrOp.BrIfI32GeU } else { IrOp.BrIfI32LtU },
            I32GtS => if negate { IrOp.BrIfI32LeS } else { IrOp.BrIfI32GtS },
            I32GtU => if negate { IrOp.BrIfI32LeU } else { IrOp.BrIfI32GtU },
            I32LeS => if negate { IrOp.BrIfI32GtS } else { IrOp.BrIfI32LeS },
            I32LeU => if negate { IrOp.BrIfI32GtU } else { IrOp.BrIfI32LeU },
            I32GeS => if negate { IrOp.BrIfI32LtS } else { IrOp.BrIfI32GeS },
            _ => if negate { IrOp.BrIfI32LtU } else { IrOp.BrIfI32GeU },
        };
        if st.last_tee_ir == idx - 1 && idx >= 1 {
            let add_ins = mod.ir[idx - 1];
            let k = add_ins.r0;
            var bound_r: u8 = 0;
            var norm_op = IrOp.Nop;
            if r1 == k {
                bound_r = r2;
                norm_op = fused_op;
            } else if r2 == k {
                bound_r = r1;
                norm_op = match fused_op {
                    BrIfI32Ne => IrOp.BrIfI32Ne,
                    BrIfI32GtS => IrOp.BrIfI32LtS,
                    BrIfI32GeS => IrOp.BrIfI32LeS,
                    BrIfI32GtU => IrOp.BrIfI32LtU,
                    BrIfI32GeU => IrOp.BrIfI32LeU,
                    _ => IrOp.Nop,
                };
            }
            if norm_op == IrOp.BrIfI32LtS || norm_op == IrOp.BrIfI32LeS || norm_op == IrOp.BrIfI32LtU
                || norm_op == IrOp.BrIfI32LeU || norm_op == IrOp.BrIfI32Ne
            {
                if add_ins.op == IrOp.I32AddImm && add_ins.r0 == add_ins.r1 && add_ins.imm == 1 {
                    let super_op = match norm_op {
                        BrIfI32LtS => IrOp.I32IncBrIfLtS,
                        BrIfI32LeS => IrOp.I32IncBrIfLeS,
                        BrIfI32LtU => IrOp.I32IncBrIfLtU,
                        BrIfI32LeU => IrOp.I32IncBrIfLeU,
                        _ => IrOp.I32IncBrIfNe,
                    };
                    mod.ir[idx - 1] = IrInstr { op: super_op, r0: k, r1: bound_r, r2: fuel, imm: target };
                    mod.ir.resize(idx, IrInstr { .. });
                    clear_peephole(st);
                    return idx - 1;
                }
                if add_ins.op == IrOp.I32AddImm && add_ins.r0 == add_ins.r1
                    && add_ins.imm >= 2 && add_ins.imm <= 255 && norm_op == IrOp.BrIfI32Ne
                {
                    mod.ir[idx - 1] = IrInstr {
                        op: IrOp.I32AddImmBrIfNe, r0: k, r1: bound_r, r2: add_ins.imm as! u8, imm: target,
                    };
                    mod.ir.resize(idx, IrInstr { .. });
                    clear_peephole(st);
                    return idx - 1;
                }
                if add_ins.op == IrOp.I32Add && (add_ins.r1 == k || add_ins.r2 == k) {
                    let step_r = if add_ins.r1 == k { add_ins.r2 } else { add_ins.r1 };
                    let super_op = match norm_op {
                        BrIfI32LtS => IrOp.I32AddBrIfLtS,
                        BrIfI32LeS => IrOp.I32AddBrIfLeS,
                        BrIfI32LtU => IrOp.I32AddBrIfLtU,
                        BrIfI32LeU => IrOp.I32AddBrIfLeU,
                        _ => IrOp.I32AddBrIfNe,
                    };
                    mod.ir[idx - 1] = IrInstr { op: super_op, r0: k, r1: step_r, r2: bound_r, imm: target };
                    mod.ir.resize(idx, IrInstr { .. });
                    clear_peephole(st);
                    return idx - 1;
                }
            }
        }
        mod.ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, r2: r2, imm: target };
        clear_peephole(st);
        return idx;
    }

    if prev.op == IrOp.I32EqImm || prev.op == IrOp.I32NeImm || prev.op == IrOp.I32LtSImm
        || prev.op == IrOp.I32GtSImm || prev.op == IrOp.I32LeSImm || prev.op == IrOp.I32GeSImm
    {
        let sval = prev.imm as! i32;
        guard sval >= -128 && sval <= 127 else { return -1; }
        r2 = (sval as! i8) as! u8;
        fused_op = match prev.op {
            I32EqImm => if negate { IrOp.BrIfI32NeImm } else { IrOp.BrIfI32EqImm },
            I32NeImm => if negate { IrOp.BrIfI32EqImm } else { IrOp.BrIfI32NeImm },
            I32LtSImm => if negate { IrOp.BrIfI32GeSImm } else { IrOp.BrIfI32LtSImm },
            I32GtSImm => if negate { IrOp.BrIfI32LeSImm } else { IrOp.BrIfI32GtSImm },
            I32LeSImm => if negate { IrOp.BrIfI32GtSImm } else { IrOp.BrIfI32LeSImm },
            _ => if negate { IrOp.BrIfI32LtSImm } else { IrOp.BrIfI32GeSImm },
        };
    } else if prev.op == IrOp.I32LtUImm || prev.op == IrOp.I32GtUImm
        || prev.op == IrOp.I32LeUImm || prev.op == IrOp.I32GeUImm
    {
        guard prev.imm <= 255 else { return -1; }
        r2 = prev.imm as! u8;
        fused_op = match prev.op {
            I32LtUImm => if negate { IrOp.BrIfI32GeUImm } else { IrOp.BrIfI32LtUImm },
            I32GtUImm => if negate { IrOp.BrIfI32LeUImm } else { IrOp.BrIfI32GtUImm },
            I32LeUImm => if negate { IrOp.BrIfI32GtUImm } else { IrOp.BrIfI32LeUImm },
            _ => if negate { IrOp.BrIfI32LtUImm } else { IrOp.BrIfI32GeUImm },
        };
    } else if prev.op == IrOp.F64Cmp {
        fused_op = match prev.imm {
            FCMP_LT => if negate { IrOp.BrIfNotF64Lt } else { IrOp.BrIfF64Lt },
            FCMP_GT => if negate { IrOp.BrIfNotF64Gt } else { IrOp.BrIfF64Gt },
            FCMP_LE => if negate { IrOp.BrIfNotF64Le } else { IrOp.BrIfF64Le },
            FCMP_GE => if negate { IrOp.BrIfNotF64Ge } else { IrOp.BrIfF64Ge },
            _ => IrOp.Nop,
        };
    } else if prev.op == IrOp.F64CmpConst && prev.imm <= 255 {
        let sub_c: u32 = prev.r2;
        r2 = prev.imm as! u8;
        fused_op = match sub_c {
            FCMP_LT => if negate { IrOp.BrIfNotF64LtConst } else { IrOp.BrIfF64LtConst },
            FCMP_GT => if negate { IrOp.BrIfNotF64GtConst } else { IrOp.BrIfF64GtConst },
            FCMP_LE => if negate { IrOp.BrIfNotF64LeConst } else { IrOp.BrIfF64LeConst },
            FCMP_GE => if negate { IrOp.BrIfNotF64GeConst } else { IrOp.BrIfF64GeConst },
            _ => IrOp.Nop,
        };
        if fused_op == IrOp.BrIfF64GtConst && st.last_fadd_ir == idx - 1 && idx >= 1 {
            let fadd = mod.ir[idx - 1];
            if fadd.op == IrOp.F64Add && fadd.r0 == r1 {
                mod.ir[idx - 1] = IrInstr {
                    op: IrOp.F64AddBrIfGtConst, r0: fadd.r1, r1: fadd.r2, r2: r2, imm: target,
                };
                mod.ir.resize(idx, IrInstr { .. });
                clear_peephole(st);
                return idx - 1;
            }
        }
    }

    guard fused_op != IrOp.Nop else { return -1; }
    mod.ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, r2: r2, imm: target };
    clear_peephole(st);
    return idx;
}

fn compile_branch(mod: Module&, st: CompState&, depth: u32, is_cond: bool) -> WasmError {
    let ctrl_top = st.ctrl_len;
    guard depth < ctrl_top else { return WasmError.ValidationFailed; }
    let t_idx = ctrl_top - 1 - depth;
    let tf = st.ctrl[t_idx];
    let arity = ctrl_branch_arity(tf);
    let fuel = ir_fuel_byte(st.block_ops);

    if !is_cond {
        guard validate_ctrl_types(mod, st, tf, true, false) else { return WasmError.TypeValidationFailed; }
        if !cur_unreach(st) {
            st.block_ops = 0;
            if tf.kind == CTRL_KIND_FUNC {
                guard emit_return_epilogue(mod, st, arity, fuel) else { return WasmError.ValidationFailed; }
                mark_unreachable(st);
                return WasmError.Ok;
            }
            if arity > 0 {
                guard materialize_range_to_base(mod, st, tf.base_depth, arity) else {
                    return WasmError.ValidationFailed;
                }
            }
            if tf.kind == CTRL_KIND_LOOP {
                let _ = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: fuel, imm: tf.start_pc, .. });
            } else {
                let br_idx = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: fuel, imm: 0, .. });
                guard add_fixup(st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
            }
        }
        mark_unreachable(st);
        return WasmError.Ok;
    }

    let cond_v, ok_c = pop_typed(st, ValType.I32);
    guard ok_c else { return WasmError.TypeValidationFailed; }
    guard validate_ctrl_types(mod, st, tf, true, false) else { return WasmError.TypeValidationFailed; }
    if cur_unreach(st) {
        // W3C spec: `br_if` leaves its branch values (with target's concrete types) on the stack.
        var j = arity - 1;
        while j >= 0 {
            let _, _ = pop_any(st);
            j -= 1;
        }
        for k in arity {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ctrl_branch_vt(mod, tf, k), .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }

    let needs_shift = arity > 0 && (st.vstack_len - arity != tf.base_depth);
    st.block_ops = 0;

    if !needs_shift {
        if arity > 0 {
            guard materialize_range_to_base(mod, st, tf.base_depth, arity) else {
                return WasmError.ValidationFailed;
            }
        }
        let target_pc = if tf.kind == CTRL_KIND_LOOP { tf.start_pc } else { 0 };
        var br_idx = try_fuse_cmp_branch(mod, st, cond_v, false, target_pc, fuel);
        if br_idx < 0 && cond_v.kind == VK_LOCAL && is_last_ir(st.last_tee_ir, mod.ir.len) {
            let prev_t = mod.ir[st.last_tee_ir];
            if prev_t.op == IrOp.I32AddImm && prev_t.r0 == cond_v.reg && prev_t.r1 == cond_v.reg
                && prev_t.imm == 0xFFFFFFFF
            {
                br_idx = st.last_tee_ir;
                mod.ir[br_idx] = IrInstr {
                    op: IrOp.I32DecBrIf, r0: prev_t.r0, r1: fuel, imm: target_pc, ..
                };
                clear_peephole(st);
            }
        }
        if br_idx < 0 {
            let r_c = ensure_in_reg(mod, st, cond_v, st.vstack_len);
            br_idx = emit_ir(mod, st, IrInstr { op: IrOp.BrIf, r0: fuel, r1: r_c, imm: target_pc, .. });
        }
        if tf.kind != CTRL_KIND_LOOP {
            guard add_fixup(st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
        }
        return WasmError.Ok;
    }

    let r_c = ensure_in_reg(mod, st, cond_v, st.vstack_len);
    let skip_idx = emit_ir(mod, st, IrInstr { op: IrOp.BrIfZero, r0: fuel, r1: r_c, imm: 0, .. });
    if tf.kind == CTRL_KIND_FUNC {
        guard emit_return_epilogue(mod, st, arity, 1) else { return WasmError.ValidationFailed; }
    } else {
        guard materialize_range_to_base(mod, st, tf.base_depth, arity) else {
            return WasmError.ValidationFailed;
        }
        if tf.kind == CTRL_KIND_LOOP {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: 1, imm: tf.start_pc, .. });
        } else {
            let br_idx = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: 1, imm: 0, .. });
            guard add_fixup(st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
        }
    }
    mod.ir[skip_idx].imm = mod.ir.len as! u32;
    return WasmError.Ok;
}

fn pop_call_params(mod: const Module&, st: CompState&, ft: FuncType, arg_start: i64&) -> bool {
    let p_cnt: i64 = ft.param_len;
    let ps_i:  i64 = ft.param_start;
    guard ps_i >= 0 && p_cnt >= 0 && ps_i <= mod.type_vals.len - p_cnt else { return false; }
    let pvals = mod.type_vals[ps_i..ps_i + p_cnt];
    if !cur_unreach(st) {
        let base = cur_base_depth(st);
        guard st.vstack_len >= base + p_cnt else { return false; }
        arg_start = st.vstack_len - p_cnt;
        for j in p_cnt {
            let v = st.vstack[arg_start + j];
            if !v.poly && v.vt != pvals[j] { return false; }
        }
        return true;
    }
    var j = p_cnt - 1;
    while j >= 0 {
        let _, ok = pop_typed(st, pvals[j]);
        guard ok else { return false; }
        j -= 1;
    }
    arg_start = st.vstack_len;
    return true;
}

fn compile_call(mod: Module&, st: CompState&, target_func: u32) -> WasmError {
    guard target_func < st.total_funcs else { return WasmError.ValidationFailed; }
    let type_idx = if target_func < mod.import_func_count {
        mod.import_funcs[target_func].type_idx
    } else {
        mod.funcs[target_func - mod.import_func_count].type_idx
    };
    let ft = mod.types[type_idx];
    var arg_start: i64 = 0;
    guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }

    var call_base: u8 = 0;
    if !cur_unreach(st) {
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        call_base = home_slot(st, arg_start);
        let cb_i: i64 = call_base;
        guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        for j in p_cnt {
            emit_move_to(mod, st, call_base + (j as! u8), st.vstack[arg_start + j]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        if target_func < mod.import_func_count {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.CallImport, r0: call_base, r1: fuel, imm: target_func, .. });
        } else {
            let callee_idx = target_func - mod.import_func_count;
            let callee_total = p_cnt + mod.funcs[callee_idx].total_locals;
            let call_op = if st.ext_locals || callee_total > 192 { IrOp.CallExt } else { IrOp.CallInternal };
            let _ = emit_ir(mod, st, IrInstr { op: call_op, r0: call_base, r1: fuel, imm: callee_idx, .. });
        }
    }
    return push_call_results(mod, st, ft, call_base, arg_start);
}

fn compile_non_ctrl_op(
    mod:  Module&,
    st:   CompState&,
    code: const u8[:],
    ip:   i64&,
    op:   u8,
) -> WasmError {
    if op == OP_UNREACHABLE {
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.TrapUnreach, .. });
        mark_unreachable(st);
        return WasmError.Ok;
    }
    if op == OP_NOP { return WasmError.Ok; }
    if op == OP_RETURN {
        let func_f = st.ctrl[0];
        guard validate_ctrl_types(mod, st, func_f, false, false) else { return WasmError.TypeValidationFailed; }
        if !cur_unreach(st) {
            let fuel = ir_fuel_byte(st.block_ops);
            st.block_ops = 0;
            guard emit_return_epilogue(mod, st, func_f.results_arity, fuel) else { return WasmError.ValidationFailed; }
        }
        mark_unreachable(st);
        return WasmError.Ok;
    }
    if op == OP_BR || op == OP_BR_IF {
        let depth, ok_d = decode_u32_leb(code, ip);
        guard ok_d && depth < st.ctrl_len else { return WasmError.ValidationFailed; }
        return compile_branch(mod, st, depth, op == OP_BR_IF);
    }
    if op == OP_BR_TABLE {
        let count, ok_c = decode_u32_leb(code, ip);
        guard ok_c && count <= 255 else { return WasmError.ValidationFailed; }
        var depths = default<u32[256]>();
        var depths_len: i64 = 0;
        for _ in count as i64 {
            let d, ok_d = decode_u32_leb(code, ip);
            guard ok_d && d < st.ctrl_len else { return WasmError.ValidationFailed; }
            depths[depths_len] = d;
            depths_len += 1;
        }
        let def_d, ok_def = decode_u32_leb(code, ip);
        guard ok_def && def_d < st.ctrl_len else { return WasmError.ValidationFailed; }

        let idx_v, ok_iv = pop_typed(st, ValType.I32);
        guard ok_iv else { return WasmError.TypeValidationFailed; }
        let ctrl_top = st.ctrl_len;
        let def_tf = st.ctrl[ctrl_top - 1 - def_d];
        let def_arity = ctrl_branch_arity(def_tf);
        guard validate_ctrl_types(mod, st, def_tf, true, false) else { return WasmError.TypeValidationFailed; }
        for j in depths_len {
            let tf = st.ctrl[ctrl_top - 1 - depths[j]];
            guard ctrl_branch_arity(tf) == def_arity else { return WasmError.TypeValidationFailed; }
            guard validate_ctrl_types(mod, st, tf, true, false) else { return WasmError.TypeValidationFailed; }
            for k in def_arity {
                guard ctrl_branch_vt(mod, tf, k) == ctrl_branch_vt(mod, def_tf, k) else {
                    return WasmError.TypeValidationFailed;
                }
            }
        }
        if cur_unreach(st) {
            mark_unreachable(st);
            return WasmError.Ok;
        }

        let r_idx = ensure_in_reg(mod, st, idx_v, st.vstack_len);
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;

        let bt_idx = mod.br_tables.len as! u32;
        let tgt_start = mod.br_targets.len as! u32;
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.BrTable, r0: fuel, r1: r_idx, imm: bt_idx, .. });
        for _ in depths_len { mod.br_targets.push(0); }
        let def_slot = mod.br_targets.len;
        mod.br_targets.push(0);
        mod.br_tables.push(BrTableDesc { start: tgt_start, count: count, default_pc: 0 });

        for j in depths_len + 1 {
            let d = if j < depths_len { depths[j] } else { def_d };
            let t_idx = ctrl_top - 1 - d;
            let tf = st.ctrl[t_idx];
            let arity = ctrl_branch_arity(tf);
            let ts_i: i64 = tgt_start;
            let tbl_pos = ts_i + j;
            if tf.kind != CTRL_KIND_FUNC && arity == 0 {
                if tf.kind == CTRL_KIND_LOOP {
                    mod.br_targets[tbl_pos] = tf.start_pc;
                } else {
                    guard add_fixup(st, tbl_pos, t_idx, true) else { return WasmError.ValidationFailed; }
                }
            } else {
                mod.br_targets[tbl_pos] = mod.ir.len as! u32;
                if tf.kind == CTRL_KIND_FUNC {
                    guard emit_return_epilogue(mod, st, arity, 1) else { return WasmError.ValidationFailed; }
                } else {
                    guard materialize_range_to_base(mod, st, tf.base_depth, arity) else {
                        return WasmError.ValidationFailed;
                    }
                    if tf.kind == CTRL_KIND_LOOP {
                        let _ = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: 1, imm: tf.start_pc, .. });
                    } else {
                        let br_i = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: 1, imm: 0, .. });
                        guard add_fixup(st, br_i, t_idx) else { return WasmError.ValidationFailed; }
                    }
                }
            }
        }
        mod.br_tables[bt_idx].default_pc = def_slot as! u32;
        mark_unreachable(st);
        return WasmError.Ok;
    }
    if op == OP_CALL {
        let f_idx, ok_f = decode_u32_leb(code, ip);
        guard ok_f && f_idx < st.total_funcs else { return WasmError.ValidationFailed; }
        return compile_call(mod, st, f_idx);
    }
    if op == OP_CALL_INDIRECT {
        let type_idx, ok_ti = decode_u32_leb(code, ip);
        let tbl_idx, ok_tb = decode_u32_leb(code, ip);
        guard ok_ti && ok_tb && type_idx < mod.types.len && tbl_idx < mod.tables.len else {
            return WasmError.ValidationFailed;
        }
        guard mod.tables[tbl_idx as i64].elem_type == ValType.FuncRef else { return WasmError.TypeValidationFailed; }
        let elem_v, ok_e = pop_typed(st, ValType.I32);
        guard ok_e else { return WasmError.TypeValidationFailed; }
        let ft = mod.types[type_idx];
        var arg_start: i64 = 0;
        guard pop_call_params(mod, st, ft, arg_start) else { return WasmError.TypeValidationFailed; }
        var call_base: u8 = 0;
        if !cur_unreach(st) {
            let p_cnt: i64 = ft.param_len;
            let r_cnt: i64 = ft.result_len;
            call_base = home_slot(st, arg_start);
            let cb_i: i64 = call_base;
            guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
            let r_elem = ensure_in_reg(mod, st, elem_v, st.vstack_len);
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
    if op == OP_DROP {
        let _, ok = pop_any(st);
        guard ok else { return WasmError.TypeValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_SELECT || op == OP_SELECT_TYPED {
        var forced_vt = ValType.EmptyBlock;
        let is_typed = op == OP_SELECT_TYPED;
        if is_typed {
            let cnt, ok_c = decode_u32_leb(code, ip);
            guard ok_c && cnt == 1 && ip < code.len else { return WasmError.ValidationFailed; }
            let vt, ok_vt = parse_val_type(code[ip]);
            ip += 1;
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
        if cur_unreach(st) {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: res_vt, poly: res_poly, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
        let base_d = st.vstack_len;
        let r_v1 = ensure_in_reg(mod, st, v1, base_d);
        let r_v2 = ensure_in_reg(mod, st, v2, base_d + 1);
        let r_c = ensure_in_reg(mod, st, c_v, base_d + 2);
        let dst = home_slot(st, base_d);
        return emit_push(mod, st, IrInstr { op: IrOp.Select, r0: dst, r1: r_v1, r2: r_v2, imm: r_c }, res_vt);
    }
    if op == OP_LOCAL_GET {
        let l_idx, ok_l = decode_u32_leb(code, ip);
        let li: i64 = l_idx;
        let lvt, ok_vt = lookup_local_type(mod, st, li);
        guard ok_l && ok_vt else { return WasmError.ValidationFailed; }
        if st.ext_locals {
            let dst = if cur_unreach(st) { 0 } else { home_slot(st, st.vstack_len) };
            let slot_off = (MAX_FRAME_SLOTS + li) as! u32;
            return emit_push(mod, st, IrInstr { op: IrOp.LocalGetExt, r0: dst, imm: slot_off, .. }, lvt);
        }
        guard push_vslot(st, VSlot { kind: VK_LOCAL, vt: lvt, reg: l_idx as! u8, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if op == OP_LOCAL_SET || op == OP_LOCAL_TEE {
        let l_idx, ok_l = decode_u32_leb(code, ip);
        let li: i64 = l_idx;
        let lvt, ok_vt = lookup_local_type(mod, st, li);
        guard ok_l && ok_vt else { return WasmError.ValidationFailed; }
        let val, ok = pop_typed(st, lvt);
        guard ok else { return WasmError.TypeValidationFailed; }
        if st.ext_locals {
            if !cur_unreach(st) {
                let r_val = ensure_in_reg(mod, st, val, st.vstack_len);
                let slot_off = (MAX_FRAME_SLOTS + li) as! u32;
                let _ = emit_ir(mod, st, IrInstr { op: IrOp.LocalSetExt, r1: r_val, imm: slot_off, .. });
                if op == OP_LOCAL_TEE {
                    guard push_vslot(st, VSlot { kind: VK_TEMP, vt: lvt, reg: r_val, .. }) else {
                        return WasmError.ValidationFailed;
                    }
                }
            } else if op == OP_LOCAL_TEE {
                guard push_vslot(st, VSlot { kind: VK_TEMP, vt: lvt, reg: 0, .. }) else {
                    return WasmError.ValidationFailed;
                }
            }
            return WasmError.Ok;
        }
        let k = l_idx as! u8;
        if !cur_unreach(st) {
            let preserved = preserve_local(mod, st, k, st.vstack_len);
            if !preserved && val.kind == VK_TEMP && is_last_ir(st.last_dst_ir, mod.ir.len)
                && mod.ir[st.last_dst_ir].r0 == val.reg
            {
                let patched_idx = st.last_dst_ir;
                mod.ir[patched_idx].r0 = k;
                st.last_dst_ir = -1;
                st.last_cmp_ir = -1;
                st.last_tee_ir = patched_idx;
            } else {
                emit_move_to(mod, st, k, val);
            }
        }
        if op == OP_LOCAL_TEE {
            guard push_vslot(st, VSlot { kind: VK_LOCAL, vt: lvt, reg: k, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_GLOBAL_GET {
        let g_idx, ok_g = decode_u32_leb(code, ip);
        guard ok_g && g_idx < mod.globals.len else { return WasmError.ValidationFailed; }
        let gvt = mod.globals[g_idx as i64].global_type.val_type;
        let dst = if cur_unreach(st) { 0 } else { home_slot(st, st.vstack_len) };
        return emit_push(mod, st, IrInstr { op: IrOp.GlobalGet, r0: dst, imm: g_idx, .. }, gvt);
    }
    if op == OP_GLOBAL_SET {
        let g_idx, ok_g = decode_u32_leb(code, ip);
        guard ok_g && g_idx < mod.globals.len && mod.globals[g_idx as i64].global_type.is_mut else {
            return WasmError.ValidationFailed;
        }
        let gvt = mod.globals[g_idx as i64].global_type.val_type;
        let val, ok = pop_typed(st, gvt);
        guard ok else { return WasmError.TypeValidationFailed; }
        if !cur_unreach(st) {
            let r_v = ensure_in_reg(mod, st, val, st.vstack_len);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.GlobalSet, r1: r_v, imm: g_idx, .. });
        }
        return WasmError.Ok;
    }
    if op == OP_TABLE_GET || op == OP_TABLE_SET {
        let tbl_idx, ok_t = decode_u32_leb(code, ip);
        guard ok_t && tbl_idx < mod.tables.len else { return WasmError.ValidationFailed; }
        let elem_vt = mod.tables[tbl_idx as i64].elem_type;
        if op == OP_TABLE_GET { return emit_unary_op(mod, st, IrOp.TableGet, ValType.I32, elem_vt, tbl_idx); }
        let iv, rv, ok = pop2_typed(st, ValType.I32, elem_vt);
        guard ok else { return WasmError.TypeValidationFailed; }
        if !cur_unreach(st) {
            let base_d = st.vstack_len;
            let r_i = ensure_in_reg(mod, st, iv, base_d);
            let r_r = ensure_in_reg(mod, st, rv, base_d + 1);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.TableSet, r1: r_i, r2: r_r, imm: tbl_idx, .. });
        }
        return WasmError.Ok;
    }
    if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
        return compile_memory_op(mod, st, op, code, ip);
    }
    if op == OP_MEMORY_SIZE || op == OP_MEMORY_GROW {
        guard mod.memories.len > 0 && ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        if op == OP_MEMORY_SIZE {
            let dst = if cur_unreach(st) { 0 } else { home_slot(st, st.vstack_len) };
            return emit_push(mod, st, IrInstr { op: IrOp.MemorySize, r0: dst, .. }, ValType.I32);
        }
        return emit_unary_op(mod, st, IrOp.MemoryGrow, ValType.I32, ValType.I32);
    }
    if op == OP_I32_CONST || op == OP_I64_CONST || op == OP_F32_CONST || op == OP_F64_CONST
        || op == OP_REF_NULL || op == OP_REF_FUNC
    {
        var kind: u8 = VK_CONST32;
        var vt = ValType.I32;
        var bits: u64 = 0;
        if op == OP_I32_CONST {
            let val, ok_v = decode_i32_leb(code, ip);
            guard ok_v else { return WasmError.ValidationFailed; }
            bits = val as! u32;
        } else if op == OP_I64_CONST {
            let val, ok_v = decode_i64_leb(code, ip);
            guard ok_v else { return WasmError.ValidationFailed; }
            kind = VK_CONST64;
            vt = ValType.I64;
            bits = val as! u64;
        } else if op == OP_F32_CONST {
            guard ip <= code.len - 4 else { return WasmError.ValidationFailed; }
            vt = ValType.F32;
            bits = core::read_le_u32(code, ip);
            ip += 4;
        } else if op == OP_F64_CONST {
            guard ip <= code.len - 8 else { return WasmError.ValidationFailed; }
            kind = VK_CONST64;
            vt = ValType.F64;
            bits = core::read_le_u64(code, ip);
            ip += 8;
        } else if op == OP_REF_NULL {
            guard ip < code.len else { return WasmError.ValidationFailed; }
            let rvt, ok_vt = parse_val_type(code[ip]);
            ip += 1;
            guard ok_vt && (rvt == ValType.FuncRef || rvt == ValType.ExternRef) else {
                return WasmError.ValidationFailed;
            }
            vt = rvt;
            bits = REF_NULL_BITS;
        } else {
            let f_idx, ok_f = decode_u32_leb(code, ip);
            guard ok_f && f_idx < st.total_funcs else { return WasmError.ValidationFailed; }
            vt = ValType.FuncRef;
            bits = f_idx;
        }
        guard push_vslot(st, VSlot { kind: kind, vt: vt, bits: bits, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_REF_IS_NULL {
        let v, ok = pop_any(st);
        guard ok && (v.poly || v.vt == ValType.FuncRef || v.vt == ValType.ExternRef) else {
            return WasmError.TypeValidationFailed;
        }
        let depth = st.vstack_len;
        let r_v = ensure_in_reg(mod, st, v, depth);
        let dst = if cur_unreach(st) { 0 } else { home_slot(st, depth) };
        return emit_push(mod, st, IrInstr { op: IrOp.RefIsNull, r0: dst, r1: r_v, .. }, ValType.I32);
    }
    if op >= OP_I32_EQZ && op <= OP_I64_EXTEND32_S {
        return compile_numeric_op(mod, st, op);
    }
    if op == OP_PREFIX_FC { return compile_fc_op(mod, st, code, ip); }
    if op == OP_PREFIX_FD { return compile_fd_op(mod, st, code, ip); }
    return WasmError.ValidationFailed;
}

// Validates a single function body with strict W3C Section 3 typing and compiles it in one pass into `mod.ir`.
fn validate_function(mod: Module&, st: CompState&, fn_idx: i64) -> WasmError {
    let fn_body = mod.funcs[fn_idx];
    guard fn_body.type_idx < mod.types.len else { return WasmError.TypeValidationFailed; }
    let ft = mod.types[fn_body.type_idx];
    let p_len:   i64 = ft.param_len;
    let loc_len: i64 = fn_body.total_locals;
    let r_len:   i64 = ft.result_len;
    let total_locals = p_len + loc_len;
    guard total_locals <= mod.limits.max_locals_per_fn else { return WasmError.ValidationFailed; }
    let use_ext_locals = total_locals > 192;
    let code = func_code_slice(mod, fn_body);
    guard code.len > 0 else { return WasmError.InvalidCodeBody; }

    let ir_start = mod.ir.len as! u32;
    reset_comp_state(
        st,
        total_locals,
        if use_ext_locals { MAX_FRAME_SLOTS + total_locals } else { max(total_locals, r_len) },
        mod.import_func_count + (mod.funcs.len as! u32),
        ft.param_start,
        ft.param_len,
        fn_body.local_start,
        fn_body.local_decl_len,
        use_ext_locals,
    );

    var has_ref = false;
    var fast_i: i64 = 0;
    let ps_i: i64 = ft.param_start;
    guard ps_i >= 0 && ps_i <= mod.type_vals.len - p_len else { return WasmError.TypeValidationFailed; }
    let pvals = mod.type_vals[ps_i..ps_i + p_len];
    for i in p_len {
        let vt = pvals[i];
        if vt == ValType.V128 { mod.uses_v128 = true; }
        if fast_i < 64 {
            st.local_fast[fast_i] = vt;
            fast_i += 1;
        }
    }
    let ld_start: i64 = fn_body.local_start;
    let ld_len:   i64 = fn_body.local_decl_len;
    guard ld_start >= 0 && ld_start <= mod.local_decls.len - ld_len else { return WasmError.ValidationFailed; }
    let ldecls = mod.local_decls[ld_start..ld_start + ld_len];
    for g in ld_len {
        let decl = ldecls[g];
        if decl.val_type == ValType.FuncRef || decl.val_type == ValType.ExternRef { has_ref = true; }
        if decl.val_type == ValType.V128 { mod.uses_v128 = true; }
        let take = min(decl.count as i64, 64 - fast_i);
        for _ in take {
            st.local_fast[fast_i] = decl.val_type;
            fast_i += 1;
        }
    }
    st.local_fast_len = fast_i;

    push_ctrl(st, CompCtrl {
        kind:          CTRL_KIND_FUNC,
        start_pc:      ir_start,
        base_depth:    0,
        param_start:   ft.param_start,
        params_arity:  ft.param_len,
        res_start:     ft.result_start,
        results_arity: ft.result_len,
        ..
    });

    var ip: i64 = 0;
    while ip < code.len {
        let op = code[ip];
        ip += 1;
        st.block_ops += 1;
        let cur_idx = st.ctrl_len - 1;

        if op == OP_BLOCK || op == OP_LOOP || op == OP_IF {
            var next_ctrl = CompCtrl { .. };
            guard parse_block_ctrl(mod, code, ip, next_ctrl)
                && st.ctrl_len < mod.limits.max_control_depth
            else {
                return WasmError.ValidationFailed;
            }
            var if_br: i64 = -1;
            var cond_v = VSlot { .. };
            if op == OP_IF {
                let cv, ok_c = pop_typed(st, ValType.I32);
                guard ok_c else { return WasmError.TypeValidationFailed; }
                cond_v = cv;
            }
            let pa_i: i64 = next_ctrl.params_arity;
            let unreach = cur_unreach(st);
            var base_d: i64 = st.vstack_len;
            if !unreach {
                guard st.vstack_len >= cur_base_depth(st) + pa_i else { return WasmError.TypeValidationFailed; }
                base_d = st.vstack_len - pa_i;
                for j in pa_i {
                    let v = st.vstack[base_d + j];
                    if !v.poly && v.vt != ctrl_param_vt(mod, next_ctrl, j) { return WasmError.TypeValidationFailed; }
                }
                let moved = preserve_all_locals(mod, st, st.vstack_len);
                if pa_i > 0 {
                    guard materialize_range_to_base(mod, st, base_d, pa_i) else { return WasmError.ValidationFailed; }
                }
                if op == OP_IF {
                    let fuel = ir_fuel_byte(st.block_ops);
                    st.block_ops = 0;
                    if !moved && pa_i == 0 {
                        if_br = try_fuse_cmp_branch(mod, st, cond_v, true, 0, fuel);
                    }
                    if if_br < 0 {
                        let r_c = ensure_in_reg(mod, st, cond_v, st.vstack_len);
                        if_br = emit_ir(mod, st, IrInstr { op: IrOp.BrIfZero, r0: fuel, r1: r_c, imm: 0, .. });
                    }
                } else if op == OP_LOOP {
                    clear_peephole(st);
                }
            } else {
                // Validate block params against unreachable polymorphic stack, then start nested frame at base.
                var j = pa_i - 1;
                while j >= 0 {
                    let _, ok_p = pop_typed(st, ctrl_param_vt(mod, next_ctrl, j));
                    guard ok_p else { return WasmError.TypeValidationFailed; }
                    j -= 1;
                }
                base_d = st.vstack_len;
                for k in pa_i {
                    guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ctrl_param_vt(mod, next_ctrl, k), .. }) else {
                        return WasmError.ValidationFailed;
                    }
                }
            }
            next_ctrl.kind = if op == OP_LOOP { CTRL_KIND_LOOP } else if op == OP_IF { CTRL_KIND_IF } else { CTRL_KIND_BLOCK };
            next_ctrl.start_pc = mod.ir.len as! u32;
            next_ctrl.if_br_idx = if_br;
            next_ctrl.base_depth = base_d;
            next_ctrl.unreachable = unreach;
            push_ctrl(st, next_ctrl);
        } else if op == OP_ELSE {
            guard st.ctrl_len > 1 else { return WasmError.ValidationFailed; }
            let f = st.ctrl[cur_idx];
            guard f.kind == CTRL_KIND_IF && !f.has_else else { return WasmError.ValidationFailed; }
            guard validate_ctrl_types(mod, st, f, false, true) else { return WasmError.TypeValidationFailed; }
            st.ctrl[cur_idx].has_else = true;

            let parent_unreach = st.ctrl[cur_idx - 1].unreachable;
            if !parent_unreach {
                if !f.unreachable {
                    let ra_i: i64 = f.results_arity;
                    if ra_i > 0 {
                        guard materialize_range_to_base(mod, st, f.base_depth, ra_i) else {
                            return WasmError.ValidationFailed;
                        }
                    }
                    let fuel = ir_fuel_byte(st.block_ops);
                    st.block_ops = 0;
                    let end_br = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: fuel, imm: 0, .. });
                    guard add_fixup(st, end_br, cur_idx) else { return WasmError.ValidationFailed; }
                }
                if f.if_br_idx >= 0 { mod.ir[f.if_br_idx].imm = mod.ir.len as! u32; }
            }
            st.ctrl[cur_idx].unreachable = parent_unreach;
            st.vstack_len = f.base_depth;
            for j in f.params_arity as i64 {
                let h = if parent_unreach { 0 } else { home_slot(st, f.base_depth + j) };
                let _ = push_vslot(st, VSlot { kind: VK_TEMP, vt: ctrl_param_vt(mod, f, j), reg: h, .. });
            }
            clear_peephole(st);
        } else if op == OP_END {
            guard st.ctrl_len > 0 else { return WasmError.ValidationFailed; }
            let closed = st.ctrl[cur_idx];
            guard validate_ctrl_types(mod, st, closed, false, true) else { return WasmError.TypeValidationFailed; }
            if closed.kind == CTRL_KIND_IF && !closed.has_else {
                guard closed.params_arity == closed.results_arity else { return WasmError.TypeValidationFailed; }
                for j in closed.params_arity as i64 {
                    guard ctrl_param_vt(mod, closed, j) == ctrl_result_vt(mod, closed, j) else {
                        return WasmError.TypeValidationFailed;
                    }
                }
            }

            let ra_i: i64 = closed.results_arity;
            if closed.kind == CTRL_KIND_FUNC {
                st.ctrl_len = 0;
                guard ip == code.len else { return WasmError.ValidationFailed; }
                let fuel = ir_fuel_byte(st.block_ops);
                if closed.fixup_head >= 0 {
                    if !closed.unreachable && ra_i > 0 {
                        guard materialize_range_to_base(mod, st, 0, ra_i) else {
                            return WasmError.ValidationFailed;
                        }
                    }
                    patch_fixups(mod, st, 0, mod.ir.len as! u32);
                    st.vstack_len = 0;
                    for j in ra_i {
                        let _ = push_vslot(st, VSlot {
                            kind: VK_TEMP, vt: ctrl_result_vt(mod, closed, j), reg: home_slot(st, j), ..
                        });
                    }
                    guard emit_return_epilogue(mod, st, ra_i, fuel) else { return WasmError.ValidationFailed; }
                } else if !closed.unreachable {
                    guard emit_return_epilogue(mod, st, ra_i, fuel) else { return WasmError.ValidationFailed; }
                } else {
                    let _ = emit_ir(mod, st, IrInstr { op: IrOp.TrapUnreach, .. });
                }
                break;
            }

            let parent_unreach = st.ctrl[cur_idx - 1].unreachable;
            if !parent_unreach {
                if !closed.unreachable && ra_i > 0 {
                    guard materialize_range_to_base(mod, st, closed.base_depth, ra_i) else {
                        return WasmError.ValidationFailed;
                    }
                }
                let end_pc = mod.ir.len as! u32;
                if closed.kind == CTRL_KIND_IF && !closed.has_else && closed.if_br_idx >= 0 {
                    mod.ir[closed.if_br_idx].imm = end_pc;
                }
                patch_fixups(mod, st, cur_idx, end_pc);
            }
            st.ctrl_len = cur_idx;
            st.vstack_len = closed.base_depth;
            for j in ra_i {
                let h = if parent_unreach { 0 } else { home_slot(st, closed.base_depth + j) };
                if !parent_unreach { touch_reg(st, h); }
                let _ = push_vslot(st, VSlot { kind: VK_TEMP, vt: ctrl_result_vt(mod, closed, j), reg: h, .. });
            }
            clear_peephole(st);
        } else {
            let err = compile_non_ctrl_op(mod, st, code, ip, op);
            guard err == WasmError.Ok else { return err; }
        }
    }

    guard st.ctrl_len == 0 && ip == code.len && !st.slot_overflow else {
        return WasmError.ValidationFailed;
    }
    let frame_slots: u16 = if st.ext_locals {
        (MAX_FRAME_SLOTS + total_locals) as! u16
    } else {
        guard st.max_reg <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        max(st.max_reg, 1) as! u16
    };
    let ir_end = mod.ir.len as! u32;
    mod.funcs[fn_idx].ir_start = ir_start;
    mod.funcs[fn_idx].ir_len = ir_end - ir_start;
    mod.funcs[fn_idx].frame_slots = frame_slots;
    mod.funcs[fn_idx].param_count = ft.param_len;
    mod.funcs[fn_idx].non_param_locals = fn_body.total_locals as! u16;
    mod.funcs[fn_idx].result_count = ft.result_len;
    mod.funcs[fn_idx].entry_fuel = max(min(st.block_ops, 255), 1) as! u16;
    mod.funcs[fn_idx].has_ref_locals = has_ref;
    mod.funcs[fn_idx].ext_locals = st.ext_locals;
    return WasmError.Ok;
}

// Validates module resource limits, section consistency, and compiles every function body to IR.
fn validate_module(mod: Module&) -> WasmError {
    if mod.data_count >= 0 && mod.data_segments.len != mod.data_count { return WasmError.SectionSizeMismatch; }
    if mod.memories.len > 0 && mod.memories[0].limits.min > mod.limits.max_memory_pages {
        return WasmError.MemoryLimitExceeded;
    }
    for ti in mod.tables.len {
        if mod.tables[ti].limits.min > mod.limits.max_table_elements {
            return WasmError.TableLimitExceeded;
        }
    }

    if mod.ir.len > 0 { mod.ir.clear(); }
    if mod.const64.len > 0 { mod.const64.clear(); }
    if mod.br_tables.len > 0 { mod.br_tables.clear(); }
    if mod.br_targets.len > 0 { mod.br_targets.clear(); }
    mod.uses_v128 = false;

    var st = CompState { .. };
    for f_idx in mod.funcs.len {
        let err = validate_function(mod, st, f_idx);
        guard err == WasmError.Ok else { return err; }
    }
    if mod.const64.len > 0 && mod.const64.len < 256 {
        mod.const64.resize(256, 0);
    }
    mod.validated = true;
    return WasmError.Ok;
}

// Decodes and validates a WebAssembly binary module into `mod` under `limits`.
fn parse_module(
    mod:       Module&,
    raw_bytes: const u8[:],
    limits:    SandboxLimits = SandboxLimits { .. },
) -> WasmError {
    let err_dec = decode_module(mod, raw_bytes, limits);
    guard err_dec == WasmError.Ok else { return err_dec; }
    return validate_module(mod);
}
