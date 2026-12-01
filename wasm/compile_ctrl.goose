// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Structured WebAssembly control-flow lowering (`block`, `loop`, `if`/`else`/`end`, `br`, `br_if`, `br_table`)
// and peephole compare-branch / loop-counter superinstruction fusion.
namespace gosling;

import std;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .module;
import .ir_builder;

// Attempts to fuse `i32.add/add_imm + cmp + br_if` into loop-counter superinstructions.
fn try_fuse_loop_inc_branch(
    ir:       IrInstr[>..<]&,
    st:       CompState&,
    idx:      i64,
    fused_op: IrOp,
    r1:       u8,
    r2:       u8,
    target:   u32,
    fuel:     u8,
) -> i64 {
    guard st.last_tee_ir == idx - 1 && idx >= 1 && idx < ir.len else { return -1; }
    let add_ins = ir[idx - 1];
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
    guard norm_op == IrOp.BrIfI32LtS || norm_op == IrOp.BrIfI32LeS || norm_op == IrOp.BrIfI32LtU
        || norm_op == IrOp.BrIfI32LeU || norm_op == IrOp.BrIfI32Ne
    else {
        return -1;
    }

    if add_ins.op == IrOp.I32AddImm && add_ins.r0 == add_ins.r1 && add_ins.imm == 1 {
        let super_op = match norm_op {
            BrIfI32LtS => IrOp.I32IncBrIfLtS,
            BrIfI32LeS => IrOp.I32IncBrIfLeS,
            BrIfI32LtU => IrOp.I32IncBrIfLtU,
            BrIfI32LeU => IrOp.I32IncBrIfLeU,
            _ => IrOp.I32IncBrIfNe,
        };
        ir[idx - 1] = IrInstr { op: super_op, r0: k, r1: bound_r, r2: fuel, imm: target };
        ir.resize(idx, IrInstr { .. });
        clear_peephole(st);
        return idx - 1;
    }
    if add_ins.op == IrOp.I32AddImm && add_ins.r0 == add_ins.r1
        && add_ins.imm >= 2 && add_ins.imm <= 255 && norm_op == IrOp.BrIfI32Ne
    {
        ir[idx - 1] = IrInstr {
            op: IrOp.I32AddImmBrIfNe, r0: k, r1: bound_r, r2: add_ins.imm as! u8, imm: target,
        };
        ir.resize(idx, IrInstr { .. });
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
        ir[idx - 1] = IrInstr { op: super_op, r0: k, r1: step_r, r2: bound_r, imm: target };
        ir.resize(idx, IrInstr { .. });
        clear_peephole(st);
        return idx - 1;
    }
    return -1;
}

// Attempts to fuse the immediately preceding comparison instruction with `br_if` (negate=false)
// or `if` (negate=true). Returns the rewritten IR index, or -1 if fusion does not apply.
fn try_fuse_cmp_branch(
    ir:     IrInstr[>..<]&,
    st:     CompState&,
    cond:   VSlot,
    negate: bool,
    target: u32,
    fuel:   u8,
) -> i64 {
    let idx = st.last_cmp_ir;
    guard !cur_dead(st) && cond.kind == VK_TEMP && idx >= 0 && idx < ir.len && idx == ir.len - 1 else { return -1; }
    let prev = ir[idx];
    guard prev.r0 == cond.reg else { return -1; }

    var fused_op = IrOp.Nop;
    let r1 = prev.r1;
    var r2 = prev.r2;

    if prev.op == IrOp.I32Eqz {
        fused_op = if negate { IrOp.BrIf } else { IrOp.BrIfZero };
        ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, imm: target, .. };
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
        let super_idx = try_fuse_loop_inc_branch(ir, st, idx, fused_op, r1, r2, target, fuel);
        if super_idx >= 0 { return super_idx; }
        guard idx < ir.len else { return -1; }
        ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, r2: r2, imm: target };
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
    } else if !st.for_linking && prev.op == IrOp.F64CmpConst && prev.imm <= 255 {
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
            let fadd = ir[idx - 1];
            if fadd.op == IrOp.F64Add && fadd.r0 == r1 {
                ir[idx - 1] = IrInstr {
                    op: IrOp.F64AddBrIfGtConst, r0: fadd.r1, r1: fadd.r2, r2: r2, imm: target,
                };
                ir.resize(idx, IrInstr { .. });
                clear_peephole(st);
                return idx - 1;
            }
        }
    }

    guard fused_op != IrOp.Nop else { return -1; }
    ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, r2: r2, imm: target };
    clear_peephole(st);
    return idx;
}

fn compile_branch(mod: Module&, st: CompState&, depth: u32, is_cond: bool) -> WasmError {
    let ctrl_top = st.ctrl.len;
    let d_i: i64 = depth;
    let t_idx = ctrl_top - 1 - d_i;
    guard d_i >= 0 && d_i < ctrl_top && t_idx >= 0 && t_idx < st.ctrl.len else { return WasmError.ValidationFailed; }
    let tf = st.ctrl[t_idx];
    let arity = ctrl_branch_arity(tf);
    let fuel = ir_fuel_byte(st.block_ops);

    if !is_cond {
        guard validate_ctrl_types(mod, st, tf, true, false) else { return WasmError.TypeValidationFailed; }
        if !cur_dead(st) {
            st.block_ops = 0;
            if tf.kind == CTRL_KIND_FUNC {
                guard emit_return_epilogue(mod.ir, mod.const64, st, arity, fuel) else {
                    return WasmError.ValidationFailed;
                }
                mark_unreachable(st);
                return WasmError.Ok;
            }
            if arity > 0 {
                guard materialize_range_to_base(mod.ir, mod.const64, st, tf.base_depth, arity) else {
                    return WasmError.ValidationFailed;
                }
            }
            if tf.kind == CTRL_KIND_LOOP {
                let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: fuel, imm: tf.start_pc, .. });
            } else {
                let br_idx = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: fuel, imm: 0, .. });
                guard add_fixup(mod, st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
            }
        }
        mark_unreachable(st);
        return WasmError.Ok;
    }

    let cond_v, ok_c = pop_typed(st, ValType.I32);
    guard ok_c else { return WasmError.TypeValidationFailed; }
    guard validate_ctrl_types(mod, st, tf, true, false) else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        // W3C spec: `br_if` leaves its branch values (with target's concrete types/qualifiers) on the stack.
        for _ in arity {
            let _, _ = pop_any(st);
        }
        for k in arity {
            guard push_vslot(
                st, VSlot { kind: VK_TEMP, vt: ctrl_branch_vt(mod, tf, k), rq: ctrl_branch_rq(mod, tf, k), .. },
            ) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }

    let needs_shift = arity > 0 && (st.vstack.len - arity != tf.base_depth);
    st.block_ops = 0;

    if !needs_shift {
        if arity > 0 {
            guard materialize_range_to_base(mod.ir, mod.const64, st, tf.base_depth, arity) else {
                return WasmError.ValidationFailed;
            }
        }
        let target_pc = if tf.kind == CTRL_KIND_LOOP { tf.start_pc } else { 0 };
        var br_idx = try_fuse_cmp_branch(mod.ir, st, cond_v, false, target_pc, fuel);
        let tidx = st.last_tee_ir;
        if br_idx < 0 && cond_v.kind == VK_LOCAL && tidx >= 0 && tidx < mod.ir.len && tidx == mod.ir.len - 1 {
            let prev_t = mod.ir[tidx];
            if prev_t.op == IrOp.I32AddImm && prev_t.r0 == cond_v.reg && prev_t.r1 == cond_v.reg
                && prev_t.imm == 0xFFFFFFFF
            {
                br_idx = tidx;
                mod.ir[tidx] = IrInstr {
                    op: IrOp.I32DecBrIf, r0: prev_t.r0, r1: fuel, imm: target_pc, ..
                };
                clear_peephole(st);
            }
        }
        if br_idx < 0 {
            let r_c = ensure_in_reg(mod.ir, mod.const64, st, cond_v, st.vstack.len);
            br_idx = emit_ir(mod.ir, st, IrInstr { op: IrOp.BrIf, r0: fuel, r1: r_c, imm: target_pc, .. });
        }
        if tf.kind != CTRL_KIND_LOOP {
            guard add_fixup(mod, st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
        }
        if arity > 0 && st.vstack.len >= arity {
            let w_start = st.vstack.len - arity;
            for k in arity {
                let wi = w_start + k;
                if wi >= 0 && wi < st.vstack.len {
                    st.vstack[wi].vt = ctrl_branch_vt(mod, tf, k);
                    st.vstack[wi].rq = ctrl_branch_rq(mod, tf, k);
                }
            }
        }
        return WasmError.Ok;
    }

    let r_c = ensure_in_reg(mod.ir, mod.const64, st, cond_v, st.vstack.len);
    let skip_idx = emit_ir(mod.ir, st, IrInstr { op: IrOp.BrIfZero, r0: fuel, r1: r_c, imm: 0, .. });
    if tf.kind == CTRL_KIND_FUNC {
        guard emit_return_epilogue(mod.ir, mod.const64, st, arity, 1) else { return WasmError.ValidationFailed; }
    } else {
        guard materialize_range_to_base(mod.ir, mod.const64, st, tf.base_depth, arity) else {
            return WasmError.ValidationFailed;
        }
        if tf.kind == CTRL_KIND_LOOP {
            let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: 1, imm: tf.start_pc, .. });
        } else {
            let br_idx = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: 1, imm: 0, .. });
            guard add_fixup(mod, st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
        }
    }
    if skip_idx >= 0 && skip_idx < mod.ir.len {
        mod.ir[skip_idx].imm = mod.ir.len as! u32;
    }
    if arity > 0 && st.vstack.len >= arity {
        let w_start = st.vstack.len - arity;
        for k in arity {
            let wi = w_start + k;
            if wi >= 0 && wi < st.vstack.len {
                st.vstack[wi].vt = ctrl_branch_vt(mod, tf, k);
                st.vstack[wi].rq = ctrl_branch_rq(mod, tf, k);
            }
        }
    }
    return WasmError.Ok;
}

fn compile_br_table(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let count, ok_c = decode_u32_leb(code, ip);
    guard ok_c && count <= mod.limits.max_br_table_targets else { return WasmError.ValidationFailed; }
    let ctrl_top = st.ctrl.len;
    let depths_ip = ip;
    let depths_len: i64 = count;
    for _ in depths_len {
        let d, ok_d = decode_u32_leb(code, ip);
        guard ok_d && d < ctrl_top else { return WasmError.ValidationFailed; }
    }
    let def_d, ok_def = decode_u32_leb(code, ip);
    guard ok_def && def_d < ctrl_top else { return WasmError.ValidationFailed; }

    let idx_v, ok_iv = pop_typed(st, ValType.I32);
    guard ok_iv else { return WasmError.TypeValidationFailed; }
    let def_ti = ctrl_top - 1 - def_d;
    guard def_ti >= 0 && def_ti < st.ctrl.len else { return WasmError.ValidationFailed; }
    let def_tf = st.ctrl[def_ti];
    let def_arity = ctrl_branch_arity(def_tf);
    guard validate_ctrl_types(mod, st, def_tf, true, false) else { return WasmError.TypeValidationFailed; }
    var scan_ip = depths_ip;
    for _ in depths_len {
        let d, _ = decode_u32_leb(code, scan_ip);
        let ti = ctrl_top - 1 - d;
        guard ti >= 0 && ti < st.ctrl.len else { return WasmError.ValidationFailed; }
        let tf = st.ctrl[ti];
        guard ctrl_branch_arity(tf) == def_arity else { return WasmError.TypeValidationFailed; }
        guard validate_ctrl_types(mod, st, tf, true, false) else { return WasmError.TypeValidationFailed; }
    }
    if cur_dead(st) {
        mark_unreachable(st);
        return WasmError.Ok;
    }

    let r_idx = ensure_in_reg(mod.ir, mod.const64, st, idx_v, st.vstack.len);
    let fuel = ir_fuel_byte(st.block_ops);
    st.block_ops = 0;

    let bt_idx = mod.br_tables.len as! u32;
    let tgt_start = mod.br_targets.len as! u32;
    let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.BrTable, r0: fuel, r1: r_idx, imm: bt_idx, .. });
    for _ in depths_len { mod.br_targets.push(0); }
    let def_slot = mod.br_targets.len;
    mod.br_targets.push(0);
    mod.br_tables.push(BrTableDesc { start: tgt_start, count: count, default_pc: def_slot as! u32 });

    let ts_i: i64 = tgt_start;
    var emit_ip = depths_ip;
    for j in depths_len + 1 {
        let d = if j < depths_len {
            let dv, _ = decode_u32_leb(code, emit_ip);
            dv
        } else {
            def_d
        };
        let t_idx = ctrl_top - 1 - d;
        guard t_idx >= 0 && t_idx < st.ctrl.len else { return WasmError.ValidationFailed; }
        let tf = st.ctrl[t_idx];
        let arity = ctrl_branch_arity(tf);
        let tbl_pos = ts_i + j;
        guard tbl_pos < mod.br_targets.len else { return WasmError.ValidationFailed; }
        if tf.kind != CTRL_KIND_FUNC && arity == 0 {
            if tf.kind == CTRL_KIND_LOOP {
                mod.br_targets[tbl_pos] = tf.start_pc;
            } else {
                guard add_fixup(mod, st, tbl_pos, t_idx, true) else { return WasmError.ValidationFailed; }
            }
        } else {
            mod.br_targets[tbl_pos] = mod.ir.len as! u32;
            clear_peephole(st);
            if tf.kind == CTRL_KIND_FUNC {
                guard emit_return_epilogue(mod.ir, mod.const64, st, arity, 1) else {
                    return WasmError.ValidationFailed;
                }
            } else {
                guard materialize_range_to_base(mod.ir, mod.const64, st, tf.base_depth, arity, false) else {
                    return WasmError.ValidationFailed;
                }
                if tf.kind == CTRL_KIND_LOOP {
                    let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: 1, imm: tf.start_pc, .. });
                } else {
                    let br_i = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: 1, imm: 0, .. });
                    guard add_fixup(mod, st, br_i, t_idx) else { return WasmError.ValidationFailed; }
                }
            }
        }
    }
    mark_unreachable(st);
    return WasmError.Ok;
}

// Lowers Wasm 3.0 `br_on_null` / `br_on_non_null` using `RefIsNull` + conditional branch.
fn compile_br_on_null(mod: Module&, st: CompState&, depth: u32, on_non_null: bool) -> WasmError {
    let ctrl_top = st.ctrl.len;
    let d_i: i64 = depth;
    let t_idx = ctrl_top - 1 - d_i;
    guard d_i >= 0 && d_i < ctrl_top && t_idx >= 0 && t_idx < st.ctrl.len else { return WasmError.ValidationFailed; }
    let tf = st.ctrl[t_idx];
    let arity = ctrl_branch_arity(tf);
    let fuel = ir_fuel_byte(st.block_ops);

    let ref_v, ok_r = pop_any(st);
    guard ok_r && (ref_v.poly || is_ref_type(ref_v.vt)) else { return WasmError.TypeValidationFailed; }

    if on_non_null {
        guard arity >= 1 else { return WasmError.TypeValidationFailed; }
        let top_vt = ctrl_branch_vt(mod, tf, arity - 1);
        let top_rq = ctrl_branch_rq(mod, tf, arity - 1);
        let nn_rq = ref_v.rq | REFQ_NON_NULL;
        guard is_ref_type(top_vt) && (ref_v.poly || ref_type_matches(mod, ref_v.vt, nn_rq, top_vt, top_rq)) else {
            return WasmError.TypeValidationFailed;
        }
        guard push_vslot(
            st, VSlot { kind: ref_v.kind, vt: top_vt, rq: top_rq, poly: false, reg: ref_v.reg, bits: ref_v.bits },
        ) else {
            return WasmError.ValidationFailed;
        }
        guard validate_ctrl_types(mod, st, tf, true, false) else { return WasmError.TypeValidationFailed; }
        if !cur_dead(st) {
            st.block_ops = 0;
            let top_i = st.vstack.len - 1;
            guard top_i >= 0 && top_i < st.vstack.len else { return WasmError.ValidationFailed; }
            let r_ref = ensure_in_reg(mod.ir, mod.const64, st, st.vstack[top_i], top_i);
            let r_cond = home_slot(st, st.vstack.len);
            touch_reg(st, r_cond);
            let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.RefIsNull, r0: r_cond, r1: r_ref, .. });
            let skip_idx = emit_ir(mod.ir, st, IrInstr { op: IrOp.BrIf, r0: fuel, r1: r_cond, imm: 0, .. });
            if tf.kind == CTRL_KIND_FUNC {
                guard emit_return_epilogue(mod.ir, mod.const64, st, arity, 1) else { return WasmError.ValidationFailed; }
            } else {
                guard materialize_range_to_base(mod.ir, mod.const64, st, tf.base_depth, arity, false) else {
                    return WasmError.ValidationFailed;
                }
                if tf.kind == CTRL_KIND_LOOP {
                    let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: 1, imm: tf.start_pc, .. });
                } else {
                    let br_i = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: 1, imm: 0, .. });
                    guard add_fixup(mod, st, br_i, t_idx) else { return WasmError.ValidationFailed; }
                }
            }
            if skip_idx >= 0 && skip_idx < mod.ir.len { mod.ir[skip_idx].imm = mod.ir.len as! u32; }
            let _, _ = pop_any(st);
            let keep = arity - 1;
            let vlen = st.vstack.len;
            if keep > 0 && vlen >= keep {
                let start = vlen - keep;
                for k in keep {
                    let idx = start + k;
                    if idx >= 0 && idx < st.vstack.len {
                        st.vstack[idx].vt = ctrl_branch_vt(mod, tf, k);
                        st.vstack[idx].rq = ctrl_branch_rq(mod, tf, k);
                    }
                }
            }
        } else {
            for _ in arity { let _, _ = pop_any(st); }
            for k in arity - 1 {
                guard push_vslot(
                    st, VSlot { kind: VK_TEMP, vt: ctrl_branch_vt(mod, tf, k), rq: ctrl_branch_rq(mod, tf, k), .. },
                ) else {
                    return WasmError.ValidationFailed;
                }
            }
        }
        return WasmError.Ok;
    }

    guard validate_ctrl_types(mod, st, tf, true, false) else { return WasmError.TypeValidationFailed; }
    let out_rq = ref_v.rq | REFQ_NON_NULL;
    if !cur_dead(st) {
        st.block_ops = 0;
        let ref_depth = st.vstack.len;
        let r_ref = ensure_in_reg(mod.ir, mod.const64, st, ref_v, ref_depth);
        let r_cond = home_slot(st, ref_depth + 1);
        touch_reg(st, r_cond);
        let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.RefIsNull, r0: r_cond, r1: r_ref, .. });
        let skip_idx = emit_ir(mod.ir, st, IrInstr { op: IrOp.BrIfZero, r0: fuel, r1: r_cond, imm: 0, .. });
        if tf.kind == CTRL_KIND_FUNC {
            guard emit_return_epilogue(mod.ir, mod.const64, st, arity, 1) else { return WasmError.ValidationFailed; }
        } else {
            if arity > 0 {
                guard materialize_range_to_base(mod.ir, mod.const64, st, tf.base_depth, arity, false) else {
                    return WasmError.ValidationFailed;
                }
            }
            if tf.kind == CTRL_KIND_LOOP {
                let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: 1, imm: tf.start_pc, .. });
            } else {
                let br_i = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: 1, imm: 0, .. });
                guard add_fixup(mod, st, br_i, t_idx) else { return WasmError.ValidationFailed; }
            }
        }
        if skip_idx >= 0 && skip_idx < mod.ir.len { mod.ir[skip_idx].imm = mod.ir.len as! u32; }
        let vlen = st.vstack.len;
        if arity > 0 && vlen >= arity {
            let start = vlen - arity;
            for k in arity {
                let idx = start + k;
                if idx >= 0 && idx < st.vstack.len {
                    st.vstack[idx].vt = ctrl_branch_vt(mod, tf, k);
                    st.vstack[idx].rq = ctrl_branch_rq(mod, tf, k);
                }
            }
        }
        let out_kind = if ref_v.kind == VK_LOCAL { VK_LOCAL } else { VK_TEMP };
        guard push_vslot(st, VSlot { kind: out_kind, vt: ref_v.vt, rq: out_rq, poly: ref_v.poly, reg: r_ref, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    for _ in arity { let _, _ = pop_any(st); }
    for k in arity {
        guard push_vslot(
            st, VSlot { kind: VK_TEMP, vt: ctrl_branch_vt(mod, tf, k), rq: ctrl_branch_rq(mod, tf, k), .. },
        ) else {
            return WasmError.ValidationFailed;
        }
    }
    let dead_out_rq = if ref_v.poly { out_rq | REFQ_POLY_REF } else { out_rq };
    let dead_out_vt = if ref_v.poly { ValType.FuncRef } else { ref_v.vt };
    guard push_vslot(st, VSlot { kind: VK_TEMP, vt: dead_out_vt, rq: dead_out_rq, poly: ref_v.poly, .. }) else {
        return WasmError.ValidationFailed;
    }
    return WasmError.Ok;
}

// Lowers Wasm 3.0 `try_table` (`0x1F`): validates catch clauses against enclosing labels and
// records zero-cost static `ExnHandler` intervals spanning `[body_start_pc, body_end_pc)`.
fn compile_try_table(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    var next_ctrl = CompCtrl { .. };
    guard parse_block_ctrl(mod, code, ip, next_ctrl) && st.ctrl.len < mod.limits.max_control_depth else {
        return WasmError.ValidationFailed;
    }
    let catch_cnt, ok_cc = decode_u32_leb(code, ip);
    guard ok_cc && catch_cnt <= 256 else { return WasmError.ValidationFailed; }

    let dead = cur_dead(st);
    let h_start = mod.exn_handlers.len as! u32;
    let ctrl_top = st.ctrl.len;
    for _ in catch_cnt as i64 {
        let p = ip;
        guard p >= 0 && p < code.len else { return WasmError.ValidationFailed; }
        let kind = code[p];
        ip = p + 1;
        guard kind <= CATCH_ALL_REF else { return WasmError.ValidationFailed; }
        var tag_idx:     u32 = 0;
        var param_cnt:   u16 = 0;
        var param_start: u32 = 0;
        if kind == CATCH_TAG || kind == CATCH_TAG_REF {
            let tg, ok_t = decode_u32_leb(code, ip);
            let tgi: i64 = tg;
            guard ok_t && tgi >= 0 && tgi < mod.tags.len else { return WasmError.ValidationFailed; }
            let ti: i64 = mod.tags[tgi].type_idx;
            guard ti >= 0 && ti < mod.types.len else { return WasmError.ValidationFailed; }
            tag_idx = tg;
            param_cnt = mod.types[ti].param_len;
            param_start = mod.types[ti].param_start;
        }
        let depth, ok_d = decode_u32_leb(code, ip);
        let d_i: i64 = depth;
        let t_idx = ctrl_top - 1 - d_i;
        guard ok_d && d_i >= 0 && d_i < ctrl_top && t_idx >= 0 && t_idx < st.ctrl.len else {
            return WasmError.ValidationFailed;
        }
        let tf = st.ctrl[t_idx];
        let want_ref: i64 = if kind == CATCH_TAG_REF || kind == CATCH_ALL_REF { 1 } else { 0 };
        let pc_i:     i64 = param_cnt;
        let ps_i:     i64 = param_start;
        let expect_arity = pc_i + want_ref;
        guard ctrl_branch_arity(tf) == expect_arity else { return WasmError.TypeValidationFailed; }
        for j in pc_i {
            let p_i = ps_i + j;
            guard p_i >= 0 && p_i < mod.type_vals.len && p_i < mod.type_quals.len else {
                return WasmError.TypeValidationFailed;
            }
            guard ref_type_matches(
                mod, mod.type_vals[p_i], mod.type_quals[p_i], ctrl_branch_vt(mod, tf, j), ctrl_branch_rq(mod, tf, j),
            ) else {
                return WasmError.TypeValidationFailed;
            }
        }
        if want_ref == 1 {
            guard ref_type_matches(
                mod, ValType.ExnRef, REFQ_NON_NULL, ctrl_branch_vt(mod, tf, pc_i), ctrl_branch_rq(mod, tf, pc_i),
            ) else {
                return WasmError.TypeValidationFailed;
            }
        }
        if !dead {
            let dst_slot = home_slot(st, tf.base_depth);
            let bd_i: i64 = tf.base_depth;
            for k in expect_arity { touch_reg(st, home_slot(st, bd_i + k)); }
            let h_idx = mod.exn_handlers.len;
            let tgt_pc = if tf.kind == CTRL_KIND_LOOP { tf.start_pc } else { 0 };
            mod.exn_handlers.push(ExnHandler {
                start_pc:    0,
                end_pc:      0,
                target_pc:   tgt_pc,
                tag_idx:     tag_idx,
                dst_slot:    dst_slot,
                kind:        kind,
                param_count: param_cnt,
                depth:       ctrl_top as! u16,
            });
            if tf.kind != CTRL_KIND_LOOP {
                guard add_catch_fixup(mod, st, h_idx, t_idx) else { return WasmError.ValidationFailed; }
            }
        }
    }
    let h_end = mod.exn_handlers.len as! u32;

    let pa_i: i64 = next_ctrl.params_arity;
    let unreach = cur_unreach(st);
    var base_d: i64 = st.vstack.len;
    if !unreach {
        guard st.vstack.len >= cur_base_depth(st) + pa_i else { return WasmError.TypeValidationFailed; }
        base_d = st.vstack.len - pa_i;
        for j in pa_i {
            let vj = base_d + j;
            guard vj >= 0 && vj < st.vstack.len else { return WasmError.TypeValidationFailed; }
            let v = st.vstack[vj];
            let pvt = ctrl_param_vt(mod, next_ctrl, j);
            let prq = ctrl_param_rq(mod, next_ctrl, j);
            if v.poly {
                if (v.rq & REFQ_POLY_REF) != 0 && !is_ref_type(pvt) { return WasmError.TypeValidationFailed; }
            } else if !ref_type_matches(mod, v.vt, v.rq, pvt, prq) {
                return WasmError.TypeValidationFailed;
            }
            st.vstack[vj].vt = pvt;
            st.vstack[vj].rq = prq;
        }
        if !dead {
            let _ = preserve_all_locals(mod.ir, mod.const64, st, st.vstack.len);
            if pa_i > 0 {
                guard materialize_range_to_base(mod.ir, mod.const64, st, base_d, pa_i) else {
                    return WasmError.ValidationFailed;
                }
            }
        }
    } else {
        for k in pa_i {
            let pi = pa_i - 1 - k;
            let _, ok_p = pop_typed_rq(mod, st, ctrl_param_vt(mod, next_ctrl, pi), ctrl_param_rq(mod, next_ctrl, pi));
            guard ok_p else { return WasmError.TypeValidationFailed; }
        }
        base_d = st.vstack.len;
        for k in pa_i {
            guard push_vslot(
                st, VSlot { kind: VK_TEMP, vt: ctrl_param_vt(mod, next_ctrl, k), rq: ctrl_param_rq(mod, next_ctrl, k), .. },
            ) else {
                return WasmError.ValidationFailed;
            }
        }
    }
    let body_start_pc = mod.ir.len as! u32;
    if !dead && h_end > h_start {
        let hs: i64 = h_start;
        let he: i64 = h_end;
        if hs >= 0 && hs <= he && he <= mod.exn_handlers.len {
            for &h in mod.exn_handlers[hs..he] { h.start_pc = body_start_pc; }
        }
    }
    next_ctrl.kind = CTRL_KIND_BLOCK;
    next_ctrl.start_pc = body_start_pc;
    next_ctrl.base_depth = base_d as! i32;
    next_ctrl.unreachable = false;
    next_ctrl.dead = dead;
    next_ctrl.handler_start = h_start;
    next_ctrl.handler_end = h_end;
    next_ctrl.saved_local_init = st.local_init;
    next_ctrl.ext_init_log_mark = st.ext_init_undo.len as! u32;
    st.ctrl.push(next_ctrl);
    return WasmError.Ok;
}

fn compile_block_open(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, op: u8) -> WasmError {
    var next_ctrl = CompCtrl { .. };
    guard parse_block_ctrl(mod, code, ip, next_ctrl) && st.ctrl.len < mod.limits.max_control_depth else {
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
    let dead = cur_dead(st);
    var base_d: i64 = st.vstack.len;
    if !unreach {
        guard st.vstack.len >= cur_base_depth(st) + pa_i else { return WasmError.TypeValidationFailed; }
        base_d = st.vstack.len - pa_i;
        for j in pa_i {
            let vj = base_d + j;
            guard vj >= 0 && vj < st.vstack.len else { return WasmError.TypeValidationFailed; }
            let v = st.vstack[vj];
            let pvt = ctrl_param_vt(mod, next_ctrl, j);
            let prq = ctrl_param_rq(mod, next_ctrl, j);
            if v.poly {
                if (v.rq & REFQ_POLY_REF) != 0 && !is_ref_type(pvt) { return WasmError.TypeValidationFailed; }
            } else if !ref_type_matches(mod, v.vt, v.rq, pvt, prq) {
                return WasmError.TypeValidationFailed;
            }
            st.vstack[vj].vt = pvt;
            st.vstack[vj].rq = prq;
        }
        if !dead {
            let moved = preserve_all_locals(mod.ir, mod.const64, st, st.vstack.len);
            if pa_i > 0 {
                guard materialize_range_to_base(mod.ir, mod.const64, st, base_d, pa_i) else {
                    return WasmError.ValidationFailed;
                }
            }
            if op == OP_IF {
                let fuel = ir_fuel_byte(st.block_ops);
                st.block_ops = 0;
                if !moved && pa_i == 0 {
                    if_br = try_fuse_cmp_branch(mod.ir, st, cond_v, true, 0, fuel);
                }
                if if_br < 0 {
                    let r_c = ensure_in_reg(mod.ir, mod.const64, st, cond_v, st.vstack.len);
                    if_br = emit_ir(mod.ir, st, IrInstr { op: IrOp.BrIfZero, r0: fuel, r1: r_c, imm: 0, .. });
                }
            } else if op == OP_LOOP {
                clear_peephole(st);
            }
        }
    } else {
        for k in pa_i {
            let pi = pa_i - 1 - k;
            let _, ok_p = pop_typed_rq(mod, st, ctrl_param_vt(mod, next_ctrl, pi), ctrl_param_rq(mod, next_ctrl, pi));
            guard ok_p else { return WasmError.TypeValidationFailed; }
        }
        base_d = st.vstack.len;
        for k in pa_i {
            guard push_vslot(
                st, VSlot { kind: VK_TEMP, vt: ctrl_param_vt(mod, next_ctrl, k), rq: ctrl_param_rq(mod, next_ctrl, k), .. },
            ) else {
                return WasmError.ValidationFailed;
            }
        }
    }
    next_ctrl.kind = if op == OP_LOOP { CTRL_KIND_LOOP } else if op == OP_IF { CTRL_KIND_IF } else { CTRL_KIND_BLOCK };
    next_ctrl.start_pc = mod.ir.len as! u32;
    next_ctrl.if_br_idx = if_br as! i32;
    next_ctrl.base_depth = base_d as! i32;
    next_ctrl.unreachable = false;
    next_ctrl.dead = dead;
    next_ctrl.saved_local_init = st.local_init;
    next_ctrl.ext_init_log_mark = st.ext_init_undo.len as! u32;
    st.ctrl.push(next_ctrl);
    return WasmError.Ok;
}

fn compile_else(mod: Module&, st: CompState&) -> WasmError {
    guard st.ctrl.len > 1 else { return WasmError.ValidationFailed; }
    let cur_idx = st.ctrl.len - 1;
    let f = st.ctrl[cur_idx];
    guard f.kind == CTRL_KIND_IF && !f.has_else else { return WasmError.ValidationFailed; }
    guard validate_ctrl_types(mod, st, f, false, true) else { return WasmError.TypeValidationFailed; }
    guard cur_idx >= 0 && cur_idx < st.ctrl.len else { return WasmError.ValidationFailed; }
    st.ctrl[cur_idx].has_else = true;

    let parent_dead = st.ctrl[cur_idx - 1].dead || st.ctrl[cur_idx - 1].unreachable;
    if !parent_dead {
        if !f.unreachable {
            let ra_i: i64 = f.results_arity;
            if ra_i > 0 {
                guard materialize_range_to_base(mod.ir, mod.const64, st, f.base_depth, ra_i) else {
                    return WasmError.ValidationFailed;
                }
            }
            let fuel = ir_fuel_byte(st.block_ops);
            st.block_ops = 0;
            let end_br = emit_ir(mod.ir, st, IrInstr { op: IrOp.Br, r0: fuel, imm: 0, .. });
            guard add_fixup(mod, st, end_br, cur_idx) else { return WasmError.ValidationFailed; }
        }
        let if_br: i64 = f.if_br_idx;
        if if_br >= 0 && if_br < mod.ir.len {
            mod.ir[if_br].imm = mod.ir.len as! u32;
        }
    }
    guard cur_idx < st.ctrl.len else { return WasmError.ValidationFailed; }
    st.ctrl[cur_idx].unreachable = false;
    st.ctrl[cur_idx].dead = parent_dead;
    restore_local_init(st, f);
    let f_bd: i64 = f.base_depth;
    if f_bd >= 0 && f_bd <= st.vstack.len {
        st.vstack.resize(f_bd);
    }
    for j in f.params_arity as i64 {
        let h = if parent_dead { 0 } else { home_slot(st, f_bd + j) };
        guard push_vslot(
            st, VSlot { kind: VK_TEMP, vt: ctrl_param_vt(mod, f, j), rq: ctrl_param_rq(mod, f, j), reg: h, .. },
        ) else {
            return WasmError.ValidationFailed;
        }
    }
    clear_peephole(st);
    return WasmError.Ok;
}

// Handles `end` opcode. Returns `(err, finished_func)`.
fn compile_end(mod: Module&, st: CompState&, at_eof: bool) -> WasmError, bool {
    guard st.ctrl.len > 0 else { return WasmError.ValidationFailed, false; }
    let cur_idx = st.ctrl.len - 1;
    let closed = st.ctrl[cur_idx];
    guard validate_ctrl_types(mod, st, closed, false, true) else { return WasmError.TypeValidationFailed, false; }
    if closed.kind == CTRL_KIND_IF && !closed.has_else {
        guard closed.params_arity == closed.results_arity else { return WasmError.TypeValidationFailed, false; }
        for j in closed.params_arity as i64 {
            guard ref_type_matches(
                mod, ctrl_param_vt(mod, closed, j), ctrl_param_rq(mod, closed, j),
                ctrl_result_vt(mod, closed, j), ctrl_result_rq(mod, closed, j),
            ) else {
                return WasmError.TypeValidationFailed, false;
            }
        }
    }

    let ra_i: i64 = closed.results_arity;
    if closed.kind == CTRL_KIND_FUNC {
        guard at_eof else { return WasmError.ValidationFailed, false; }
        let fuel = ir_fuel_byte(st.block_ops);
        if closed.ir_fixup_head >= 0 || closed.tbl_fixup_head >= 0 || closed.catch_fixup_head >= 0 {
            if !closed.unreachable && ra_i > 0 {
                guard materialize_range_to_base(mod.ir, mod.const64, st, 0, ra_i) else {
                    return WasmError.ValidationFailed, false;
                }
            }
            patch_fixups(mod, st, 0, mod.ir.len as! u32);
            st.ctrl.clear();
            st.vstack.clear();
            for j in ra_i {
                guard push_vslot(st, VSlot {
                    kind: VK_TEMP, vt: ctrl_result_vt(mod, closed, j), reg: home_slot(st, j), ..
                }) else {
                    return WasmError.ValidationFailed, false;
                }
            }
            guard emit_return_epilogue(mod.ir, mod.const64, st, ra_i, fuel) else {
                return WasmError.ValidationFailed, false;
            }
        } else if !closed.unreachable {
            st.ctrl.clear();
            guard emit_return_epilogue(mod.ir, mod.const64, st, ra_i, fuel) else {
                return WasmError.ValidationFailed, false;
            }
        } else {
            st.ctrl.clear();
            let _ = emit_ir(mod.ir, st, IrInstr { op: IrOp.TrapUnreach, .. });
        }
        return WasmError.Ok, true;
    }

    guard cur_idx > 0 else { return WasmError.ValidationFailed, false; }
    let parent_dead = st.ctrl[cur_idx - 1].dead || st.ctrl[cur_idx - 1].unreachable;
    if !parent_dead {
        if !closed.unreachable && ra_i > 0 {
            guard materialize_range_to_base(mod.ir, mod.const64, st, closed.base_depth, ra_i) else {
                return WasmError.ValidationFailed, false;
            }
        }
        let end_pc = mod.ir.len as! u32;
        if closed.handler_end > closed.handler_start {
            let hs: i64 = closed.handler_start;
            let he: i64 = closed.handler_end;
            if hs >= 0 && hs <= he && he <= mod.exn_handlers.len {
                for &h in mod.exn_handlers[hs..he] { h.end_pc = end_pc; }
            }
        }
        let if_br: i64 = closed.if_br_idx;
        if closed.kind == CTRL_KIND_IF && !closed.has_else && if_br >= 0 && if_br < mod.ir.len {
            mod.ir[if_br].imm = end_pc;
        }
        patch_fixups(mod, st, cur_idx, end_pc);
    }
    st.ctrl.pop();
    restore_local_init(st, closed);
    let c_bd: i64 = closed.base_depth;
    if c_bd >= 0 && c_bd <= st.vstack.len {
        st.vstack.resize(c_bd);
    }
    for j in ra_i {
        let h = if parent_dead { 0 } else { home_slot(st, c_bd + j) };
        if !parent_dead { touch_reg(st, h); }
        guard push_vslot(
            st, VSlot { kind: VK_TEMP, vt: ctrl_result_vt(mod, closed, j), rq: ctrl_result_rq(mod, closed, j), reg: h, .. },
        ) else {
            return WasmError.ValidationFailed, false;
        }
    }
    clear_peephole(st);
    return WasmError.Ok, false;
}
