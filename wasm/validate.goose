// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Top-level single-pass WebAssembly 1.0/2.0 module validator & IR compiler driver.
// Conforms to W3C WebAssembly Core Specification Section 3 (Validation).
namespace gosling;

import std;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .module;
import .decode;
import .ir_builder;
import .compile_ctrl;
import .compile_numeric;
import .compile_ops;

// Validates a single function body with strict W3C Section 3 typing and compiles it in one pass into `mod.ir`.
fn validate_function(mod: Module&, st: CompState&, fn_idx: i64) -> WasmError {
    guard fn_idx >= 0 && fn_idx < mod.funcs.len else { return WasmError.ValidationFailed; }
    let fn_body = mod.funcs[fn_idx];
    let ti: i64 = fn_body.type_idx;
    guard ti >= 0 && ti < mod.types.len else { return WasmError.TypeValidationFailed; }
    let ft = mod.types[ti];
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
    var fast_i:  i64 = 0;
    var loc_pos: i64 = 0;
    let ps_i: i64 = ft.param_start;
    let ps_e = ps_i + p_len;
    guard ps_i >= 0 && ps_i <= ps_e && ps_e <= mod.type_vals.len && ps_e <= mod.type_quals.len else {
        return WasmError.TypeValidationFailed;
    }
    let pvs = mod.type_vals[ps_i..ps_e];
    let pqs = mod.type_quals[ps_i..ps_e];
    guard pvs.len == p_len && pqs.len == p_len else { return WasmError.TypeValidationFailed; }
    for j in p_len {
        let vt = pvs[j];
        let rq = pqs[j];
        if vt == ValType.V128 { mod.uses_v128 = true; }
        local_mark_init(st, loc_pos, false);
        loc_pos += 1;
        if fast_i < st.local_fast.len && fast_i < st.local_fast_rq.len {
            st.local_fast[fast_i] = vt;
            st.local_fast_rq[fast_i] = rq;
            fast_i += 1;
        }
    }
    let ld_start: i64 = fn_body.local_start;
    let ld_end = ld_start + fn_body.local_decl_len;
    guard ld_start >= 0 && ld_start <= ld_end && ld_end <= mod.local_decls.len else {
        return WasmError.ValidationFailed;
    }
    for &decl in mod.local_decls[ld_start..ld_end] {
        if is_ref_type(decl.val_type) || decl.val_type == ValType.V128 {
            has_ref = true;
        }
        if decl.val_type == ValType.V128 { mod.uses_v128 = true; }
        let is_defaultable = (decl.ref_qual & REFQ_NON_NULL) == 0;
        let cnt_i: i64 = decl.count;
        if is_defaultable && loc_pos < 4096 {
            let init_take = min(cnt_i, 4096 - loc_pos);
            for k in init_take { local_mark_init(st, loc_pos + k, false); }
        }
        loc_pos += cnt_i;
        let take = min(cnt_i, st.local_fast.len - fast_i);
        for _ in take {
            if fast_i < st.local_fast.len && fast_i < st.local_fast_rq.len {
                st.local_fast[fast_i] = decl.val_type;
                st.local_fast_rq[fast_i] = decl.ref_qual;
                fast_i += 1;
            }
        }
    }
    st.local_fast_len = fast_i;

    st.ctrl.push(CompCtrl {
        kind:             CTRL_KIND_FUNC,
        start_pc:         ir_start,
        base_depth:       0,
        param_start:      ft.param_start,
        params_arity:     ft.param_len,
        res_start:        ft.result_start,
        results_arity:    ft.result_len,
        saved_local_init: st.local_init,
        ..
    });

    let type_vals_s = mod.type_vals[..];
    let type_quals_s = mod.type_quals[..];
    let local_decls_s = mod.local_decls[..];
    let memories_s = mod.memories[..];
    var ip: i64 = 0;
    while ip >= 0 && ip < code.len {
        let op = code[ip];
        ip += 1;
        st.block_ops += 1;

        if op == OP_LOCAL_GET {
            let l_idx, ok_l = decode_u32_leb(code, ip);
            let li: i64 = l_idx;
            let lvt, lrq, ok_vt = lookup_local_type(type_vals_s, type_quals_s, local_decls_s, st, li);
            guard ok_l && ok_vt else { return WasmError.ValidationFailed; }
            guard local_is_init(st, li, lrq) else { return WasmError.TypeValidationFailed; }
            if st.ext_locals {
                let dst = if cur_dead(st) { 0 } else { home_slot(st, st.vstack.len) };
                let slot_off = (MAX_FRAME_SLOTS + li) as! u32;
                let err = emit_push(mod.ir, st, IrInstr { op: IrOp.LocalGetExt, r0: dst, imm: slot_off, .. }, lvt, false, lrq);
                guard err == WasmError.Ok else { return err; }
            } else {
                guard push_vslot(st, VSlot { kind: VK_LOCAL, vt: lvt, rq: lrq, reg: l_idx as! u8, .. }) else {
                    return WasmError.ValidationFailed;
                }
            }
        } else if op == OP_I32_CONST {
            let val, ok_v = decode_i32_leb(code, ip);
            guard ok_v && push_vslot(st, VSlot { kind: VK_CONST32, vt: ValType.I32, bits: val as! u32, .. }) else {
                return WasmError.ValidationFailed;
            }
        } else if op == OP_LOCAL_SET || op == OP_LOCAL_TEE {
            let err = compile_local_set_tee(mod, st, code, ip, op == OP_LOCAL_TEE);
            guard err == WasmError.Ok else { return err; }
        } else if op >= OP_I32_EQZ && op <= OP_I64_EXTEND32_S {
            let err = compile_numeric_op(mod.ir, mod.const64, st, op);
            guard err == WasmError.Ok else { return err; }
        } else if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
            let err = compile_memory_op(mod.ir, mod.const64, memories_s, st, op, code, ip);
            guard err == WasmError.Ok else { return err; }
        } else if op == OP_BLOCK || op == OP_LOOP || op == OP_IF {
            let err = compile_block_open(mod, st, code, ip, op);
            guard err == WasmError.Ok else { return err; }
        } else if op == OP_TRY_TABLE {
            let err = compile_try_table(mod, st, code, ip);
            guard err == WasmError.Ok else { return err; }
        } else if op == OP_ELSE {
            let err = compile_else(mod, st);
            guard err == WasmError.Ok else { return err; }
        } else if op == OP_END {
            let err, done = compile_end(mod, st, ip == code.len);
            guard err == WasmError.Ok else { return err; }
            if done { break; }
        } else {
            let err = compile_non_ctrl_op(mod, st, code, ip, op);
            guard err == WasmError.Ok else { return err; }
        }
    }

    guard st.ctrl.len == 0 && ip == code.len && !st.slot_overflow else {
        return WasmError.ValidationFailed;
    }
    let frame_slots: u16 = if st.ext_locals {
        (MAX_FRAME_SLOTS + total_locals) as! u16
    } else {
        guard st.max_reg <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        max(st.max_reg, 1) as! u16
    };
    let ir_end = mod.ir.len as! u32;
    guard fn_idx >= 0 && fn_idx < mod.funcs.len else { return WasmError.ValidationFailed; }
    let f .= mod.funcs[fn_idx];
    f.ir_start = ir_start;
    f.ir_len = ir_end - ir_start;
    f.frame_slots = frame_slots;
    f.param_count = ft.param_len;
    f.non_param_locals = fn_body.total_locals as! u16;
    f.result_count = ft.result_len;
    f.entry_fuel = max(min(st.block_ops, 255), 1) as! u16;
    f.has_ref_locals = has_ref;
    f.ext_locals = st.ext_locals;
    return WasmError.Ok;
}

// Validates module resource limits, section consistency, and compiles every function body to IR.
fn validate_module(mod: Module&, for_linking: bool = false) -> WasmError {
    if mod.data_count >= 0 && mod.data_segments.len != mod.data_count { return WasmError.SectionSizeMismatch; }
    for &m, mi in mod.memories {
        if for_linking && mi < mod.import_mem_cnt { continue; }
        if mod.limits.max_memory_pages < 0xFFFFFFFF && m.limits.min64 > mod.limits.max_memory_pages {
            return WasmError.MemoryLimitExceeded;
        }
    }
    for &tbl, ti in mod.tables {
        if for_linking && ti < mod.import_table_cnt { continue; }
        if mod.limits.max_table_elements < 0xFFFFFFFF && tbl.limits.min64 > mod.limits.max_table_elements {
            return WasmError.TableLimitExceeded;
        }
    }

    if mod.ir.len > 0 { mod.ir.clear(); }
    if mod.const64.len > 0 { mod.const64.clear(); }
    if mod.br_tables.len > 0 { mod.br_tables.clear(); }
    if mod.br_targets.len > 0 { mod.br_targets.clear(); }
    if mod.exn_handlers.len > 0 { mod.exn_handlers.clear(); }
    mod.uses_v128 = false;
    for &g in mod.globals {
        if g.global_type.val_type == ValType.V128 { mod.uses_v128 = true; }
    }
    for vt in mod.type_vals {
        if vt == ValType.V128 { mod.uses_v128 = true; }
    }

    var st = CompState { for_linking: for_linking, .. };
    for f_idx in mod.funcs.len {
        let err = validate_function(mod, st, f_idx);
        guard err == WasmError.Ok else { return err; }
    }
    if !for_linking && mod.const64.len > 0 && mod.const64.len < 256 {
        mod.const64.resize(256, 0);
    }
    mod.validated = true;
    mod.compiled_for_linking = for_linking;
    return WasmError.Ok;
}

// Decodes and validates a WebAssembly binary module into `mod` under `limits`.
fn parse_module(
    mod:         Module&,
    raw_bytes:   const u8[:],
    limits:      SandboxLimits = SandboxLimits { .. },
    for_linking: bool          = false,
) -> WasmError {
    let err_dec = decode_module(mod, raw_bytes, limits);
    guard err_dec == WasmError.Ok else { return err_dec; }
    return validate_module(mod, for_linking);
}
