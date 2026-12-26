// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// WebAssembly binary section decoders and top-level `decode_module`.
// Strictly adheres to W3C WebAssembly Core Specification Section 5 (Binary Format).
namespace gosling;

import std;
import core.math;
import .types;
import .leb128;
import .module;

fn parse_val_type_vec(mod: Module&, data: const u8[:], cursor: i64&, num_types: i64) -> u32, u16, WasmError {
    let count, ok_c = decode_u32_leb(data, cursor);
    guard ok_c else { return 0, 0, WasmError.InvalidLeb128; }
    guard count <= 1024 else { return 0, 0, WasmError.TooManyTypes; }
    let start = mod.type_vals.len as! u32;
    for _ in count as i64 {
        let vt, rq, ok_vt = decode_val_type_ext(data, cursor, num_types);
        guard ok_vt else { return 0, 0, WasmError.InvalidValType; }
        mod.type_vals.push(vt);
        mod.type_quals.push(rq);
    }
    return start, count as! u16, WasmError.Ok;
}

fn func_ref_qual(mod: const Module&, f_idx: u32) -> u32, bool {
    let total_funcs = mod.import_func_count + (mod.funcs.len as! u32);
    guard f_idx < total_funcs else { return 0, false; }
    let tidx: u32 = if f_idx < mod.import_func_count {
        let ii: i64 = f_idx;
        guard ii >= 0 && ii < mod.import_funcs.len else { return 0, false; }
        mod.import_funcs[ii].type_idx
    } else {
        let fi: i64 = f_idx - mod.import_func_count;
        guard fi >= 0 && fi < mod.funcs.len else { return 0, false; }
        mod.funcs[fi].type_idx
    };
    return REFQ_NON_NULL | REFQ_CONCRETE | (tidx & REFQ_IDX_MASK), true;
}

fn validate_const_ref_match(mod: Module&, info: ConstExprInfo, exp_vt: ValType, exp_rq: u32) -> bool {
    var act_vt = info.val.kind;
    var act_rq = info.ref_qual;
    if info.global_idx >= 0 {
        let gi: i64 = info.global_idx;
        guard gi >= 0 && gi < mod.globals.len && mod.globals[gi].is_import && !mod.globals[gi].global_type.is_mut else {
            return false;
        }
        act_vt = mod.globals[gi].global_type.val_type;
        act_rq = mod.globals[gi].global_type.ref_qual;
    } else if info.is_ref_func {
        let f_idx = info.val.bits as! u32;
        let rf_rq, ok_rf = func_ref_qual(mod, f_idx);
        guard ok_rf else { return false; }
        mark_func_declared(mod, f_idx);
        act_rq = rf_rq;
    }
    return ref_type_matches(mod, act_vt, act_rq, exp_vt, exp_rq);
}

fn parse_table_entry(mod: Module&, data: const u8[:], cursor: i64&, allow_init: bool = false) -> WasmError {
    var has_init = false;
    var init_val: u32 = REF_NULL_BITS as! u32;
    var init_g:   i32 = -1;
    var init_fn = false;
    let p0 = cursor;
    let p1 = p0 + 1;
    if allow_init && p0 >= 0 && p0 < data.len && p1 >= 0 && p1 < data.len && data[p0] == 0x40 {
        guard data[p1] == 0x00 else { return WasmError.InvalidCodeBody; }
        cursor = p0 + 2;
        has_init = true;
    }
    let elem_vt, rq, ok_vt = decode_val_type_ext(data, cursor, mod.types.len);
    guard ok_vt && is_ref_type(elem_vt) else {
        return WasmError.InvalidValType;
    }
    let limits, ok_lim = parse_limits(data, cursor, true);
    guard ok_lim else { return WasmError.InvalidCodeBody; }
    if has_init {
        let info, ok_e = evaluate_constant_expr_ext(data, cursor, mod.globals[..], mod.types.len);
        guard ok_e && !info.has_expr else { return WasmError.InvalidCodeBody; }
        guard validate_const_ref_match(mod, info, elem_vt, rq) else { return WasmError.TypeValidationFailed; }
        init_g = info.global_idx;
        init_fn = info.is_ref_func;
        init_val = info.val.bits as! u32;
    } else if allow_init {
        guard (rq & REFQ_NON_NULL) == 0 else { return WasmError.TypeValidationFailed; }
    }
    guard mod.tables.len < 256 else { return WasmError.TooManyTables; }
    mod.tables.push(TableType {
        elem_type:       elem_vt,
        ref_qual:        rq,
        limits:          limits,
        has_init:        has_init,
        init_val:        init_val,
        init_global_idx: init_g,
        init_is_func:    init_fn,
    });
    return WasmError.Ok;
}

fn parse_memory_entry(mod: Module&, data: const u8[:], cursor: i64&) -> WasmError {
    let limits, ok_lim = parse_limits(data, cursor, true, true);
    guard ok_lim else { return WasmError.InvalidCodeBody; }
    if limits.is_mem64 {
        guard limits.min64 <= 0x1000000000000 && (!limits.has_max || limits.max64 <= 0x1000000000000) else {
            return WasmError.MemoryLimitExceeded;
        }
    } else {
        guard limits.min <= 65536 && (!limits.has_max || limits.max <= 65536) else {
            return WasmError.MemoryLimitExceeded;
        }
    }
    guard mod.memories.len < 16 else { return WasmError.TooManyMemories; }
    mod.memories.push(MemoryType { limits: limits });
    return WasmError.Ok;
}

fn parse_global_type(data: const u8[:], cursor: i64&, num_types: i64) -> GlobalType, WasmError {
    let vt, rq, ok_vt = decode_val_type_ext(data, cursor, num_types);
    guard ok_vt else { return GlobalType { .. }, WasmError.InvalidValType; }
    let p = cursor;
    guard p >= 0 && p < data.len else { return GlobalType { .. }, WasmError.UnexpectedEof; }
    let mut_b = data[p];
    cursor = p + 1;
    guard mut_b == 0x00 || mut_b == 0x01 else { return GlobalType { .. }, WasmError.InvalidCodeBody; }
    return GlobalType { val_type: vt, ref_qual: rq, is_mut: mut_b == 0x01 }, WasmError.Ok;
}

fn parse_tag_entry(mod: Module&, data: const u8[:], cursor: i64&, is_import: bool) -> u32, WasmError {
    let p = cursor;
    guard p >= 0 && p < data.len else { return 0, WasmError.UnexpectedEof; }
    let attr = data[p];
    cursor = p + 1;
    guard attr == 0x00 else { return 0, WasmError.InvalidCodeBody; }
    let type_idx, ok_ti = decode_u32_leb(data, cursor);
    guard ok_ti else { return 0, WasmError.InvalidLeb128; }
    let ti: i64 = type_idx;
    guard ti >= 0 && ti < mod.types.len && mod.types[ti].result_len == 0 else {
        return 0, WasmError.TypeValidationFailed;
    }
    guard mod.tags.len < mod.limits.max_tags else { return 0, WasmError.TooManyTypes; }
    mod.tags.push(TagItem { type_idx: type_idx, is_import: is_import });
    return type_idx, WasmError.Ok;
}

fn validate_func_subtype_decl(mod: const Module&, sub_idx: i64) -> bool {
    guard sub_idx >= 0 && sub_idx < mod.types.len else { return false; }
    let sub = mod.types[sub_idx];
    if sub.super_idx < 0 { return true; }
    let sup_idx: i64 = sub.super_idx;
    guard sup_idx >= 0 && sup_idx < sub_idx && sup_idx < mod.types.len else { return false; }
    let sup = mod.types[sup_idx];
    guard !sup.is_final && sub.param_len == sup.param_len && sub.result_len == sup.result_len else { return false; }
    let p_len:  i64 = sub.param_len;
    let sub_ps: i64 = sub.param_start;
    let sup_ps: i64 = sup.param_start;
    let sub_pe = sub_ps + p_len;
    let sup_pe = sup_ps + p_len;
    guard sub_ps >= 0 && sub_ps <= sub_pe && sub_pe <= mod.type_vals.len && sub_pe <= mod.type_quals.len else {
        return false;
    }
    guard sup_ps >= 0 && sup_ps <= sup_pe && sup_pe <= mod.type_vals.len && sup_pe <= mod.type_quals.len else {
        return false;
    }
    let sub_pvs = mod.type_vals[sub_ps..sub_pe];
    let sub_pqs = mod.type_quals[sub_ps..sub_pe];
    let sup_pvs = mod.type_vals[sup_ps..sup_pe];
    let sup_pqs = mod.type_quals[sup_ps..sup_pe];
    guard sub_pvs.len == p_len && sub_pqs.len == p_len && sup_pvs.len == p_len && sup_pqs.len == p_len else { return false; }
    for k in p_len {
        // Contravariant parameters: supertype param <: subtype param
        guard val_type_matches_slices(
            mod.types[..], mod.type_vals[..], mod.type_quals[..], sup_pvs[k], sup_pqs[k], sub_pvs[k], sub_pqs[k],
        ) else {
            return false;
        }
    }
    let r_len:  i64 = sub.result_len;
    let sub_rs: i64 = sub.result_start;
    let sup_rs: i64 = sup.result_start;
    let sub_re = sub_rs + r_len;
    let sup_re = sup_rs + r_len;
    guard sub_rs >= 0 && sub_rs <= sub_re && sub_re <= mod.type_vals.len && sub_re <= mod.type_quals.len else {
        return false;
    }
    guard sup_rs >= 0 && sup_rs <= sup_re && sup_re <= mod.type_vals.len && sup_re <= mod.type_quals.len else {
        return false;
    }
    let sub_rvs = mod.type_vals[sub_rs..sub_re];
    let sub_rqs = mod.type_quals[sub_rs..sub_re];
    let sup_rvs = mod.type_vals[sup_rs..sup_re];
    let sup_rqs = mod.type_quals[sup_rs..sup_re];
    guard sub_rvs.len == r_len && sub_rqs.len == r_len && sup_rvs.len == r_len && sup_rqs.len == r_len else { return false; }
    for k in r_len {
        // Covariant results: subtype result <: supertype result
        guard val_type_matches_slices(
            mod.types[..], mod.type_vals[..], mod.type_quals[..], sub_rvs[k], sub_rqs[k], sup_rvs[k], sup_rqs[k],
        ) else {
            return false;
        }
    }
    return true;
}

fn parse_func_subtype(
    mod:           Module&,
    data:          const u8[:],
    cursor:        i64&,
    allowed_types: i64,
    rec_size:      u16,
    rec_pos:       u16,
) -> WasmError {
    let p = cursor;
    guard p >= 0 && p < data.len else { return WasmError.UnexpectedEof; }
    var tag = data[p];
    cursor = p + 1;
    var is_final = true;
    var super_idx: i32 = -1;
    if tag == 0x4F || tag == 0x50 {
        is_final = tag == 0x4F;
        let super_cnt, ok_sc = decode_u32_leb(data, cursor);
        guard ok_sc && super_cnt <= 1 else { return WasmError.TypeValidationFailed; }
        if super_cnt == 1 {
            let sup_u, ok_sup = decode_u32_leb(data, cursor);
            let sup_i: i64 = sup_u;
            guard ok_sup && sup_i >= 0 && sup_i < mod.types.len && !mod.types[sup_i].is_final else {
                return WasmError.TypeValidationFailed;
            }
            // Invariant(wasm3-subtype-depth): Walks super_idx links and rejects subtype chains deeper than 63 while requiring !is_final on the parent.
            // Cost: unbounded subtype walk or accepting modules violating the W3C Wasm 3.0 subtype depth ceiling.
            var depth: i64 = 1;
            var walk = mod.types[sup_i].super_idx as i64;
            while walk >= 0 {
                depth += 1;
                guard depth <= 63 && walk < mod.types.len else { return WasmError.TypeValidationFailed; }
                walk = mod.types[walk].super_idx;
            }
            super_idx = sup_u as! i32;
        }
        let p2 = cursor;
        guard p2 >= 0 && p2 < data.len else { return WasmError.UnexpectedEof; }
        tag = data[p2];
        cursor = p2 + 1;
    }
    guard tag == 0x60 else { return WasmError.TypeValidationFailed; }
    let p_start, p_len, err_p = parse_val_type_vec(mod, data, cursor, allowed_types);
    guard err_p == WasmError.Ok else { return err_p; }
    let r_start, r_len, err_r = parse_val_type_vec(mod, data, cursor, allowed_types);
    guard err_r == WasmError.Ok else { return err_r; }
    mod.types.push(FuncType {
        param_start:  p_start,
        param_len:    p_len,
        result_start: r_start,
        result_len:   r_len,
        rec_size:     rec_size,
        rec_pos:      rec_pos,
        super_idx:    super_idx,
        is_final:     is_final,
    });
    return WasmError.Ok;
}

fn parse_type_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_types else { return WasmError.TooManyTypes; }

    for _ in count as i64 {
        let p = cursor;
        guard p >= 0 && p < data.len else { return WasmError.UnexpectedEof; }
        let rec_start = mod.types.len;
        if data[p] == 0x4E {
            cursor = p + 1;
            // Defense(rec-group-bounds): Caps 0x4E rec group length at 65535, checks new_total against max_types, and defers subtype validation until all entries exist.
            // Cost: u16 rec_size truncation, unchecked type-table growth, or rejecting valid forward references inside rec groups.
            let rec_cnt, ok_rc = decode_u32_leb(data, cursor);
            guard ok_rc && rec_cnt <= 65535 else { return WasmError.InvalidLeb128; }
            let new_total = mod.types.len + rec_cnt;
            guard new_total <= mod.limits.max_types else { return WasmError.TooManyTypes; }
            for k in rec_cnt as i64 {
                let err_s = parse_func_subtype(mod, data, cursor, new_total, rec_cnt as! u16, k as! u16);
                guard err_s == WasmError.Ok else { return err_s; }
            }
        } else {
            let new_total = mod.types.len + 1;
            guard new_total <= mod.limits.max_types else { return WasmError.TooManyTypes; }
            let err_s = parse_func_subtype(mod, data, cursor, new_total, 1, 0);
            guard err_s == WasmError.Ok else { return err_s; }
        }
        for ti in rec_start..mod.types.len {
            guard validate_func_subtype_decl(mod, ti) else { return WasmError.TypeValidationFailed; }
        }
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_custom_section(data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let _, err = read_wasm_name(data, cursor);
    return err;
}

fn parse_import_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_imports else { return WasmError.TooManyImports; }

    for _ in count as i64 {
        let mod_name, err_m = read_wasm_name(data, cursor);
        guard err_m == WasmError.Ok else { return err_m; }
        let field_name, err_f = read_wasm_name(data, cursor);
        guard err_f == WasmError.Ok else { return err_f; }

        let p = cursor;
        guard p >= 0 && p < data.len else { return WasmError.UnexpectedEof; }
        let kind_byte = data[p];
        cursor = p + 1;

        var item = ImportItem { .. };
        guard mod_name.len <= item.module_name.cap && field_name.len <= item.field_name.cap else {
            return WasmError.InvalidCodeBody;
        }
        item.module_name.append(mod_name);
        item.field_name.append(field_name);

        match kind_byte {
            0x00 => {
                let type_idx, ok_ti = decode_u32_leb(data, cursor);
                guard ok_ti else { return WasmError.InvalidLeb128; }
                guard type_idx < mod.types.len else { return WasmError.TypeValidationFailed; }
                item.kind = ExternalKind.Function;
                item.type_idx = type_idx;
                mod.import_funcs.push(item);
                mod.imports.push(item);
                mod.import_func_count += 1;
            },
            0x01 => {
                let err_t = parse_table_entry(mod, data, cursor);
                guard err_t == WasmError.Ok else { return err_t; }
                let last_t = mod.tables.len - 1;
                guard last_t >= 0 && last_t < mod.tables.len else { return WasmError.InvalidCodeBody; }
                item.kind = ExternalKind.Table;
                item.elem_type = mod.tables[last_t].elem_type;
                item.ref_qual = mod.tables[last_t].ref_qual;
                item.limits = mod.tables[last_t].limits;
                mod.imports.push(item);
                mod.import_table_cnt += 1;
            },
            0x02 => {
                let err_me = parse_memory_entry(mod, data, cursor);
                guard err_me == WasmError.Ok else { return err_me; }
                let last_m = mod.memories.len - 1;
                guard last_m >= 0 && last_m < mod.memories.len else { return WasmError.InvalidCodeBody; }
                item.kind = ExternalKind.Memory;
                item.limits = mod.memories[last_m].limits;
                mod.imports.push(item);
                mod.import_mem_cnt += 1;
            },
            0x03 => {
                let gt, err_g = parse_global_type(data, cursor, mod.types.len);
                guard err_g == WasmError.Ok else { return err_g; }
                guard (mod.globals.len as u32) < mod.limits.max_globals else { return WasmError.TooManyGlobals; }
                item.kind = ExternalKind.Global;
                item.global_type = gt;
                mod.imports.push(item);
                let def_bits: u64 = if is_ref_type(gt.val_type) { REF_NULL_BITS } else { 0 };
                mod.globals.push(GlobalItem {
                    global_type: gt,
                    init_val:    Val { kind: gt.val_type, bits: def_bits, bits_hi: 0 },
                    is_import:   true,
                    ..
                });
            },
            0x04 => {
                let ti, err_tg = parse_tag_entry(mod, data, cursor, true);
                guard err_tg == WasmError.Ok else { return err_tg; }
                item.kind = ExternalKind.Tag;
                item.type_idx = ti;
                mod.imports.push(item);
                mod.import_tag_cnt += 1;
            },
            _ => { return WasmError.InvalidCodeBody; },
        }
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_func_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_functions else { return WasmError.TooManyFunctions; }

    for _ in count as i64 {
        let type_idx, ok_ti = decode_u32_leb(data, cursor);
        guard ok_ti else { return WasmError.InvalidLeb128; }
        guard type_idx < mod.types.len else { return WasmError.TypeValidationFailed; }
        mod.funcs.push(FunctionBody { type_idx: type_idx, .. });
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_table_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    for _ in count as i64 {
        let err = parse_table_entry(mod, data, cursor, true);
        guard err == WasmError.Ok else { return err; }
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_memory_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    for _ in count as i64 {
        let err = parse_memory_entry(mod, data, cursor);
        guard err == WasmError.Ok else { return err; }
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_tag_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_tags else { return WasmError.TooManyTypes; }
    for _ in count as i64 {
        let _, err = parse_tag_entry(mod, data, cursor, false);
        guard err == WasmError.Ok else { return err; }
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_global_section(mod: Module&, data: const u8[:], sec_abs_off: i64) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count as i64 {
        let gt, err_g = parse_global_type(data, cursor, mod.types.len);
        guard err_g == WasmError.Ok else { return err_g; }
        let info, ok_expr = evaluate_constant_expr_ext(data, cursor, mod.globals[..], mod.types.len);
        guard ok_expr else { return WasmError.InvalidCodeBody; }
        guard validate_const_ref_match(mod, info, gt.val_type, gt.ref_qual) else {
            return WasmError.TypeValidationFailed;
        }
        guard (mod.globals.len as u32) < mod.limits.max_globals else { return WasmError.TooManyGlobals; }
        let abs_eoff = if info.has_expr { (sec_abs_off + info.expr_rel_off) as! u32 } else { 0 };
        mod.globals.push(GlobalItem {
            global_type:     gt,
            init_val:        info.val,
            init_global_idx: info.global_idx,
            expr_off:        abs_eoff,
            expr_len:        if info.has_expr { info.expr_len } else { 0 },
            is_import:       false,
        });
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_export_section(mod: Module&, data: const u8[:], sec_abs_off: i64) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_exports else { return WasmError.TooManyExports; }

    let total_funcs = mod.import_func_count + (mod.funcs.len as! u32);
    var bloom = default<u64[8]>();
    for _ in count as i64 {
        let name, err_n = read_wasm_name(data, cursor);
        guard err_n == WasmError.Ok else { return err_n; }
        let name_abs_off = (sec_abs_off + cursor - name.len) as! u32;

        let p = cursor;
        guard p >= 0 && p < data.len else { return WasmError.UnexpectedEof; }
        let kind_byte = data[p];
        cursor = p + 1;

        let idx, ok_idx = decode_u32_leb(data, cursor);
        guard ok_idx else { return WasmError.InvalidLeb128; }

        var kind = ExternalKind.Function;
        match kind_byte {
            0x00 => {
                guard idx < total_funcs else { return WasmError.TypeValidationFailed; }
                kind = ExternalKind.Function;
                mark_func_declared(mod, idx);
            },
            0x01 => {
                guard idx < mod.tables.len else { return WasmError.TypeValidationFailed; }
                kind = ExternalKind.Table;
            },
            0x02 => {
                guard idx < mod.memories.len else { return WasmError.TypeValidationFailed; }
                kind = ExternalKind.Memory;
            },
            0x03 => {
                guard idx < mod.globals.len else { return WasmError.TypeValidationFailed; }
                kind = ExternalKind.Global;
            },
            0x04 => {
                guard idx < mod.tags.len else { return WasmError.TypeValidationFailed; }
                kind = ExternalKind.Tag;
            },
            _ => { return WasmError.InvalidCodeBody; },
        }

        // Defense(export-dedup-bloom): Screens export name hashes with a 512-bit two-probe Bloom filter and confirms exact equality on hits before rejecting duplicates.
        // Cost: O(N^2) export scanning on large modules or missing DuplicateExport errors.
        let nh = hash_export_name(name);
        let b1 = (nh & 511) as i64;
        let b2 = ((nh >> 9) & 511) as i64;
        let m1: u64 = (1 as u64) << ((b1 & 63) as! u64);
        let m2: u64 = (1 as u64) << ((b2 & 63) as! u64);
        if (bloom[b1 >> 6] & m1) != 0 && (bloom[b2 >> 6] & m2) != 0 {
            for &prev in mod.exports {
                if prev.name_hash == nh && export_name_slice(mod, prev) == name {
                    return WasmError.DuplicateExport;
                }
            }
        }
        bloom[b1 >> 6] |= m1;
        bloom[b2 >> 6] |= m2;

        mod.exports.push(ExportItem {
            name_off:  name_abs_off,
            name_len:  name.len as! u32,
            name_hash: nh,
            index:     idx,
            kind:      kind,
        });
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_start_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let idx, ok_idx = decode_u32_leb(data, cursor);
    guard ok_idx && cursor == data.len else { return WasmError.InvalidLeb128; }
    let total_funcs = mod.import_func_count + (mod.funcs.len as! u32);
    guard idx < total_funcs else { return WasmError.TypeValidationFailed; }
    let type_idx = if idx < mod.import_func_count {
        let ii = idx as i64;
        guard ii < mod.import_funcs.len else { return WasmError.TypeValidationFailed; }
        mod.import_funcs[ii].type_idx
    } else {
        let fi = (idx - mod.import_func_count) as i64;
        guard fi >= 0 && fi < mod.funcs.len else { return WasmError.TypeValidationFailed; }
        mod.funcs[fi].type_idx
    };
    let ti = type_idx as i64;
    guard ti < mod.types.len else { return WasmError.TypeValidationFailed; }
    let ft = mod.types[ti];
    guard ft.param_len == 0 && ft.result_len == 0 else { return WasmError.TypeValidationFailed; }
    mod.start_func_idx = idx;
    return WasmError.Ok;
}

fn parse_element_section(mod: Module&, data: const u8[:], sec_abs_off: i64) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_elem_segments else { return WasmError.TooManyElementSegments; }

    let total_funcs = mod.import_func_count + (mod.funcs.len as! u32);
    for _ in count as i64 {
        let flags, ok_fl = decode_u32_leb(data, cursor);
        guard ok_fl else { return WasmError.InvalidLeb128; }

        var seg = ElementSegment { elem_start: mod.elem_funcs.len as! u32, elem_type: ValType.FuncRef, .. };
        guard flags <= 7 else { return WasmError.InvalidCodeBody; }
        let is_exprs = (flags & 4) != 0;
        let mode_bits = flags & 3;
        if mode_bits == 0 || mode_bits == 2 {
            var t_idx: u32 = 0;
            if mode_bits == 2 {
                let ti, ok_t = decode_u32_leb(data, cursor);
                guard ok_t else { return WasmError.InvalidLeb128; }
                t_idx = ti;
            }
            let ti_i: i64 = t_idx;
            guard ti_i >= 0 && ti_i < mod.tables.len else { return WasmError.TypeValidationFailed; }
            let expect_vt = if mod.tables[ti_i].limits.is_mem64 { ValType.I64 } else { ValType.I32 };
            let info, ok_e = evaluate_constant_expr_ext(data, cursor, mod.globals[..], mod.types.len);
            guard ok_e else { return WasmError.InvalidCodeBody; }
            guard validate_offset_expr(mod, info, expect_vt) else { return WasmError.TypeValidationFailed; }
            seg.table_idx = t_idx;
            seg.offset = as_u32(info.val);
            seg.offset64 = info.val.bits;
            seg.offset_global_idx = info.global_idx;
            if info.has_expr {
                seg.expr_off = (sec_abs_off + info.expr_rel_off) as! u32;
                seg.expr_len = info.expr_len;
            }
        } else {
            seg.is_passive = mode_bits == 1;
            seg.is_declarative = mode_bits == 3;
        }
        if mode_bits != 0 {
            if is_exprs {
                let rvt, rq, ok_rv = decode_val_type_ext(data, cursor, mod.types.len);
                guard ok_rv && is_ref_type(rvt) else {
                    return WasmError.InvalidValType;
                }
                seg.elem_type = rvt;
                seg.ref_qual = rq;
            } else {
                let p = cursor;
                guard p >= 0 && p < data.len else { return WasmError.UnexpectedEof; }
                let tb = data[p];
                cursor = p + 1;
                guard tb == 0x00 else { return WasmError.InvalidCodeBody; }
            }
        }
        if !seg.is_passive && !seg.is_declarative {
            let ti: i64 = seg.table_idx;
            guard ti >= 0 && ti < mod.tables.len
                && ref_type_matches(mod, seg.elem_type, seg.ref_qual, mod.tables[ti].elem_type, mod.tables[ti].ref_qual)
            else {
                return WasmError.TypeValidationFailed;
            }
        }

        let num_elem, ok_ne = decode_u32_leb(data, cursor);
        guard ok_ne else { return WasmError.InvalidLeb128; }
        guard num_elem <= mod.limits.max_table_elements else { return WasmError.TableLimitExceeded; }
        for _ in num_elem as i64 {
            if is_exprs {
                let ev_info, ok_ev = evaluate_constant_expr_ext(data, cursor, mod.globals[..], mod.types.len);
                guard ok_ev && !ev_info.has_expr else { return WasmError.InvalidCodeBody; }
                guard validate_const_ref_match(mod, ev_info, seg.elem_type, seg.ref_qual) else {
                    return WasmError.TypeValidationFailed;
                }
                let eg = ev_info.global_idx;
                if eg >= 0 {
                    guard eg <= 0x7FFFFFFE else { return WasmError.TypeValidationFailed; }
                    mod.elem_funcs.push(ELEM_GLOBAL_FLAG | (eg as! u32));
                } else {
                    mod.elem_funcs.push(ev_info.val.bits as! u32);
                }
            } else {
                let f_idx, ok_fi = decode_u32_leb(data, cursor);
                guard ok_fi else { return WasmError.InvalidLeb128; }
                guard f_idx < total_funcs else { return WasmError.TypeValidationFailed; }
                mark_func_declared(mod, f_idx);
                mod.elem_funcs.push(f_idx);
            }
        }
        seg.elem_len = num_elem;
        mod.elem_segments.push(seg);
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_code_section(mod: Module&, data: const u8[:], sec_abs_off: i64) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count == mod.funcs.len else { return WasmError.SectionSizeMismatch; }

    for &f in mod.funcs {
        let body_size, ok_bs = decode_u32_leb(data, cursor);
        // Defense(section-slice-overflow): Validates body_size <= data.len - cursor instead of cursor + body_size <= data.len before computing body_end.
        // Cost: integer overflow on crafted LEB128 body sizes leading to out-of-bounds slicing or truncated decoding.
        guard ok_bs && cursor >= 0 && body_size <= data.len - cursor else { return WasmError.UnexpectedEof; }
        let body_end = cursor + body_size;

        let local_vec_count, ok_lvc = decode_u32_leb(data, cursor);
        guard ok_lvc else { return WasmError.InvalidLeb128; }

        let l_start = mod.local_decls.len as! u32;
        var total_l: i64 = 0;
        for _ in local_vec_count as i64 {
            let l_count, ok_lc = decode_u32_leb(data, cursor);
            guard ok_lc && cursor >= 0 && cursor < body_end && cursor < data.len else {
                return WasmError.UnexpectedEof;
            }
            let vt, rq, ok_vt = decode_val_type_ext(data, cursor, mod.types.len);
            guard ok_vt && cursor <= body_end else { return WasmError.InvalidValType; }
            total_l += l_count;
            guard total_l <= mod.limits.max_locals_per_fn else {
                return WasmError.InvalidCodeBody;
            }
            mod.local_decls.push(LocalDecl { count: l_count, val_type: vt, ref_qual: rq });
        }

        guard cursor <= body_end else { return WasmError.InvalidCodeBody; }
        f.local_start = l_start;
        f.local_decl_len = local_vec_count;
        f.total_locals = total_l as! u32;
        f.code_off = (sec_abs_off + cursor) as! u32;
        f.code_len = (body_end - cursor) as! u32;
        cursor = body_end;
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_data_section(mod: Module&, data: const u8[:], sec_abs_off: i64) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_data_segments else { return WasmError.TooManyDataSegments; }
    if mod.data_count >= 0 {
        guard count == mod.data_count else { return WasmError.SectionSizeMismatch; }
    }

    for _ in count as i64 {
        let flags, ok_fl = decode_u32_leb(data, cursor);
        guard ok_fl else { return WasmError.InvalidLeb128; }

        var seg = DataSegment { .. };
        match flags {
            0, 2 => {
                var m_idx: u32 = 0;
                if flags == 2 {
                    let mi, ok_mi = decode_u32_leb(data, cursor);
                    guard ok_mi else { return WasmError.InvalidLeb128; }
                    m_idx = mi;
                }
                let mi_i: i64 = m_idx;
                guard mi_i >= 0 && mi_i < mod.memories.len else { return WasmError.TypeValidationFailed; }
                let expect_vt = if mod.memories[mi_i].limits.is_mem64 { ValType.I64 } else { ValType.I32 };
                let info, ok_e = evaluate_constant_expr_ext(data, cursor, mod.globals[..], mod.types.len);
                guard ok_e else { return WasmError.InvalidCodeBody; }
                guard validate_offset_expr(mod, info, expect_vt) else { return WasmError.TypeValidationFailed; }
                seg.mem_idx = m_idx;
                seg.offset = as_u32(info.val);
                seg.offset64 = info.val.bits;
                seg.offset_global_idx = info.global_idx;
                if info.has_expr {
                    seg.expr_off = (sec_abs_off + info.expr_rel_off) as! u32;
                    seg.expr_len = info.expr_len;
                }
                seg.is_passive = false;
            },
            1 => { seg.is_passive = true; },
            _ => { return WasmError.InvalidCodeBody; },
        }

        let data_len, ok_dl = decode_u32_leb(data, cursor);
        guard ok_dl && data_len <= data.len - cursor else { return WasmError.UnexpectedEof; }
        seg.data_off = (sec_abs_off + cursor) as! u32;
        seg.data_len = data_len;
        cursor += data_len;
        mod.data_segments.push(seg);
    }
    guard cursor == data.len else { return WasmError.SectionSizeMismatch; }
    return WasmError.Ok;
}

fn parse_datacount_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt && cursor == data.len else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_data_segments else { return WasmError.TooManyDataSegments; }
    mod.data_count = count;
    return WasmError.Ok;
}

// Invariant(wasm3-section-order): Maps Tag section 13 to rank 6 (after Memory 5, before Global 6) and DataCount 12 to rank 11 (before Code 10).
// Cost: rejecting valid Wasm 2.0/3.0 binaries or allowing duplicate or out-of-order sections.
inline fn section_order_rank(sec_id: u8) -> i32 {
    return match sec_id {
        13 => 6,
        6 => 7,
        7 => 8,
        8 => 9,
        9 => 10,
        12 => 11,
        10 => 12,
        11 => 13,
        _ => sec_id,
    };
}

// Decodes a WebAssembly binary module into `mod` without running bytecode validation.
fn decode_module(
    mod:       Module&,
    raw_bytes: const u8[:],
    limits:    SandboxLimits = SandboxLimits { .. },
) -> WasmError {
    reset_module(mod);
    mod.limits = limits;

    guard raw_bytes.len >= 8 else { return WasmError.UnexpectedEof; }
    let magic = read_le_u32(raw_bytes, 0);
    guard magic == WASM_MAGIC else { return WasmError.InvalidMagic; }
    let version = read_le_u32(raw_bytes, 4);
    guard version == WASM_VERSION else { return WasmError.InvalidVersion; }

    mod.raw_wasm.append(raw_bytes);
    let raw = mod.raw_wasm[..];
    var cursor:    i64 = 8;
    var last_rank: i32 = 0;
    var saw_code = false;

    while cursor >= 0 && cursor < raw.len {
        let sec_id = raw[cursor];
        cursor += 1;

        let sec_size, ok_sz = decode_u32_leb(raw, cursor);
        let sec_abs_off = cursor;
        let sec_end = sec_abs_off + sec_size;
        guard ok_sz && sec_abs_off >= 0 && sec_abs_off <= sec_end && sec_end <= raw.len else {
            return if ok_sz { WasmError.UnexpectedEof } else { WasmError.InvalidLeb128 };
        }

        let sec_data = raw[sec_abs_off..sec_end];
        cursor = sec_end;

        if sec_id != 0 {
            guard sec_id <= 13 else { return WasmError.MalformedSectionId; }
            let rank = section_order_rank(sec_id);
            guard rank > last_rank else { return WasmError.InvalidSectionOrder; }
            last_rank = rank;
        }

        let err = match sec_id {
            0 => parse_custom_section(sec_data),
            1 => parse_type_section(mod, sec_data),
            2 => parse_import_section(mod, sec_data),
            3 => parse_func_section(mod, sec_data),
            4 => parse_table_section(mod, sec_data),
            5 => parse_memory_section(mod, sec_data),
            6 => parse_global_section(mod, sec_data, sec_abs_off),
            7 => parse_export_section(mod, sec_data, sec_abs_off),
            8 => parse_start_section(mod, sec_data),
            9 => parse_element_section(mod, sec_data, sec_abs_off),
            10 => parse_code_section(mod, sec_data, sec_abs_off),
            11 => parse_data_section(mod, sec_data, sec_abs_off),
            12 => parse_datacount_section(mod, sec_data),
            13 => parse_tag_section(mod, sec_data),
            _ => WasmError.MalformedSectionId,
        };
        guard err == WasmError.Ok else { return err; }
        if sec_id == 10 { saw_code = true; }
    }

    if mod.funcs.len > 0 && !saw_code {
        return WasmError.SectionSizeMismatch;
    }
    return WasmError.Ok;
}
