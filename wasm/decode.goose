// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly binary section decoders and top-level `decode_module`.
// Strictly adheres to W3C WebAssembly Core Specification Section 5 (Binary Format).
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .module;

fn parse_val_type_vec(mod: Module&, data: const u8[:], cursor: i64&) -> u32, u16, WasmError {
    let count, ok_c = decode_u32_leb(data, cursor);
    guard ok_c else { return 0, 0, WasmError.InvalidLeb128; }
    guard count <= 1024 else { return 0, 0, WasmError.TooManyTypes; }
    let start = mod.type_vals.len as! u32;
    for _ in count as i64 {
        let p = cursor;
        guard p >= 0 && p < data.len else { return 0, 0, WasmError.UnexpectedEof; }
        let vt, ok_vt = parse_val_type(data[p]);
        cursor = p + 1;
        guard ok_vt && vt != ValType.EmptyBlock else { return 0, 0, WasmError.InvalidValType; }
        mod.type_vals.push(vt);
    }
    return start, count as! u16, WasmError.Ok;
}

fn parse_table_entry(mod: Module&, data: const u8[:], cursor: i64&) -> WasmError {
    let p = cursor;
    guard p >= 0 && p < data.len else { return WasmError.UnexpectedEof; }
    let elem_vt, ok_vt = parse_val_type(data[p]);
    cursor = p + 1;
    guard ok_vt && (elem_vt == ValType.FuncRef || elem_vt == ValType.ExternRef) else {
        return WasmError.InvalidValType;
    }
    let limits, ok_lim = parse_limits(data, cursor);
    guard ok_lim else { return WasmError.InvalidCodeBody; }
    guard mod.tables.len < 256 else { return WasmError.TooManyTables; }
    mod.tables.push(TableType { elem_type: elem_vt, limits: limits });
    return WasmError.Ok;
}

fn parse_memory_entry(mod: Module&, data: const u8[:], cursor: i64&) -> WasmError {
    let limits, ok_lim = parse_limits(data, cursor);
    guard ok_lim else { return WasmError.InvalidCodeBody; }
    guard limits.min <= 65536 && (!limits.has_max || limits.max <= 65536) else {
        return WasmError.MemoryLimitExceeded;
    }
    guard mod.memories.len < 16 else { return WasmError.TooManyMemories; }
    mod.memories.push(MemoryType { limits: limits });
    return WasmError.Ok;
}

fn parse_global_type(data: const u8[:], cursor: i64&) -> GlobalType, WasmError {
    let p = cursor;
    guard p >= 0 && p <= data.len - 2 else { return GlobalType { .. }, WasmError.UnexpectedEof; }
    let vt, ok_vt = parse_val_type(data[p]);
    let mut_b = data[p + 1];
    cursor = p + 2;
    guard ok_vt && vt != ValType.EmptyBlock else { return GlobalType { .. }, WasmError.InvalidValType; }
    guard mut_b == 0x00 || mut_b == 0x01 else { return GlobalType { .. }, WasmError.InvalidCodeBody; }
    return GlobalType { val_type: vt, is_mut: mut_b == 0x01 }, WasmError.Ok;
}

fn parse_type_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_types else { return WasmError.TooManyTypes; }

    for _ in count as i64 {
        let p = cursor;
        guard p >= 0 && p < data.len else { return WasmError.UnexpectedEof; }
        guard data[p] == 0x60 else { return WasmError.TypeValidationFailed; }
        cursor = p + 1;
        let p_start, p_len, err_p = parse_val_type_vec(mod, data, cursor);
        guard err_p == WasmError.Ok else { return err_p; }
        let r_start, r_len, err_r = parse_val_type_vec(mod, data, cursor);
        guard err_r == WasmError.Ok else { return err_r; }
        mod.types.push(FuncType {
            param_start:  p_start,
            param_len:    p_len,
            result_start: r_start,
            result_len:   r_len,
        });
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
                let gt, err_g = parse_global_type(data, cursor);
                guard err_g == WasmError.Ok else { return err_g; }
                guard (mod.globals.len as u32) < mod.limits.max_globals else { return WasmError.TooManyGlobals; }
                item.kind = ExternalKind.Global;
                item.global_type = gt;
                mod.imports.push(item);
                mod.globals.push(GlobalItem {
                    global_type: gt,
                    init_val:    Val { kind: gt.val_type, bits: 0, bits_hi: 0 },
                    is_import:   true,
                    ..
                });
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
        let err = parse_table_entry(mod, data, cursor);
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

fn parse_global_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    let total_funcs = mod.import_func_count + (mod.funcs.len as! u32);
    for _ in count as i64 {
        let gt, err_g = parse_global_type(data, cursor);
        guard err_g == WasmError.Ok else { return err_g; }
        let init_val, glob_idx, ok_expr = evaluate_constant_expr(data, cursor);
        guard ok_expr else { return WasmError.InvalidCodeBody; }
        if glob_idx >= 0 {
            let gi: i64 = glob_idx;
            guard gi < mod.globals.len && mod.globals[gi].is_import && !mod.globals[gi].global_type.is_mut
                && mod.globals[gi].global_type.val_type == gt.val_type
            else {
                return WasmError.TypeValidationFailed;
            }
        } else {
            guard init_val.kind == gt.val_type else { return WasmError.TypeValidationFailed; }
            if init_val.kind == ValType.FuncRef && init_val.bits != REF_NULL_BITS {
                guard init_val.bits < total_funcs else { return WasmError.TypeValidationFailed; }
                mark_func_declared(mod, init_val.bits as! u32);
            }
        }
        guard (mod.globals.len as u32) < mod.limits.max_globals else { return WasmError.TooManyGlobals; }
        mod.globals.push(GlobalItem {
            global_type:     gt,
            init_val:        init_val,
            init_global_idx: glob_idx,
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
            _ => { return WasmError.InvalidCodeBody; },
        }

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

fn parse_element_section(mod: Module&, data: const u8[:]) -> WasmError {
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
            guard t_idx < mod.tables.len else { return WasmError.TypeValidationFailed; }
            let off_val, off_g, ok_e = evaluate_constant_expr(data, cursor);
            guard ok_e else { return WasmError.InvalidCodeBody; }
            guard validate_i32_offset_expr(mod, off_val, off_g) else { return WasmError.TypeValidationFailed; }
            seg.table_idx = t_idx;
            seg.offset = as_u32(off_val);
            seg.offset_global_idx = off_g;
        } else {
            seg.is_passive = mode_bits == 1;
            seg.is_declarative = mode_bits == 3;
        }
        if mode_bits != 0 {
            let p = cursor;
            guard p >= 0 && p < data.len else { return WasmError.UnexpectedEof; }
            let tb = data[p];
            cursor = p + 1;
            if is_exprs {
                let rvt, ok_rv = parse_val_type(tb);
                guard ok_rv && (rvt == ValType.FuncRef || rvt == ValType.ExternRef) else {
                    return WasmError.InvalidValType;
                }
                seg.elem_type = rvt;
            } else {
                guard tb == 0x00 else { return WasmError.InvalidCodeBody; }
            }
        }
        if !seg.is_passive && !seg.is_declarative {
            let ti: i64 = seg.table_idx;
            guard ti >= 0 && ti < mod.tables.len && mod.tables[ti].elem_type == seg.elem_type else {
                return WasmError.TypeValidationFailed;
            }
        }

        let num_elem, ok_ne = decode_u32_leb(data, cursor);
        guard ok_ne else { return WasmError.InvalidLeb128; }
        guard num_elem <= mod.limits.max_table_elements else { return WasmError.TableLimitExceeded; }
        for _ in num_elem as i64 {
            if is_exprs {
                let ev, eg, ok_ev = evaluate_constant_expr(data, cursor);
                guard ok_ev else { return WasmError.InvalidCodeBody; }
                if eg >= 0 {
                    let gi: i64 = eg;
                    guard gi < mod.globals.len && eg <= 0x7FFFFFFE && mod.globals[gi].is_import
                        && !mod.globals[gi].global_type.is_mut
                        && mod.globals[gi].global_type.val_type == seg.elem_type
                    else {
                        return WasmError.TypeValidationFailed;
                    }
                    mod.elem_funcs.push(ELEM_GLOBAL_FLAG | (eg as! u32));
                } else {
                    guard ev.kind == seg.elem_type else { return WasmError.TypeValidationFailed; }
                    if ev.kind == ValType.FuncRef && ev.bits != REF_NULL_BITS {
                        guard ev.bits < total_funcs else { return WasmError.TypeValidationFailed; }
                        mark_func_declared(mod, ev.bits as! u32);
                    }
                    mod.elem_funcs.push(ev.bits as! u32);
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
        guard ok_bs && cursor >= 0 && body_size <= data.len - cursor else { return WasmError.UnexpectedEof; }
        let body_end = cursor + body_size;

        let local_vec_count, ok_lvc = decode_u32_leb(data, cursor);
        guard ok_lvc else { return WasmError.InvalidLeb128; }

        let l_start = mod.local_decls.len as! u32;
        var total_l: i64 = 0;
        for _ in local_vec_count as i64 {
            let l_count, ok_lc = decode_u32_leb(data, cursor);
            let p = cursor;
            guard ok_lc && p >= 0 && p < body_end && p < data.len else { return WasmError.UnexpectedEof; }
            let vt, ok_vt = parse_val_type(data[p]);
            cursor = p + 1;
            guard ok_vt && vt != ValType.EmptyBlock else { return WasmError.InvalidValType; }
            total_l += l_count;
            guard total_l <= mod.limits.max_locals_per_fn else {
                return WasmError.InvalidCodeBody;
            }
            mod.local_decls.push(LocalDecl { count: l_count, val_type: vt });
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
            0 => {
                guard mod.memories.len > 0 else { return WasmError.TypeValidationFailed; }
                let off_val, off_g, ok_e = evaluate_constant_expr(data, cursor);
                guard ok_e else { return WasmError.InvalidCodeBody; }
                guard validate_i32_offset_expr(mod, off_val, off_g) else { return WasmError.TypeValidationFailed; }
                seg.mem_idx = 0;
                seg.offset = as_u32(off_val);
                seg.offset_global_idx = off_g;
                seg.is_passive = false;
            },
            1 => { seg.is_passive = true; },
            2 => {
                let m_idx, ok_mi = decode_u32_leb(data, cursor);
                guard ok_mi && m_idx < mod.memories.len else { return WasmError.TypeValidationFailed; }
                let off_val, off_g, ok_e = evaluate_constant_expr(data, cursor);
                guard ok_e else { return WasmError.InvalidCodeBody; }
                guard validate_i32_offset_expr(mod, off_val, off_g) else { return WasmError.TypeValidationFailed; }
                seg.mem_idx = m_idx;
                seg.offset = as_u32(off_val);
                seg.offset_global_idx = off_g;
                seg.is_passive = false;
            },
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

// Maps Wasm section ID to monotonic order rank (Wasm 3.0 order: 1..5 -> 13(Tag) -> 6..9 -> 12 -> 10 -> 11).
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
    let magic = core::read_le_u32(raw_bytes, 0);
    guard magic == WASM_MAGIC else { return WasmError.InvalidMagic; }
    let version = core::read_le_u32(raw_bytes, 4);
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
            guard sec_id <= 12 else { return WasmError.MalformedSectionId; }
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
            6 => parse_global_section(mod, sec_data),
            7 => parse_export_section(mod, sec_data, sec_abs_off),
            8 => parse_start_section(mod, sec_data),
            9 => parse_element_section(mod, sec_data),
            10 => parse_code_section(mod, sec_data, sec_abs_off),
            11 => parse_data_section(mod, sec_data, sec_abs_off),
            12 => parse_datacount_section(mod, sec_data),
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
