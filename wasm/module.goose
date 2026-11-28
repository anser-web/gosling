// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly binary module decoder and resizable root-struct representation.
// Strictly adheres to W3C WebAssembly Core Specification Section 5 (Binary Format).
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .ir;

const WASM_MAGIC:   u32 = 0x6D736100; // \0asm in little-endian
const WASM_VERSION: u32 = 0x00000001;

enum ExternalKind {
    Function,
    Table,
    Memory,
    Global,
}

struct ExportItem {
    name:      u8[..128]    = [],
    name_hash: u32          = 0,
    kind:      ExternalKind = ExternalKind.Function,
    index:     u32          = 0,
}

struct ImportItem {
    module_name: u8[..128]    = [],
    field_name:  u8[..128]    = [],
    kind:        ExternalKind = ExternalKind.Function,
    type_idx:    u32          = 0,
    limits:      Limits       = Limits { .. },
    global_type: GlobalType   = GlobalType { .. },
}

struct GlobalItem {
    global_type:     GlobalType = GlobalType { .. },
    init_val:        Val        = Val { .. },
    init_global_idx: i32        = -1,
    is_import:       bool       = false,
}

struct LocalDecl {
    count:    u32     = 0,
    val_type: ValType = ValType.I32,
}

struct FunctionBody {
    type_idx:         u32  = 0,
    local_start:      u32  = 0,
    local_decl_len:   u32  = 0,
    total_locals:     u32  = 0,
    code_off:         u32  = 0,
    code_len:         u32  = 0,
    ir_start:         u32  = 0,
    ir_len:           u32  = 0,
    frame_slots:      u16  = 0,
    param_count:      u16  = 0,
    non_param_locals: u16  = 0,
    result_count:     u16  = 0,
    entry_fuel:       u16  = 1,
    has_ref_locals:   bool = false,
    ext_locals:       bool = false,
}

struct DataSegment {
    mem_idx:           u32  = 0,
    offset:            u32  = 0,
    offset_global_idx: i32  = -1,
    data_off:          u32  = 0,
    data_len:          u32  = 0,
    is_passive:        bool = false,
}

struct ElementSegment {
    table_idx:         u32  = 0,
    offset:            u32  = 0,
    offset_global_idx: i32  = -1,
    elem_start:        u32  = 0,
    elem_len:          u32  = 0,
    is_passive:        bool = false,
    is_declarative:    bool = false,
}

// Immutable parsed & validated WebAssembly blueprint shared across instances.
root struct Module {
    limits:            SandboxLimits       = SandboxLimits { .. },
    import_func_count: u32                 = 0,
    start_func_idx:    i64                 = -1,
    data_count:        i64                 = -1,
    validated:         bool                = false,
    uses_v128:         bool                = false,
    tables:            TableType[..4]      = [],
    memories:          MemoryType[..1]     = [],
    raw_wasm:          u8[>..]             = [],
    types:             FuncType[>..]       = [],
    type_vals:         ValType[>..]        = [],
    import_funcs:      ImportItem[>..]     = [],
    funcs:             FunctionBody[>..]   = [],
    local_decls:       LocalDecl[>..]      = [],
    ir:                IrInstr[>..<]       = [],
    const64:           u64[>..]            = [],
    br_tables:         BrTableDesc[>..]    = [],
    br_targets:        u32[>..]            = [],
    globals:           GlobalItem[>..]     = [],
    exports:           ExportItem[>..]     = [],
    data_segments:     DataSegment[>..]    = [],
    elem_segments:     ElementSegment[>..] = [],
    elem_funcs:        u32[>..]            = [],
}

fn reset_module(mod: Module&) {
    mod.import_func_count = 0;
    mod.start_func_idx = -1;
    mod.data_count = -1;
    mod.validated = false;
    mod.uses_v128 = false;
    mod.tables.clear();
    mod.memories.clear();
    if mod.raw_wasm.len > 0 { mod.raw_wasm.clear(); }
    if mod.types.len > 0 { mod.types.clear(); }
    if mod.type_vals.len > 0 { mod.type_vals.clear(); }
    if mod.import_funcs.len > 0 { mod.import_funcs.clear(); }
    if mod.funcs.len > 0 { mod.funcs.clear(); }
    if mod.local_decls.len > 0 { mod.local_decls.clear(); }
    if mod.ir.len > 0 { mod.ir.clear(); }
    if mod.const64.len > 0 { mod.const64.clear(); }
    if mod.br_tables.len > 0 { mod.br_tables.clear(); }
    if mod.br_targets.len > 0 { mod.br_targets.clear(); }
    if mod.globals.len > 0 { mod.globals.clear(); }
    if mod.exports.len > 0 { mod.exports.clear(); }
    if mod.data_segments.len > 0 { mod.data_segments.clear(); }
    if mod.elem_segments.len > 0 { mod.elem_segments.clear(); }
    if mod.elem_funcs.len > 0 { mod.elem_funcs.clear(); }
}

// Returns the raw bytecode slice for function body `fn_body`.
inline fn func_code_slice(mod: const Module&, fn_body: const FunctionBody&) -> const u8[:] {
    let start = fn_body.code_off as i64;
    let end = start + fn_body.code_len;
    guard start >= 0 && end <= mod.raw_wasm.len else { return ""; }
    return mod.raw_wasm[start..end];
}

// Returns the raw bytes slice for data segment `seg`.
inline fn data_segment_slice(mod: const Module&, seg: const DataSegment&) -> const u8[:] {
    let start = seg.data_off as i64;
    let end = start + seg.data_len;
    guard start >= 0 && end <= mod.raw_wasm.len else { return ""; }
    return mod.raw_wasm[start..end];
}

// FNV-1a 32-bit hash for fast export lookup and O(1) Bloom-filtered duplicate rejection.
inline fn hash_export_name(name: const u8[:]) -> u32 {
    var h: u32 = 0x811C9DC5;
    for b in name {
        h ^= b;
        h *= 0x01000193;
    }
    return h;
}

// Looks up export by exact UTF-8 name.
fn find_export(mod: const Module&, name: const u8[:]) -> ExportItem, bool {
    let h = hash_export_name(name);
    for i in mod.exports.len {
        let e = mod.exports[i];
        if e.name_hash == h && e.name[..] == name {
            return e, true;
        }
    }
    return ExportItem { .. }, false;
}

// Parses Wasm limits (0x00 min, 0x01 min max). Rolls back `cursor` on error.
fn parse_limits(data: const u8[:], cursor: i64&) -> Limits, bool {
    let saved_cursor = cursor;
    var ok = false;
    defer if !ok { cursor = saved_cursor; };

    guard cursor < data.len else { return Limits { .. }, false; }
    let flag = data[cursor];
    cursor += 1;
    let min_val, ok_min = decode_u32_leb(data, cursor);
    guard ok_min else { return Limits { .. }, false; }

    if flag == 0x01 {
        let max_val, ok_max = decode_u32_leb(data, cursor);
        guard ok_max && min_val <= max_val else { return Limits { .. }, false; }
        ok = true;
        return Limits { min: min_val, max: max_val, has_max: true }, true;
    } else if flag == 0x00 {
        ok = true;
        return Limits { min: min_val, max: 0, has_max: false }, true;
    }
    return Limits { .. }, false;
}

// Evaluates a Wasm constant expression (`*.const`, `ref.null`, `ref.func`, `global.get`).
// Returns `(val, global_idx_or_neg1, ok)` and rolls back `cursor` on error.
fn evaluate_constant_expr(data: const u8[:], cursor: i64&) -> Val, i32, bool {
    let saved_cursor = cursor;
    var ok = false;
    defer if !ok { cursor = saved_cursor; };

    guard cursor < data.len else { return Val { .. }, -1, false; }
    let op = data[cursor];
    cursor += 1;
    var result = Val { .. };
    var glob_idx: i32 = -1;

    if op == 0x41 { // i32.const
        let v, ok_v = decode_i32_leb(data, cursor);
        guard ok_v else { return Val { .. }, -1, false; }
        result = val_i32(v);
    } else if op == 0x42 { // i64.const
        let v, ok_v = decode_i64_leb(data, cursor);
        guard ok_v else { return Val { .. }, -1, false; }
        result = val_i64(v);
    } else if op == 0x43 { // f32.const
        guard cursor + 4 <= data.len else { return Val { .. }, -1, false; }
        let u = core::read_le_u32(data, cursor);
        cursor += 4;
        result = Val { kind: ValType.F32, bits: u };
    } else if op == 0x44 { // f64.const
        guard cursor + 8 <= data.len else { return Val { .. }, -1, false; }
        let u = core::read_le_u64(data, cursor);
        cursor += 8;
        result = Val { kind: ValType.F64, bits: u };
    } else if op == 0x23 { // global.get
        let g, ok_g = decode_u32_leb(data, cursor);
        guard ok_g && g <= 0x7FFFFFFF else { return Val { .. }, -1, false; }
        glob_idx = g as! i32;
    } else if op == 0xD0 { // ref.null
        guard cursor < data.len else { return Val { .. }, -1, false; }
        let vt, ok_vt = parse_val_type(data[cursor]);
        cursor += 1;
        guard ok_vt && (vt == ValType.FuncRef || vt == ValType.ExternRef) else {
            return Val { .. }, -1, false;
        }
        result = val_null_ref(vt);
    } else if op == 0xD2 { // ref.func
        let f, ok_f = decode_u32_leb(data, cursor);
        guard ok_f else { return Val { .. }, -1, false; }
        result = val_funcref(f);
    } else {
        return Val { .. }, -1, false;
    }

    guard cursor < data.len && data[cursor] == 0x0B else { return Val { .. }, -1, false; }
    cursor += 1;
    ok = true;
    return result, glob_idx, true;
}

fn read_wasm_name(data: const u8[:], cursor: i64&) -> const u8[:], WasmError {
    let nlen, ok_l = decode_u32_leb(data, cursor);
    guard ok_l && nlen <= data.len - cursor else { return "", WasmError.UnexpectedEof; }
    let s = data[cursor..cursor + nlen];
    cursor += nlen;
    guard core::validate_utf8(s) else { return "", WasmError.InvalidUtf8; }
    return s, WasmError.Ok;
}

fn parse_val_type_vec(mod: Module&, data: const u8[:], cursor: i64&) -> u32, u16, WasmError {
    let count, ok_c = decode_u32_leb(data, cursor);
    guard ok_c else { return 0, 0, WasmError.InvalidLeb128; }
    guard count <= 1024 else { return 0, 0, WasmError.TooManyTypes; }
    let start = mod.type_vals.len as! u32;
    for _ in count as i64 {
        guard cursor < data.len else { return 0, 0, WasmError.UnexpectedEof; }
        let vt, ok_vt = parse_val_type(data[cursor]);
        cursor += 1;
        guard ok_vt && vt != ValType.EmptyBlock else { return 0, 0, WasmError.InvalidValType; }
        mod.type_vals.push(vt);
    }
    return start, count as! u16, WasmError.Ok;
}

fn parse_table_entry(mod: Module&, data: const u8[:], cursor: i64&) -> WasmError {
    guard cursor < data.len else { return WasmError.UnexpectedEof; }
    let elem_vt, ok_vt = parse_val_type(data[cursor]);
    cursor += 1;
    guard ok_vt && (elem_vt == ValType.FuncRef || elem_vt == ValType.ExternRef) else {
        return WasmError.InvalidValType;
    }
    let limits, ok_lim = parse_limits(data, cursor);
    guard ok_lim else { return WasmError.InvalidCodeBody; }
    guard mod.tables.len < 4 else { return WasmError.TooManyTables; }
    mod.tables.push(TableType { elem_type: elem_vt, limits: limits });
    return WasmError.Ok;
}

fn parse_memory_entry(mod: Module&, data: const u8[:], cursor: i64&) -> WasmError {
    let limits, ok_lim = parse_limits(data, cursor);
    guard ok_lim else { return WasmError.InvalidCodeBody; }
    guard limits.min <= 65536 && (!limits.has_max || limits.max <= 65536) else {
        return WasmError.MemoryLimitExceeded;
    }
    guard mod.memories.len < 1 else { return WasmError.TooManyMemories; }
    mod.memories.push(MemoryType { limits: limits });
    return WasmError.Ok;
}

fn parse_global_type(data: const u8[:], cursor: i64&) -> GlobalType, WasmError {
    guard cursor + 1 < data.len else { return GlobalType { .. }, WasmError.UnexpectedEof; }
    let vt, ok_vt = parse_val_type(data[cursor]);
    cursor += 1;
    guard ok_vt && vt != ValType.EmptyBlock else { return GlobalType { .. }, WasmError.InvalidValType; }
    let mut_b = data[cursor];
    cursor += 1;
    guard mut_b == 0x00 || mut_b == 0x01 else { return GlobalType { .. }, WasmError.InvalidCodeBody; }
    return GlobalType { val_type: vt, is_mut: mut_b == 0x01 }, WasmError.Ok;
}

fn parse_type_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_types else { return WasmError.TooManyTypes; }

    for _ in count as i64 {
        guard cursor < data.len else { return WasmError.UnexpectedEof; }
        guard data[cursor] == 0x60 else { return WasmError.TypeValidationFailed; }
        cursor += 1;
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

        guard cursor < data.len else { return WasmError.UnexpectedEof; }
        let kind_byte = data[cursor];
        cursor += 1;

        var item = ImportItem { .. };
        guard mod_name.len <= item.module_name.cap && field_name.len <= item.field_name.cap else {
            return WasmError.InvalidCodeBody;
        }
        item.module_name.append(mod_name);
        item.field_name.append(field_name);

        if kind_byte == 0x00 {
            let type_idx, ok_ti = decode_u32_leb(data, cursor);
            guard ok_ti else { return WasmError.InvalidLeb128; }
            guard type_idx < mod.types.len else { return WasmError.TypeValidationFailed; }
            item.kind = ExternalKind.Function;
            item.type_idx = type_idx;
            mod.import_funcs.push(item);
            mod.import_func_count += 1;
        } else if kind_byte == 0x01 {
            let err_t = parse_table_entry(mod, data, cursor);
            guard err_t == WasmError.Ok else { return err_t; }
        } else if kind_byte == 0x02 {
            let err_me = parse_memory_entry(mod, data, cursor);
            guard err_me == WasmError.Ok else { return err_me; }
        } else if kind_byte == 0x03 {
            let gt, err_g = parse_global_type(data, cursor);
            guard err_g == WasmError.Ok else { return err_g; }
            guard (mod.globals.len as u32) < mod.limits.max_globals else { return WasmError.TooManyGlobals; }
            mod.globals.push(GlobalItem {
                global_type: gt,
                init_val:    Val { kind: gt.val_type, bits: 0, bits_hi: 0 },
                is_import:   true,
                ..
            });
        } else {
            return WasmError.InvalidCodeBody;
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

    for _ in count as i64 {
        let gt, err_g = parse_global_type(data, cursor);
        guard err_g == WasmError.Ok else { return err_g; }
        let init_val, glob_idx, ok_expr = evaluate_constant_expr(data, cursor);
        guard ok_expr else { return WasmError.InvalidCodeBody; }
        if glob_idx >= 0 {
            guard glob_idx < mod.globals.len && !mod.globals[glob_idx as i64].global_type.is_mut
                && mod.globals[glob_idx as i64].global_type.val_type == gt.val_type
            else {
                return WasmError.TypeValidationFailed;
            }
        } else {
            guard init_val.kind == gt.val_type else { return WasmError.TypeValidationFailed; }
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

fn parse_export_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count <= mod.limits.max_exports else { return WasmError.TooManyExports; }

    let total_funcs = mod.import_func_count + (mod.funcs.len as! u32);
    var bloom = default<u64[8]>();
    for _ in count as i64 {
        let name, err_n = read_wasm_name(data, cursor);
        guard err_n == WasmError.Ok else { return err_n; }

        guard cursor < data.len else { return WasmError.UnexpectedEof; }
        let kind_byte = data[cursor];
        cursor += 1;

        let idx, ok_idx = decode_u32_leb(data, cursor);
        guard ok_idx else { return WasmError.InvalidLeb128; }

        var kind = ExternalKind.Function;
        if kind_byte == 0x00 {
            guard idx < total_funcs else { return WasmError.TypeValidationFailed; }
            kind = ExternalKind.Function;
        } else if kind_byte == 0x01 {
            guard idx < mod.tables.len else { return WasmError.TypeValidationFailed; }
            kind = ExternalKind.Table;
        } else if kind_byte == 0x02 {
            guard idx < mod.memories.len else { return WasmError.TypeValidationFailed; }
            kind = ExternalKind.Memory;
        } else if kind_byte == 0x03 {
            guard idx < mod.globals.len else { return WasmError.TypeValidationFailed; }
            kind = ExternalKind.Global;
        } else {
            return WasmError.InvalidCodeBody;
        }

        let nh = hash_export_name(name);
        let b1 = (nh & 511) as i64;
        let b2 = ((nh >> 9) & 511) as i64;
        let m1: u64 = (1 as u64) << ((b1 & 63) as! u64);
        let m2: u64 = (1 as u64) << ((b2 & 63) as! u64);
        if (bloom[b1 >> 6] & m1) != 0 && (bloom[b2 >> 6] & m2) != 0 {
            for j in mod.exports.len {
                let prev = mod.exports[j];
                if prev.name_hash == nh && prev.name[..] == name {
                    return WasmError.DuplicateExport;
                }
            }
        }
        bloom[b1 >> 6] |= m1;
        bloom[b2 >> 6] |= m2;

        var exp = ExportItem { name: [], name_hash: nh, kind: kind, index: idx };
        guard name.len <= exp.name.cap else { return WasmError.InvalidCodeBody; }
        exp.name.append(name);
        mod.exports.push(exp);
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
        mod.import_funcs[idx as i64].type_idx
    } else {
        mod.funcs[(idx - mod.import_func_count) as i64].type_idx
    };
    let ft = mod.types[type_idx as i64];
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

        var seg = ElementSegment { elem_start: mod.elem_funcs.len as! u32, .. };
        if flags == 0 {
            guard mod.tables.len > 0 else { return WasmError.TypeValidationFailed; }
            let off_val, off_g, ok_e = evaluate_constant_expr(data, cursor);
            guard ok_e else { return WasmError.InvalidCodeBody; }
            seg.table_idx = 0;
            seg.offset = as_u32(off_val);
            seg.offset_global_idx = off_g;
        } else if flags == 1 || flags == 3 {
            guard cursor < data.len && data[cursor] == 0x00 else { return WasmError.InvalidCodeBody; }
            cursor += 1;
            seg.is_passive = flags == 1;
            seg.is_declarative = flags == 3;
        } else if flags == 2 {
            let t_idx, ok_t = decode_u32_leb(data, cursor);
            guard ok_t && t_idx < mod.tables.len else { return WasmError.TypeValidationFailed; }
            let off_val, off_g, ok_e = evaluate_constant_expr(data, cursor);
            guard ok_e else { return WasmError.InvalidCodeBody; }
            guard cursor < data.len && data[cursor] == 0x00 else { return WasmError.InvalidCodeBody; }
            cursor += 1;
            seg.table_idx = t_idx;
            seg.offset = as_u32(off_val);
            seg.offset_global_idx = off_g;
        } else {
            return WasmError.InvalidCodeBody;
        }

        let num_elem, ok_ne = decode_u32_leb(data, cursor);
        guard ok_ne else { return WasmError.InvalidLeb128; }
        guard num_elem <= mod.limits.max_table_elements else { return WasmError.TableLimitExceeded; }
        for _ in num_elem as i64 {
            let f_idx, ok_fi = decode_u32_leb(data, cursor);
            guard ok_fi else { return WasmError.InvalidLeb128; }
            guard f_idx < total_funcs else { return WasmError.TypeValidationFailed; }
            mod.elem_funcs.push(f_idx);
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

    for f_idx in count as i64 {
        let body_size, ok_bs = decode_u32_leb(data, cursor);
        guard ok_bs && body_size <= data.len - cursor else { return WasmError.UnexpectedEof; }
        let body_end = cursor + body_size;

        let local_vec_count, ok_lvc = decode_u32_leb(data, cursor);
        guard ok_lvc else { return WasmError.InvalidLeb128; }

        let l_start = mod.local_decls.len as! u32;
        var total_l: i64 = 0;
        for _ in local_vec_count as i64 {
            let l_count, ok_lc = decode_u32_leb(data, cursor);
            guard ok_lc && cursor < body_end else { return WasmError.UnexpectedEof; }
            let vt, ok_vt = parse_val_type(data[cursor]);
            cursor += 1;
            guard ok_vt && vt != ValType.EmptyBlock else { return WasmError.InvalidValType; }
            total_l += l_count;
            guard total_l <= mod.limits.max_locals_per_fn else {
                return WasmError.InvalidCodeBody;
            }
            mod.local_decls.push(LocalDecl { count: l_count, val_type: vt });
        }

        guard cursor <= body_end else { return WasmError.InvalidCodeBody; }
        mod.funcs[f_idx].local_start = l_start;
        mod.funcs[f_idx].local_decl_len = local_vec_count;
        mod.funcs[f_idx].total_locals = total_l as! u32;
        mod.funcs[f_idx].code_off = (sec_abs_off + cursor) as! u32;
        mod.funcs[f_idx].code_len = (body_end - cursor) as! u32;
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
        if flags == 0 {
            guard mod.memories.len > 0 else { return WasmError.TypeValidationFailed; }
            let off_val, off_g, ok_e = evaluate_constant_expr(data, cursor);
            guard ok_e else { return WasmError.InvalidCodeBody; }
            seg.mem_idx = 0;
            seg.offset = as_u32(off_val);
            seg.offset_global_idx = off_g;
            seg.is_passive = false;
        } else if flags == 1 {
            seg.is_passive = true;
        } else if flags == 2 {
            let m_idx, ok_mi = decode_u32_leb(data, cursor);
            guard ok_mi && m_idx < mod.memories.len else { return WasmError.TypeValidationFailed; }
            let off_val, off_g, ok_e = evaluate_constant_expr(data, cursor);
            guard ok_e else { return WasmError.InvalidCodeBody; }
            seg.mem_idx = m_idx;
            seg.offset = as_u32(off_val);
            seg.offset_global_idx = off_g;
            seg.is_passive = false;
        } else {
            return WasmError.InvalidCodeBody;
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

// Maps Wasm section ID to monotonic order rank (Wasm 2.0 puts DataCount 12 between Element 9 and Code 10).
inline fn section_order_rank(sec_id: u8) -> i32 {
    if sec_id == 12 { return 10; }
    if sec_id == 10 { return 11; }
    if sec_id == 11 { return 12; }
    return sec_id;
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
    var cursor:    i64 = 8;
    var last_rank: i32 = 0;
    var saw_code = false;

    while cursor < mod.raw_wasm.len {
        let sec_id = mod.raw_wasm[cursor];
        cursor += 1;

        let sec_size, ok_sz = decode_u32_leb(mod.raw_wasm[..], cursor);
        guard ok_sz else { return WasmError.InvalidLeb128; }
        guard sec_size <= mod.raw_wasm.len - cursor else { return WasmError.UnexpectedEof; }

        let sec_abs_off = cursor;
        let sec_data = mod.raw_wasm[cursor..cursor + sec_size];
        cursor += sec_size;

        if sec_id != 0 {
            guard sec_id <= 12 else { return WasmError.MalformedSectionId; }
            let rank = section_order_rank(sec_id);
            guard rank > last_rank else { return WasmError.InvalidSectionOrder; }
            last_rank = rank;
        }

        let err = match sec_id {
            0 => WasmError.Ok,
            1 => parse_type_section(mod, sec_data),
            2 => parse_import_section(mod, sec_data),
            3 => parse_func_section(mod, sec_data),
            4 => parse_table_section(mod, sec_data),
            5 => parse_memory_section(mod, sec_data),
            6 => parse_global_section(mod, sec_data),
            7 => parse_export_section(mod, sec_data),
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
