// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Resizable root-struct representation of a parsed & validated WebAssembly module.
// Binary section decoders live in `wasm/decode.goose`.
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .ir;

const WASM_MAGIC:       u32 = 0x6D736100; // \0asm in little-endian
const WASM_VERSION:     u32 = 0x00000001;
const ELEM_GLOBAL_FLAG: u32 = 0x80000000; // Marks `global.get g` element expressions in `elem_funcs`

enum ExternalKind {
    Function,
    Table,
    Memory,
    Global,
}

struct ExportItem {
    name_off:  u32          = 0,
    name_len:  u32          = 0,
    name_hash: u32          = 0,
    index:     u32          = 0,
    kind:      ExternalKind = ExternalKind.Function,
}

struct ImportItem {
    module_name: u8[..128]    = [],
    field_name:  u8[..128]    = [],
    kind:        ExternalKind = ExternalKind.Function,
    type_idx:    u32          = 0,
    elem_type:   ValType      = ValType.FuncRef,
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
    table_idx:         u32     = 0,
    offset:            u32     = 0,
    offset_global_idx: i32     = -1,
    elem_start:        u32     = 0,
    elem_len:          u32     = 0,
    elem_type:         ValType = ValType.FuncRef,
    is_passive:        bool    = false,
    is_declarative:    bool    = false,
}

// Immutable parsed & validated WebAssembly blueprint shared across instances.
root struct Module {
    limits:            SandboxLimits       = SandboxLimits { .. },
    import_func_count: u32                 = 0,
    import_table_cnt:  u32                 = 0,
    import_mem_cnt:    u32                 = 0,
    start_func_idx:    i64                 = -1,
    data_count:        i64                 = -1,
    validated:         bool                = false,
    uses_v128:         bool                = false,
    tables:            TableType[>..]      = [],
    memories:          MemoryType[>..]     = [],
    raw_wasm:          u8[>..]             = [],
    types:             FuncType[>..]       = [],
    type_vals:         ValType[>..]        = [],
    imports:           ImportItem[>..]     = [],
    import_funcs:      ImportItem[>..]     = [],
    funcs:             FunctionBody[>..]   = [],
    func_declared:     bool[>..]           = [],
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
    mod.import_table_cnt = 0;
    mod.import_mem_cnt = 0;
    mod.start_func_idx = -1;
    mod.data_count = -1;
    mod.validated = false;
    mod.uses_v128 = false;
    if mod.tables.len > 0 { mod.tables.clear(); }
    if mod.memories.len > 0 { mod.memories.clear(); }
    if mod.raw_wasm.len > 0 { mod.raw_wasm.clear(); }
    if mod.types.len > 0 { mod.types.clear(); }
    if mod.type_vals.len > 0 { mod.type_vals.clear(); }
    if mod.imports.len > 0 { mod.imports.clear(); }
    if mod.import_funcs.len > 0 { mod.import_funcs.clear(); }
    if mod.funcs.len > 0 { mod.funcs.clear(); }
    if mod.func_declared.len > 0 { mod.func_declared.clear(); }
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
checkfree inline fn func_code_slice(mod: const Module&, fn_body: const FunctionBody&) -> const u8[:] {
    let start: i64 = fn_body.code_off;
    let end = start + fn_body.code_len;
    guard start >= 0 && start <= end && end <= mod.raw_wasm.len else { return ""; }
    return mod.raw_wasm[start..end];
}

// Returns the raw bytes slice for data segment `seg`.
checkfree inline fn data_segment_slice(mod: const Module&, seg: const DataSegment&) -> const u8[:] {
    let start: i64 = seg.data_off;
    let end = start + seg.data_len;
    guard start >= 0 && start <= end && end <= mod.raw_wasm.len else { return ""; }
    return mod.raw_wasm[start..end];
}

// FNV-1a 32-bit hash for fast export lookup and O(1) Bloom-filtered duplicate rejection.
checkfree inline fn hash_export_name(name: const u8[:]) -> u32 {
    var h: u32 = 0x811C9DC5;
    for b in name {
        h ^= b;
        h *= 0x01000193;
    }
    return h;
}

// Returns the zero-copy UTF-8 export name slice backed by `mod.raw_wasm`.
checkfree inline fn export_name_slice(mod: const Module&, exp: const ExportItem&) -> const u8[:] {
    let start: i64 = exp.name_off;
    let end = start + exp.name_len;
    guard start >= 0 && start <= end && end <= mod.raw_wasm.len else { return ""; }
    return mod.raw_wasm[start..end];
}

// Marks `func_idx` as a declared function reference target (W3C Wasm 2.0 Section 3.4).
fn mark_func_declared(mod: Module&, func_idx: u32) {
    let fi: i64 = func_idx;
    if fi >= mod.func_declared.len {
        mod.func_declared.resize(fi + 1, false);
    }
    guard fi >= 0 && fi < mod.func_declared.len else { return; }
    mod.func_declared[fi] = true;
}

// Looks up export by exact UTF-8 name.
fn find_export(mod: const Module&, name: const u8[:]) -> ExportItem, bool {
    let h = hash_export_name(name);
    for &e in mod.exports {
        if e.name_hash == h && export_name_slice(mod, e) == name {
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

    let pos = cursor;
    guard pos >= 0 && pos < data.len else { return Limits { .. }, false; }
    let flag = data[pos];
    cursor = pos + 1;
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

    let pos = cursor;
    guard pos >= 0 && pos < data.len else { return Val { .. }, -1, false; }
    let op = data[pos];
    cursor = pos + 1;
    var result = Val { .. };
    var glob_idx: i32 = -1;

    match op {
        0x41 => {
            let v, ok_v = decode_i32_leb(data, cursor);
            guard ok_v else { return Val { .. }, -1, false; }
            result = val_i32(v);
        },
        0x42 => {
            let v, ok_v = decode_i64_leb(data, cursor);
            guard ok_v else { return Val { .. }, -1, false; }
            result = val_i64(v);
        },
        0x43 => {
            let p = cursor;
            guard p >= 0 && p <= data.len - 4 else { return Val { .. }, -1, false; }
            result = Val { kind: ValType.F32, bits: core::read_le_u32(data, p) };
            cursor = p + 4;
        },
        0x44 => {
            let p = cursor;
            guard p >= 0 && p <= data.len - 8 else { return Val { .. }, -1, false; }
            result = Val { kind: ValType.F64, bits: core::read_le_u64(data, p) };
            cursor = p + 8;
        },
        0x23 => {
            let g, ok_g = decode_u32_leb(data, cursor);
            guard ok_g && g <= 0x7FFFFFFF else { return Val { .. }, -1, false; }
            glob_idx = g as! i32;
        },
        0xD0 => {
            let p = cursor;
            guard p >= 0 && p < data.len else { return Val { .. }, -1, false; }
            let vt, ok_vt = parse_val_type(data[p]);
            cursor = p + 1;
            guard ok_vt && (vt == ValType.FuncRef || vt == ValType.ExternRef) else {
                return Val { .. }, -1, false;
            }
            result = val_null_ref(vt);
        },
        0xD2 => {
            let f, ok_f = decode_u32_leb(data, cursor);
            guard ok_f else { return Val { .. }, -1, false; }
            result = val_funcref(f);
        },
        0xFD => {
            let sub_op, ok_s = decode_u32_leb(data, cursor);
            let p = cursor;
            guard ok_s && sub_op == 0x0C && p >= 0 && p <= data.len - 16 else { return Val { .. }, -1, false; }
            let lo = core::read_le_u64(data, p);
            let hi = core::read_le_u64(data, p + 8);
            cursor = p + 16;
            result = Val { kind: ValType.V128, bits: lo, bits_hi: hi };
        },
        _ => { return Val { .. }, -1, false; },
    }

    let end_p = cursor;
    guard end_p >= 0 && end_p < data.len && data[end_p] == 0x0B else { return Val { .. }, -1, false; }
    cursor = end_p + 1;
    ok = true;
    return result, glob_idx, true;
}

fn validate_i32_offset_expr(mod: const Module&, val: const Val&, glob_idx: i32) -> bool {
    if glob_idx >= 0 {
        let gi: i64 = glob_idx;
        return gi < mod.globals.len && mod.globals[gi].is_import && !mod.globals[gi].global_type.is_mut
            && mod.globals[gi].global_type.val_type == ValType.I32;
    }
    return val.kind == ValType.I32;
}

fn read_wasm_name(data: const u8[:], cursor: i64&) -> const u8[:], WasmError {
    let nlen, ok_l = decode_u32_leb(data, cursor);
    let p = cursor;
    let n = nlen as i64;
    let end = p + n;
    guard ok_l && p >= 0 && n >= 0 && p <= end && end <= data.len else { return "", WasmError.UnexpectedEof; }
    let s = data[p..end];
    cursor = end;
    guard core::validate_utf8(s) else { return "", WasmError.InvalidUtf8; }
    return s, WasmError.Ok;
}
