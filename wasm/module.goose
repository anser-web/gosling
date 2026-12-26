// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Resizable root-struct representation of a parsed & validated WebAssembly module.
// Binary section decoders live in `wasm/decode.goose`.
namespace gosling;

import std;
import core.bytes;
import core.math;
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
    Tag,
}

const CATCH_TAG:     u8 = 0; // catch $tag $l
const CATCH_TAG_REF: u8 = 1; // catch_ref $tag $l
const CATCH_ALL:     u8 = 2; // catch_all $l
const CATCH_ALL_REF: u8 = 3; // catch_all_ref $l

struct TagItem {
    type_idx:  u32  = 0,
    is_import: bool = false,
}

// Static zero-cost exception handler table entry emitted by `try_table`.
struct ExnHandler {
    start_pc:    u32 = 0,
    end_pc:      u32 = 0,
    target_pc:   u32 = 0,
    tag_idx:     u32 = 0,
    dst_slot:    u8  = 0,
    kind:        u8  = 0,
    param_count: u16 = 0,
    depth:       u16 = 0,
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
    ref_qual:    u32          = 0,
    limits:      Limits       = Limits { .. },
    global_type: GlobalType   = GlobalType { .. },
}

struct GlobalItem {
    global_type:     GlobalType = GlobalType { .. },
    init_val:        Val        = Val { .. },
    init_global_idx: i32        = -1,
    expr_off:        u32        = 0,
    expr_len:        u32        = 0,
    is_import:       bool       = false,
}

struct LocalDecl {
    count:    u32     = 0,
    val_type: ValType = ValType.I32,
    ref_qual: u32     = 0,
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
    offset64:          u64  = 0,
    offset_global_idx: i32  = -1,
    expr_off:          u32  = 0,
    expr_len:          u32  = 0,
    data_off:          u32  = 0,
    data_len:          u32  = 0,
    is_passive:        bool = false,
}

struct ElementSegment {
    table_idx:         u32     = 0,
    offset:            u32     = 0,
    offset64:          u64     = 0,
    offset_global_idx: i32     = -1,
    expr_off:          u32     = 0,
    expr_len:          u32     = 0,
    elem_start:        u32     = 0,
    elem_len:          u32     = 0,
    elem_type:         ValType = ValType.FuncRef,
    ref_qual:          u32     = 0,
    is_passive:        bool    = false,
    is_declarative:    bool    = false,
}

// Immutable parsed & validated WebAssembly blueprint shared across instances.
root struct Module {
    limits:               SandboxLimits       = SandboxLimits { .. },
    import_func_count:    u32                 = 0,
    import_table_cnt:     u32                 = 0,
    import_mem_cnt:       u32                 = 0,
    import_tag_cnt:       u32                 = 0,
    start_func_idx:       i64                 = -1,
    data_count:           i64                 = -1,
    validated:            bool                = false,
    compiled_for_linking: bool                = false,
    uses_v128:            bool                = false,
    tables:               TableType[>..]      = [],
    memories:             MemoryType[>..]     = [],
    tags:                 TagItem[>..]        = [],
    raw_wasm:             u8[>..]             = [],
    types:                FuncType[>..]       = [],
    type_vals:            ValType[>..]        = [],
    type_quals:           u32[>..]            = [],
    imports:              ImportItem[>..]     = [],
    import_funcs:         ImportItem[>..]     = [],
    funcs:                FunctionBody[>..]   = [],
    func_declared:        bool[>..]           = [],
    local_decls:          LocalDecl[>..]      = [],
    ir:                   IrInstr[>..<]       = [],
    const64:              u64[>..]            = [],
    br_tables:            BrTableDesc[>..]    = [],
    br_targets:           u32[>..]            = [],
    exn_handlers:         ExnHandler[>..]     = [],
    globals:              GlobalItem[>..]     = [],
    exports:              ExportItem[>..]     = [],
    data_segments:        DataSegment[>..]    = [],
    elem_segments:        ElementSegment[>..] = [],
    elem_funcs:           u32[>..]            = [],
}

fn reset_module(mod: Module&) {
    mod.import_func_count = 0;
    mod.import_table_cnt = 0;
    mod.import_mem_cnt = 0;
    mod.import_tag_cnt = 0;
    mod.start_func_idx = -1;
    mod.data_count = -1;
    mod.validated = false;
    mod.compiled_for_linking = false;
    mod.uses_v128 = false;
    if mod.tables.len > 0 { mod.tables.clear(); }
    if mod.memories.len > 0 { mod.memories.clear(); }
    if mod.tags.len > 0 { mod.tags.clear(); }
    if mod.raw_wasm.len > 0 { mod.raw_wasm.clear(); }
    if mod.types.len > 0 { mod.types.clear(); }
    if mod.type_vals.len > 0 { mod.type_vals.clear(); }
    if mod.type_quals.len > 0 { mod.type_quals.clear(); }
    if mod.imports.len > 0 { mod.imports.clear(); }
    if mod.import_funcs.len > 0 { mod.import_funcs.clear(); }
    if mod.funcs.len > 0 { mod.funcs.clear(); }
    if mod.func_declared.len > 0 { mod.func_declared.clear(); }
    if mod.local_decls.len > 0 { mod.local_decls.clear(); }
    if mod.ir.len > 0 { mod.ir.clear(); }
    if mod.const64.len > 0 { mod.const64.clear(); }
    if mod.br_tables.len > 0 { mod.br_tables.clear(); }
    if mod.br_targets.len > 0 { mod.br_targets.clear(); }
    if mod.exn_handlers.len > 0 { mod.exn_handlers.clear(); }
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

// Decodes a Wasm 3.0 heaptype (1-byte `s7` abstract `0x70`/`0x6F`/`0x69` or non-negative `s33` type index).
fn decode_heap_type(data: const u8[:], cursor: i64&, num_types: i64) -> ValType, i32, bool {
    let saved = cursor;
    var ok = false;
    defer if !ok { cursor = saved; };
    guard saved >= 0 && saved < data.len else { return ValType.EmptyBlock, -1, false; }
    let first = data[saved];
    if (first & 0x80) == 0 && (first & 0x40) != 0 {
        cursor = saved + 1;
        if first == 0x70 { ok = true; return ValType.FuncRef, -1, true; }
        if first == 0x6F { ok = true; return ValType.ExternRef, -1, true; }
        if first == 0x69 { ok = true; return ValType.ExnRef, -1, true; }
        return ValType.EmptyBlock, -1, false;
    }
    let ht, ok_ht = decode_i64_leb(data, cursor);
    guard ok_ht && (cursor - saved) <= 5 && ht >= 0 && ht < num_types else {
        return ValType.EmptyBlock, -1, false;
    }
    ok = true;
    return ValType.FuncRef, ht as! i32, true;
}

// Decodes a Wasm 1.0/2.0/3.0 value type, including `(ref null ht)` (`0x63`) and `(ref ht)` (`0x64`).
// Returns `(ValType, RefQual, ok)`.
fn decode_val_type_ext(data: const u8[:], cursor: i64&, num_types: i64) -> ValType, u32, bool {
    let saved = cursor;
    var ok = false;
    defer if !ok { cursor = saved; };
    let p = cursor;
    guard p >= 0 && p < data.len else { return ValType.EmptyBlock, 0, false; }
    let b = data[p];
    cursor = p + 1;
    if b == 0x63 || b == 0x64 {
        let vt, ti, ok_h = decode_heap_type(data, cursor, num_types);
        guard ok_h else { return ValType.EmptyBlock, 0, false; }
        var rq: u32 = if b == 0x64 { REFQ_NON_NULL } else { 0 };
        if ti >= 0 { rq |= REFQ_CONCRETE | ((ti as! u32) & REFQ_IDX_MASK); }
        ok = true;
        return vt, rq, true;
    }
    let vt, ok_vt = parse_val_type(b);
    guard ok_vt && vt != ValType.EmptyBlock else { return ValType.EmptyBlock, 0, false; }
    ok = true;
    return vt, 0, true;
}

// Checks Wasm 3.0 value-type subtyping (`(ref $t) <: (ref null $t) <: (ref null func)`, etc.).
checkfree fn ref_type_matches(
    mod:    const Module&,
    act_vt: ValType,
    act_rq: u32,
    exp_vt: ValType,
    exp_rq: u32,
) -> bool {
    return val_type_matches_slices(mod.types[..], mod.type_vals[..], mod.type_quals[..], act_vt, act_rq, exp_vt, exp_rq);
}

// Parses Wasm limits (0x00/0x01 32-bit; 0x03 shared 32-bit; 0x04/0x05 Memory64; 0x07 shared Memory64).
// Rolls back `cursor` on error.
fn parse_limits(
    data:         const u8[:],
    cursor:       i64&,
    allow_mem64:  bool = false,
    allow_shared: bool = false,
) -> Limits, bool {
    let saved_cursor = cursor;
    var ok = false;
    defer if !ok { cursor = saved_cursor; };

    let pos = cursor;
    guard pos >= 0 && pos < data.len else { return Limits { .. }, false; }
    let flag = data[pos];
    cursor = pos + 1;

    if flag == 0x00 || flag == 0x01 || (allow_shared && flag == 0x03) {
        let min_val, ok_min = decode_u32_leb(data, cursor);
        guard ok_min else { return Limits { .. }, false; }
        if flag == 0x01 || flag == 0x03 {
            let max_val, ok_max = decode_u32_leb(data, cursor);
            guard ok_max && min_val <= max_val else { return Limits { .. }, false; }
            ok = true;
            return Limits {
                min:     min_val, max: max_val, min64: min_val, max64: max_val,
                has_max: true, is_mem64: false, is_shared: flag == 0x03,
            }, true;
        }
        ok = true;
        return Limits { min: min_val, max: 0, min64: min_val, max64: 0, has_max: false, is_mem64: false }, true;
    }
    if allow_mem64 && (flag == 0x04 || flag == 0x05 || (allow_shared && flag == 0x07)) {
        let min64, ok_min = decode_u64_leb(data, cursor);
        guard ok_min else { return Limits { .. }, false; }
        let min32 = min(min64, 0xFFFFFFFF) as! u32;
        if flag == 0x05 || flag == 0x07 {
            let max64, ok_max = decode_u64_leb(data, cursor);
            guard ok_max && min64 <= max64 else { return Limits { .. }, false; }
            let max32 = min(max64, 0xFFFFFFFF) as! u32;
            ok = true;
            return Limits {
                min:     min32, max: max32, min64: min64, max64: max64,
                has_max: true, is_mem64: true, is_shared: flag == 0x07,
            }, true;
        }
        ok = true;
        return Limits { min: min32, max: 0, min64: min64, max64: 0, has_max: false, is_mem64: true }, true;
    }
    return Limits { .. }, false;
}

struct ConstExprInfo {
    val:          Val  = Val { .. },
    ref_qual:     u32  = 0,
    is_ref_func:  bool = false,
    global_idx:   i32  = -1,
    expr_rel_off: u32  = 0,
    expr_len:     u32  = 0,
    has_expr:     bool = false,
}

// Evaluates a Wasm 1.0/2.0/3.0 Extended Constant Expression (`*.const`, `ref.null`, `ref.func`,
// `global.get`, `i32.add/sub/mul`, `i64.add/sub/mul`). Rolls back `cursor` on error.
fn evaluate_constant_expr_ext(
    data:        const u8[:],
    cursor:      i64&,
    mod_globals: const GlobalItem[:],
    num_types:   i64,
) -> ConstExprInfo, bool {
    let saved_cursor = cursor;
    var ok = false;
    defer if !ok { cursor = saved_cursor; };

    var stk:      Val[..64]  = [];
    var rq_stk:   u32[..64]  = [];
    var rf_stk:   bool[..64] = [];
    var op_count: u32        = 0;
    var uses_global = false;
    var first_glob: i32 = -1;

    while cursor >= 0 && cursor < data.len {
        let p = cursor;
        guard p >= 0 && p < data.len else { break; }
        let op = data[p];
        cursor = p + 1;
        if op == 0x0B {
            guard stk.len == 1 && rq_stk.len == 1 && rf_stk.len == 1 else { return ConstExprInfo { .. }, false; }
            let end_pos = cursor;
            var info = ConstExprInfo {
                val:         stk[0],
                ref_qual:    rq_stk[0],
                is_ref_func: rf_stk[0],
                global_idx:  -1,
                ..
            };
            if uses_global {
                if op_count == 1 && first_glob >= 0 {
                    info.global_idx = first_glob;
                } else {
                    info.expr_rel_off = saved_cursor as! u32;
                    info.expr_len = (end_pos - saved_cursor) as! u32;
                    info.has_expr = true;
                }
            }
            ok = true;
            return info, true;
        }
        op_count += 1;
        match op {
            0x41 => {
                let v, ok_v = decode_i32_leb(data, cursor);
                guard ok_v && stk.len < stk.cap && rq_stk.len < rq_stk.cap && rf_stk.len < rf_stk.cap else {
                    return ConstExprInfo { .. }, false;
                }
                stk.push(val_i32(v)); rq_stk.push(0); rf_stk.push(false);
            },
            0x42 => {
                let v, ok_v = decode_i64_leb(data, cursor);
                guard ok_v && stk.len < stk.cap && rq_stk.len < rq_stk.cap && rf_stk.len < rf_stk.cap else {
                    return ConstExprInfo { .. }, false;
                }
                stk.push(val_i64(v)); rq_stk.push(0); rf_stk.push(false);
            },
            0x43 => {
                let p = cursor;
                guard p >= 0 && p <= data.len - 4 && stk.len < stk.cap
                    && rq_stk.len < rq_stk.cap && rf_stk.len < rf_stk.cap
                else {
                    return ConstExprInfo { .. }, false;
                }
                stk.push(Val { kind: ValType.F32, bits: read_le_u32(data, p), bits_hi: 0 });
                rq_stk.push(0); rf_stk.push(false);
                cursor = p + 4;
            },
            0x44 => {
                let p = cursor;
                guard p >= 0 && p <= data.len - 8 && stk.len < stk.cap
                    && rq_stk.len < rq_stk.cap && rf_stk.len < rf_stk.cap
                else {
                    return ConstExprInfo { .. }, false;
                }
                stk.push(Val { kind: ValType.F64, bits: read_le_u64(data, p), bits_hi: 0 });
                rq_stk.push(0); rf_stk.push(false);
                cursor = p + 8;
            },
            0x23 => {
                let g, ok_g = decode_u32_leb(data, cursor);
                guard ok_g && g <= 0x7FFFFFFF && stk.len < stk.cap
                    && rq_stk.len < rq_stk.cap && rf_stk.len < rf_stk.cap
                else {
                    return ConstExprInfo { .. }, false;
                }
                let gi: i64 = g;
                guard gi >= 0 && gi < mod_globals.len && mod_globals[gi].is_import
                    && !mod_globals[gi].global_type.is_mut
                else {
                    return ConstExprInfo { .. }, false;
                }
                uses_global = true;
                if op_count == 1 { first_glob = g as! i32; }
                stk.push(Val { kind: mod_globals[gi].global_type.val_type, bits: 0, bits_hi: 0 });
                rq_stk.push(mod_globals[gi].global_type.ref_qual);
                rf_stk.push(false);
            },
            0xD0 => {
                let vt, ti, ok_vt = decode_heap_type(data, cursor, num_types);
                guard ok_vt && is_ref_type(vt) && stk.len < stk.cap
                    && rq_stk.len < rq_stk.cap && rf_stk.len < rf_stk.cap
                else {
                    return ConstExprInfo { .. }, false;
                }
                let rq: u32 = if ti >= 0 { REFQ_CONCRETE | ((ti as! u32) & REFQ_IDX_MASK) } else { 0 };
                stk.push(val_null_ref(vt));
                rq_stk.push(rq);
                rf_stk.push(false);
            },
            0xD2 => {
                let f, ok_f = decode_u32_leb(data, cursor);
                guard ok_f && stk.len < stk.cap && rq_stk.len < rq_stk.cap && rf_stk.len < rf_stk.cap else {
                    return ConstExprInfo { .. }, false;
                }
                stk.push(val_funcref(f));
                rq_stk.push(REFQ_NON_NULL);
                rf_stk.push(true);
            },
            0xFD => {
                let sub_op, ok_s = decode_u32_leb(data, cursor);
                let p = cursor;
                guard ok_s && sub_op == 0x0C && p >= 0 && p <= data.len - 16 && stk.len < stk.cap
                    && rq_stk.len < rq_stk.cap && rf_stk.len < rf_stk.cap
                else {
                    return ConstExprInfo { .. }, false;
                }
                let lo = read_le_u64(data, p);
                let hi = read_le_u64(data, p + 8);
                cursor = p + 16;
                stk.push(Val { kind: ValType.V128, bits: lo, bits_hi: hi });
                rq_stk.push(0); rf_stk.push(false);
            },
            0x6A, 0x6B, 0x6C => {
                guard stk.len >= 2 && rq_stk.len >= 2 && rf_stk.len >= 2 else { return ConstExprInfo { .. }, false; }
                let b = stk[stk.len - 1];
                let a = stk[stk.len - 2];
                guard a.kind == ValType.I32 && b.kind == ValType.I32 else { return ConstExprInfo { .. }, false; }
                let au = a.bits as! u32;
                let bu = b.bits as! u32;
                let r: u32 = if op == 0x6A { au + bu } else if op == 0x6B { au - bu } else { au * bu };
                stk.resize(stk.len - 2); rq_stk.resize(rq_stk.len - 2); rf_stk.resize(rf_stk.len - 2);
                stk.push(val_u32(r)); rq_stk.push(0); rf_stk.push(false);
            },
            0x7C, 0x7D, 0x7E => {
                guard stk.len >= 2 && rq_stk.len >= 2 && rf_stk.len >= 2 else { return ConstExprInfo { .. }, false; }
                let b = stk[stk.len - 1];
                let a = stk[stk.len - 2];
                guard a.kind == ValType.I64 && b.kind == ValType.I64 else { return ConstExprInfo { .. }, false; }
                let r: u64 = if op == 0x7C { a.bits + b.bits } else if op == 0x7D { a.bits - b.bits } else { a.bits * b.bits };
                stk.resize(stk.len - 2); rq_stk.resize(rq_stk.len - 2); rf_stk.resize(rf_stk.len - 2);
                stk.push(val_u64(r)); rq_stk.push(0); rf_stk.push(false);
            },
            _ => { return ConstExprInfo { .. }, false; },
        }
    }
    return ConstExprInfo { .. }, false;
}

// Evaluates a previously validated extended constant expression slice at instantiation time.
fn eval_const_expr_runtime(
    expr:       const u8[:],
    globals:    const u64[:],
    globals_hi: const u64[:],
    global_map: const u32[:],
) -> u64, u64, bool {
    var stk_lo: u64[..64] = [];
    var stk_hi: u64[..64] = [];
    var cursor: i64       = 0;
    while cursor >= 0 && cursor < expr.len {
        let op = expr[cursor];
        cursor += 1;
        if op == 0x0B {
            guard stk_lo.len == 1 && stk_hi.len == 1 else { return 0, 0, false; }
            return stk_lo[0], stk_hi[0], true;
        }
        match op {
            0x41 => {
                let v, ok_v = decode_i32_leb(expr, cursor);
                guard ok_v && stk_lo.len < stk_lo.cap else { return 0, 0, false; }
                stk_lo.push(v as! u32);
                stk_hi.push(0);
            },
            0x42 => {
                let v, ok_v = decode_i64_leb(expr, cursor);
                guard ok_v && stk_lo.len < stk_lo.cap else { return 0, 0, false; }
                stk_lo.push(v as! u64);
                stk_hi.push(0);
            },
            0x43 => {
                let p = cursor;
                guard p >= 0 && p <= expr.len - 4 && stk_lo.len < stk_lo.cap else { return 0, 0, false; }
                stk_lo.push(read_le_u32(expr, p));
                stk_hi.push(0);
                cursor = p + 4;
            },
            0x44 => {
                let p = cursor;
                guard p >= 0 && p <= expr.len - 8 && stk_lo.len < stk_lo.cap else { return 0, 0, false; }
                stk_lo.push(read_le_u64(expr, p));
                stk_hi.push(0);
                cursor = p + 8;
            },
            0x23 => {
                let g, ok_g = decode_u32_leb(expr, cursor);
                guard ok_g && stk_lo.len < stk_lo.cap else { return 0, 0, false; }
                let g_i: i64 = g;
                let gi: i64 = if global_map.len > 0 && g_i >= 0 && g_i < global_map.len {
                    global_map[g_i]
                } else {
                    g_i
                };
                guard gi >= 0 && gi < globals.len else { return 0, 0, false; }
                stk_lo.push(globals[gi]);
                stk_hi.push(if gi < globals_hi.len { globals_hi[gi] } else { 0 });
            },
            0x6A, 0x6B, 0x6C => {
                guard stk_lo.len >= 2 && stk_hi.len >= 2 else { return 0, 0, false; }
                let bu = stk_lo[stk_lo.len - 1] as! u32;
                let au = stk_lo[stk_lo.len - 2] as! u32;
                let r: u32 = if op == 0x6A { au + bu } else if op == 0x6B { au - bu } else { au * bu };
                stk_lo.resize(stk_lo.len - 2);
                stk_hi.resize(stk_hi.len - 2);
                stk_lo.push(r);
                stk_hi.push(0);
            },
            0x7C, 0x7D, 0x7E => {
                guard stk_lo.len >= 2 && stk_hi.len >= 2 else { return 0, 0, false; }
                let b = stk_lo[stk_lo.len - 1];
                let a = stk_lo[stk_lo.len - 2];
                let r: u64 = if op == 0x7C { a + b } else if op == 0x7D { a - b } else { a * b };
                stk_lo.resize(stk_lo.len - 2);
                stk_hi.resize(stk_hi.len - 2);
                stk_lo.push(r);
                stk_hi.push(0);
            },
            _ => { return 0, 0, false; },
        }
    }
    return 0, 0, false;
}

// Evaluates a simple single-instruction constant expression (kept for unit tests).
fn evaluate_constant_expr(data: const u8[:], cursor: i64&) -> Val, i32, bool {
    let empty_g: GlobalItem[..1] = [];
    let info, ok = evaluate_constant_expr_ext(data, cursor, empty_g[..], 0);
    return info.val, info.global_idx, ok;
}

fn validate_offset_expr(mod: const Module&, info: const ConstExprInfo&, expect_vt: ValType) -> bool {
    if info.global_idx >= 0 {
        let gi: i64 = info.global_idx;
        guard gi >= 0 && gi < mod.globals.len else { return false; }
        return mod.globals[gi].is_import && !mod.globals[gi].global_type.is_mut
            && mod.globals[gi].global_type.val_type == expect_vt;
    }
    return info.val.kind == expect_vt;
}

fn read_wasm_name(data: const u8[:], cursor: i64&) -> const u8[:], WasmError {
    let nlen, ok_l = decode_u32_leb(data, cursor);
    let p = cursor;
    let n = nlen as i64;
    let end = p + n;
    guard ok_l && p >= 0 && n >= 0 && p <= end && end <= data.len else { return "", WasmError.UnexpectedEof; }
    let s = data[p..end];
    cursor = end;
    guard validate_utf8(s) else { return "", WasmError.InvalidUtf8; }
    return s, WasmError.Ok;
}
