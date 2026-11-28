// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Resizable root-struct representation of a parsed & validated WebAssembly module.
// Binary section decoders live in `wasm/decode.goose`.
namespace gosling;

import std;
import .types;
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

// Looks up export by exact UTF-8 name.
fn find_export(mod: const Module&, name: const u8[:]) -> ExportItem, bool {
    let h = hash_export_name(name);
    for &e in mod.exports {
        if e.name_hash == h && e.name[..] == name {
            return e, true;
        }
    }
    return ExportItem { .. }, false;
}
