// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Multi-module WebAssembly linker (`Linker`) operating over caller-owned `(Module, Instance, JitModule)`.
// Merges validated modules into a unified store with zero-copy cross-module memories, tables,
// mutable globals, and direct native calls across both Interp and JIT.
// Conforms to W3C WebAssembly Core Specification Section 4.5 (Modules & Linking).
namespace gosling;

import std;
import .types;
import .opcodes;
import .ir;
import .memory;
import .table;
import .stack;
import .module;
import .state;
import .interp_cold;
import .exec;
import .jit;

struct LinkedExport {
    mod_name:    u8[..128]    = [],
    field_name:  u8[..128]    = [],
    field_hash:  u32          = 0,
    kind:        ExternalKind = ExternalKind.Function,
    store_index: u32          = 0,
    valid:       bool         = true,
}

struct LinkedModMeta {
    name:         u8[..128] = [],
    export_start: u32       = 0,
    export_len:   u32       = 0,
    valid:        bool      = false,
}

// Caller-owned multi-module linker table managing export registries, module names,
// and incremental JIT invalidation over a unified `(Module, Instance, JitModule)` store.
root struct Linker {
    limits:       SandboxLimits      = SandboxLimits { .. },
    jit_dirty:    bool               = true,
    const64_used: i64                = 0,
    mods:         LinkedModMeta[>..] = [],
    mod_exports:  LinkedExport[>..]  = [],
    reg_exports:  LinkedExport[>..]  = [],
}

fn linker_push_const64(linker: Linker&, mod: Module&, val: u64) -> u32 {
    let idx = linker.const64_used;
    if idx >= 0 && idx < mod.const64.len {
        mod.const64[idx] = val;
    } else {
        mod.const64.push(val);
    }
    linker.const64_used = idx + 1;
    if mod.const64.len < 256 {
        mod.const64.resize(256, 0);
    }
    return idx as! u32;
}

fn linker_add_type(mod: Module&, params: const ValType[:], results: const ValType[:]) -> u32 {
    let ps = mod.type_vals.len as! u32;
    for vt in params {
        mod.type_vals.push(vt);
        mod.type_quals.push(0);
    }
    let rs = mod.type_vals.len as! u32;
    for vt in results {
        mod.type_vals.push(vt);
        mod.type_quals.push(0);
    }
    let ti = mod.types.len as! u32;
    mod.types.push(FuncType {
        param_start:  ps,
        param_len:    params.len as! u16,
        result_start: rs,
        result_len:   results.len as! u16,
    });
    return ti;
}

fn linker_push_reg_export(
    linker:      Linker&,
    mod_name:    const u8[:],
    field_name:  const u8[:],
    kind:        ExternalKind,
    store_index: u32,
) -> bool {
    var entry = LinkedExport {
        field_hash:  hash_export_name(field_name),
        kind:        kind,
        store_index: store_index,
        valid:       true,
        ..
    };
    guard mod_name.len <= entry.mod_name.cap && field_name.len <= entry.field_name.cap else { return false; }
    entry.mod_name.append(mod_name);
    entry.field_name.append(field_name);
    linker.reg_exports.push(entry);
    return true;
}

// Registers a host function import into the store. Must be called before instantiating Wasm modules.
fn linker_register_host_func(
    linker:     Linker&,
    mod:        Module&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    params:     const ValType[:],
    results:    const ValType[:],
) -> u32, bool {
    guard mod.funcs.len == 0 else { return 0, false; }
    let ti = linker_add_type(mod, params, results);
    var imp = ImportItem { kind: ExternalKind.Function, type_idx: ti, .. };
    guard mod_name.len <= imp.module_name.cap && field_name.len <= imp.field_name.cap else { return 0, false; }
    imp.module_name.append(mod_name);
    imp.field_name.append(field_name);
    let idx = mod.import_func_count;
    mod.import_funcs.push(imp);
    mod.import_func_count += 1;
    guard linker_push_reg_export(linker, mod_name, field_name, ExternalKind.Function, idx) else { return 0, false; }
    return idx, true;
}

// Registers a host global export into the store.
fn linker_register_host_global(
    linker:     Linker&,
    mod:        Module&,
    inst:       Instance&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    val:        Val,
    is_mut:     bool,
) -> u32, bool {
    let idx = mod.globals.len as! u32;
    let gt = GlobalType { val_type: val.kind, is_mut: is_mut };
    mod.globals.push(GlobalItem { global_type: gt, init_val: val, is_import: false, .. });
    inst.globals.push(val.bits);
    inst.globals_hi.push(val.bits_hi);
    if val.kind == ValType.V128 { mod.uses_v128 = true; }
    guard linker_push_reg_export(linker, mod_name, field_name, ExternalKind.Global, idx) else { return 0, false; }
    return idx, true;
}

// Registers a host table export into the store.
fn linker_register_host_table(
    linker:     Linker&,
    mod:        Module&,
    inst:       Instance&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    elem_type:  ValType,
    limits:     Limits,
) -> u32, bool {
    let idx = mod.tables.len as! u32;
    guard idx < 256 else { return 0, false; }
    var lim = limits;
    if !lim.is_mem64 {
        if lim.min64 == 0 && lim.min > 0 { lim.min64 = lim.min; }
        if lim.max64 == 0 && lim.max > 0 { lim.max64 = lim.max; }
    }
    guard inst_init_table(
        inst, idx, elem_type, lim.min, lim.max, lim.has_max, linker.limits.max_table_elements,
    ) else {
        return 0, false;
    }
    mod.tables.push(TableType { elem_type: elem_type, limits: lim });
    guard linker_push_reg_export(linker, mod_name, field_name, ExternalKind.Table, idx) else { return 0, false; }
    return idx, true;
}

// Registers a host linear memory export into the store.
fn linker_register_host_memory(
    linker:     Linker&,
    mod:        Module&,
    inst:       Instance&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    limits:     Limits,
) -> u32, bool {
    let idx = mod.memories.len as! u32;
    guard idx < 16 else { return 0, false; }
    var lim = limits;
    if !lim.is_mem64 {
        if lim.min64 == 0 && lim.min > 0 { lim.min64 = lim.min; }
        if lim.max64 == 0 && lim.max > 0 { lim.max64 = lim.max; }
    }
    guard inst_init_memory(
        inst, idx, lim.min, lim.max, lim.has_max, linker.limits.max_memory_pages, lim.is_shared,
    ) else {
        return 0, false;
    }
    mod.memories.push(MemoryType { limits: lim });
    guard linker_push_reg_export(linker, mod_name, field_name, ExternalKind.Memory, idx) else { return 0, false; }
    return idx, true;
}

// Registers a host exception tag export into the store (Wasm 3.0 Exception Handling).
fn linker_register_host_tag(
    linker:     Linker&,
    mod:        Module&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    params:     const ValType[:],
) -> u32, bool {
    let empty_vt: ValType[..1] = [];
    let ti = linker_add_type(mod, params, empty_vt[..]);
    let idx = mod.tags.len as! u32;
    mod.tags.push(TagItem { type_idx: ti, is_import: false });
    guard linker_push_reg_export(linker, mod_name, field_name, ExternalKind.Tag, idx) else { return 0, false; }
    return idx, true;
}

// Resets a multi-module store `(linker, mod, inst, jit)` under `limits`.
// When `with_spectest` is true, pre-registers the standard W3C `spectest` host module.
fn linker_init(
    linker:        Linker&,
    mod:           Module&,
    inst:          Instance&,
    jit:           JitModule&,
    limits:        SandboxLimits = SandboxLimits { .. },
    with_spectest: bool          = false,
) {
    jit_free(jit);
    reset_module(mod);
    linker.limits = limits;
    mod.limits = limits;
    mod.validated = true;
    linker.jit_dirty = true;
    linker.const64_used = 0;

    inst.limits = limits;
    inst.fuel_enabled = limits.enable_fuel;
    inst.fuel_remaining = limits.initial_fuel;
    inst.vs.top = 0;
    inst.vs.max_cap = max(limits.max_value_stack, 1);
    inst.wasi.exit_code = 0;
    inst.wasi.has_exited = false;
    if inst.wasi.captured_stdout.len > 0 { inst.wasi.captured_stdout.clear(); }
    if inst.wasi.captured_stderr.len > 0 { inst.wasi.captured_stderr.clear(); }
    for mi in 4 { let _ = inst_init_memory(inst, mi as! u32, 0, 0, false, limits.max_memory_pages); }
    for ti in 4 { let _ = inst_init_table(inst, ti as! u32, ValType.FuncRef, 0, 0, false, limits.max_table_elements); }
    if inst.ext_mems.len > 0 { inst.ext_mems.clear(); }
    if inst.ext_mem_bytes.len > 0 { inst.ext_mem_bytes.clear(); }
    if inst.ext_tbls.len > 0 { inst.ext_tbls.clear(); }
    if inst.ext_tbl_elems.len > 0 { inst.ext_tbl_elems.clear(); }
    if inst.exn_objs.len > 0 { inst.exn_objs.clear(); }
    if inst.exn_vals.len > 0 { inst.exn_vals.clear(); }
    if inst.exn_vals_hi.len > 0 { inst.exn_vals_hi.clear(); }
    if inst.globals.len > 0 { inst.globals.clear(); }
    if inst.globals_hi.len > 0 { inst.globals_hi.clear(); }
    if inst.data_dropped.len > 0 { inst.data_dropped.clear(); }
    if inst.elem_dropped.len > 0 { inst.elem_dropped.clear(); }
    inst.is_instantiated = true;

    if linker.mods.len > 0 { linker.mods.clear(); }
    if linker.mod_exports.len > 0 { linker.mod_exports.clear(); }
    if linker.reg_exports.len > 0 { linker.reg_exports.clear(); }

    if with_spectest {
        let empty_vt:  ValType[..1] = [];
        let p_i32:     ValType[1]   = [ValType.I32];
        let p_i64:     ValType[1]   = [ValType.I64];
        let p_f32:     ValType[1]   = [ValType.F32];
        let p_f64:     ValType[1]   = [ValType.F64];
        let p_i32_f32: ValType[2]   = [ValType.I32, ValType.F32];
        let p_f64_f64: ValType[2]   = [ValType.F64, ValType.F64];
        let _, _ = linker_register_host_func(linker, mod, "spectest", "print", empty_vt[..], empty_vt[..]);
        let _, _ = linker_register_host_func(linker, mod, "spectest", "print_i32", p_i32[..], empty_vt[..]);
        let _, _ = linker_register_host_func(linker, mod, "spectest", "print_i64", p_i64[..], empty_vt[..]);
        let _, _ = linker_register_host_func(linker, mod, "spectest", "print_f32", p_f32[..], empty_vt[..]);
        let _, _ = linker_register_host_func(linker, mod, "spectest", "print_f64", p_f64[..], empty_vt[..]);
        let _, _ = linker_register_host_func(linker, mod, "spectest", "print_i32_f32", p_i32_f32[..], empty_vt[..]);
        let _, _ = linker_register_host_func(linker, mod, "spectest", "print_f64_f64", p_f64_f64[..], empty_vt[..]);
        let _, _ = linker_register_host_global(linker, mod, inst, "spectest", "global_i32", val_i32(666), false);
        let _, _ = linker_register_host_global(linker, mod, inst, "spectest", "global_i64", val_i64(666), false);
        let _, _ = linker_register_host_global(
            linker, mod, inst, "spectest", "global_f32", Val { kind: ValType.F32, bits: 0x4426A666, bits_hi: 0 }, false,
        );
        let _, _ = linker_register_host_global(
            linker, mod, inst, "spectest", "global_f64", Val { kind: ValType.F64, bits: 0x4084D4CCCCCCCCCD, bits_hi: 0 }, false,
        );
        let _, _ = linker_register_host_table(
            linker, mod, inst, "spectest", "table", ValType.FuncRef,
            Limits { min: 10, max: 20, min64: 10, max64: 20, has_max: true, .. },
        );
        let _, _ = linker_register_host_memory(
            linker, mod, inst, "spectest", "memory",
            Limits { min: 1, max: 2, min64: 1, max64: 2, has_max: true, .. },
        );
    }
}

checkfree fn cross_qual_equals(
    a_types: const FuncType[:],
    a_vals:  const ValType[:],
    a_quals: const u32[:],
    a_rq:    u32,
    b_types: const FuncType[:],
    b_vals:  const ValType[:],
    b_quals: const u32[:],
    b_rq:    u32,
) -> bool {
    guard (a_rq & REFQ_NON_NULL) == (b_rq & REFQ_NON_NULL)
        && (a_rq & REFQ_CONCRETE) == (b_rq & REFQ_CONCRETE)
    else {
        return false;
    }
    if (a_rq & REFQ_CONCRETE) == 0 { return true; }
    let ai: i64 = a_rq & REFQ_IDX_MASK;
    let bi: i64 = b_rq & REFQ_IDX_MASK;
    return types_iso_equal(a_types, a_vals, a_quals, ai, b_types, b_vals, b_quals, bi, false, 0);
}

fn linker_lookup_reg(linker: const Linker&, mod_name: const u8[:], field_name: const u8[:]) -> LinkedExport, bool {
    let fh = hash_export_name(field_name);
    var i = linker.reg_exports.len - 1;
    while i >= 0 {
        let e = linker.reg_exports[i];
        if e.valid && e.field_hash == fh && e.mod_name[..] == mod_name && e.field_name[..] == field_name {
            return e, true;
        }
        i -= 1;
    }
    return LinkedExport { .. }, false;
}

fn linker_find_module(linker: const Linker&, name: const u8[:]) -> i64 {
    var i = linker.mods.len - 1;
    while i >= 0 {
        let m = linker.mods[i];
        if m.valid && m.name[..] == name { return i; }
        i -= 1;
    }
    return -1;
}

fn linker_find_mod_export(linker: const Linker&, mod_slot: i64, field: const u8[:]) -> LinkedExport, bool {
    guard mod_slot >= 0 && mod_slot < linker.mods.len else { return LinkedExport { .. }, false; }
    let m = linker.mods[mod_slot];
    guard m.valid else { return LinkedExport { .. }, false; }
    let s: i64 = m.export_start;
    let e = s + m.export_len;
    guard s >= 0 && s <= e && e <= linker.mod_exports.len else { return LinkedExport { .. }, false; }
    let fh = hash_export_name(field);
    for &ex in linker.mod_exports[s..e] {
        if ex.field_hash == fh && ex.field_name[..] == field {
            return ex, true;
        }
    }
    return LinkedExport { .. }, false;
}

// Publishes all exports of `mod_slot` under `reg_name`, shadowing any prior registration of `reg_name`.
fn linker_register(linker: Linker&, mod_slot: i64, reg_name: const u8[:]) -> bool {
    guard mod_slot >= 0 && mod_slot < linker.mods.len else { return false; }
    let m = linker.mods[mod_slot];
    guard m.valid else { return false; }
    for &re in linker.reg_exports {
        if re.valid && re.mod_name[..] == reg_name {
            re.valid = false;
        }
    }
    let s: i64 = m.export_start;
    let e = s + m.export_len;
    guard s >= 0 && s <= e && e <= linker.mod_exports.len else { return false; }
    for i in s..e {
        let ex = linker.mod_exports[i];
        guard linker_push_reg_export(linker, reg_name, ex.field_name[..], ex.kind, ex.store_index) else { return false; }
    }
    return true;
}

fn linker_resolve_imports(
    linker:     const Linker&,
    mod:        const Module&,
    inst:       const Instance&,
    src:        const Module&,
    func_map:   u32[>..]&,
    tbl_map:    u32[>..]&,
    mem_map:    u32[>..]&,
    global_map: u32[>..]&,
    tag_map:    u32[>..]&,
) -> TrapCode {
    let host_cnt = mod.import_func_count;
    for &imp in src.imports {
        let found, ok_f = linker_lookup_reg(linker, imp.module_name[..], imp.field_name[..]);
        guard ok_f else { return TrapCode.UnknownImport; }
        guard found.kind == imp.kind else { return TrapCode.IncompatibleImportType; }
        match imp.kind {
            Function => {
                let raw_f = found.store_index;
                let exp_ti: i64 = if raw_f < host_cnt {
                    let hi: i64 = raw_f;
                    guard hi >= 0 && hi < mod.import_funcs.len else { return TrapCode.IncompatibleImportType; }
                    mod.import_funcs[hi].type_idx
                } else {
                    let fi: i64 = raw_f - host_cnt;
                    guard fi >= 0 && fi < mod.funcs.len else { return TrapCode.IncompatibleImportType; }
                    mod.funcs[fi].type_idx
                };
                let src_ti: i64 = imp.type_idx;
                guard src_ti >= 0 && src_ti < src.types.len && exp_ti >= 0 && exp_ti < mod.types.len else {
                    return TrapCode.IncompatibleImportType;
                }
                guard type_is_subtype_cross(
                    mod.types[..], mod.type_vals[..], mod.type_quals[..], exp_ti,
                    src.types[..], src.type_vals[..], src.type_quals[..], src_ti,
                    false,
                ) else {
                    return TrapCode.IncompatibleImportType;
                }
                func_map.push(raw_f);
            },
            Table => {
                let ti: i64 = found.store_index;
                guard ti >= 0 && ti < mod.tables.len else { return TrapCode.IncompatibleImportType; }
                let exp_tt = mod.tables[ti];
                guard exp_tt.elem_type == imp.elem_type && exp_tt.limits.is_mem64 == imp.limits.is_mem64 else {
                    return TrapCode.IncompatibleImportType;
                }
                guard cross_qual_equals(
                    src.types[..], src.type_vals[..], src.type_quals[..], imp.ref_qual,
                    mod.types[..], mod.type_vals[..], mod.type_quals[..], exp_tt.ref_qual,
                ) else {
                    return TrapCode.IncompatibleImportType;
                }
                let cur_sz: u64 = inst_table_size(inst, found.store_index);
                guard cur_sz >= imp.limits.min64 else { return TrapCode.IncompatibleImportType; }
                if imp.limits.has_max {
                    guard exp_tt.limits.has_max && exp_tt.limits.max64 <= imp.limits.max64 else {
                        return TrapCode.IncompatibleImportType;
                    }
                }
                tbl_map.push(found.store_index);
            },
            Memory => {
                let mi: i64 = found.store_index;
                guard mi >= 0 && mi < mod.memories.len else { return TrapCode.IncompatibleImportType; }
                let exp_mt = mod.memories[mi];
                guard exp_mt.limits.is_mem64 == imp.limits.is_mem64
                    && exp_mt.limits.is_shared == imp.limits.is_shared
                else {
                    return TrapCode.IncompatibleImportType;
                }
                let cur_pg: u64 = inst_memory_size(inst, found.store_index);
                guard cur_pg >= imp.limits.min64 else { return TrapCode.IncompatibleImportType; }
                if imp.limits.has_max {
                    guard exp_mt.limits.has_max && exp_mt.limits.max64 <= imp.limits.max64 else {
                        return TrapCode.IncompatibleImportType;
                    }
                }
                mem_map.push(found.store_index);
            },
            Global => {
                let gi: i64 = found.store_index;
                guard gi >= 0 && gi < mod.globals.len else { return TrapCode.IncompatibleImportType; }
                let exp_gt = mod.globals[gi].global_type;
                guard exp_gt.val_type == imp.global_type.val_type && exp_gt.is_mut == imp.global_type.is_mut else {
                    return TrapCode.IncompatibleImportType;
                }
                if is_ref_type(exp_gt.val_type) {
                    if exp_gt.is_mut {
                        guard cross_qual_equals(
                            src.types[..], src.type_vals[..], src.type_quals[..], imp.global_type.ref_qual,
                            mod.types[..], mod.type_vals[..], mod.type_quals[..], exp_gt.ref_qual,
                        ) else {
                            return TrapCode.IncompatibleImportType;
                        }
                    } else {
                        let ir = imp.global_type.ref_qual;
                        let er = exp_gt.ref_qual;
                        if (ir & REFQ_NON_NULL) != 0 && (er & REFQ_NON_NULL) == 0 {
                            return TrapCode.IncompatibleImportType;
                        }
                        if (ir & REFQ_CONCRETE) != 0 {
                            guard (er & REFQ_CONCRETE) != 0
                                && type_is_subtype_cross(
                                    mod.types[..], mod.type_vals[..], mod.type_quals[..], er & REFQ_IDX_MASK,
                                    src.types[..], src.type_vals[..], src.type_quals[..], ir & REFQ_IDX_MASK,
                                    false,
                                )
                            else {
                                return TrapCode.IncompatibleImportType;
                            }
                        }
                    }
                }
                global_map.push(found.store_index);
            },
            Tag => {
                let tgi: i64 = found.store_index;
                guard tgi >= 0 && tgi < mod.tags.len else { return TrapCode.IncompatibleImportType; }
                let exp_ti: i64 = mod.tags[tgi].type_idx;
                let src_ti: i64 = imp.type_idx;
                guard src_ti >= 0 && src_ti < src.types.len && exp_ti >= 0 && exp_ti < mod.types.len else {
                    return TrapCode.IncompatibleImportType;
                }
                guard types_iso_equal(
                    src.types[..], src.type_vals[..], src.type_quals[..], src_ti,
                    mod.types[..], mod.type_vals[..], mod.type_quals[..], exp_ti,
                    false, 0,
                ) else {
                    return TrapCode.IncompatibleImportType;
                }
                tag_map.push(found.store_index);
            },
        }
    }
    return TrapCode.None;
}

inline fn map_u32(tbl: const u32[:], idx: u32) -> u32 {
    let i: i64 = idx;
    guard i >= 0 && i < tbl.len else { return idx; }
    return tbl[i];
}

inline fn mem0_load_kind(op: IrOp) -> u8, bool {
    match op {
        I32Load => { return 0, true; },
        I64Load => { return 1, true; },
        F32Load => { return 2, true; },
        F64Load => { return 3, true; },
        I32Load8S => { return 4, true; },
        I32Load8U => { return 5, true; },
        I32Load16S => { return 6, true; },
        I32Load16U => { return 7, true; },
        I64Load8S => { return 8, true; },
        I64Load8U => { return 9, true; },
        I64Load16S => { return 10, true; },
        I64Load16U => { return 11, true; },
        I64Load32S => { return 12, true; },
        I64Load32U => { return 13, true; },
        _ => { return 0, false; },
    }
}

inline fn mem0_store_kind(op: IrOp) -> u8, bool {
    match op {
        I32Store => { return 0, true; },
        I64Store => { return 1, true; },
        I32Store8 => { return 4, true; },
        I32Store16 => { return 5, true; },
        I64Store8 => { return 6, true; },
        I64Store16 => { return 7, true; },
        I64Store32 => { return 8, true; },
        _ => { return 0, false; },
    }
}

fn remap_bulk_imm(
    imm:           u32,
    mem_map:       const u32[:],
    tbl_map:       const u32[:],
    data_seg_base: u32,
    elem_seg_base: u32,
) -> u32 {
    let sub = imm >> 24;
    return match sub {
        OP_FC_MEMORY_INIT => {
            let sm = map_u32(mem_map, (imm >> 20) & 0xF);
            let sd = (imm & 0x000FFFFF) + data_seg_base;
            (sub << 24) | ((sm & 0xF) << 20) | (sd & 0x000FFFFF)
        },
        OP_FC_DATA_DROP => (sub << 24) | (((imm & 0x00FFFFFF) + data_seg_base) & 0x00FFFFFF),
        OP_FC_MEMORY_COPY => {
            let dm = map_u32(mem_map, (imm >> 4) & 0xF);
            let sm = map_u32(mem_map, imm & 0xF);
            (sub << 24) | ((dm & 0xF) << 4) | (sm & 0xF)
        },
        OP_FC_MEMORY_FILL => (sub << 24) | (map_u32(mem_map, imm & 0xF) & 0xF),
        OP_FC_TABLE_INIT => {
            let dt = map_u32(tbl_map, (imm >> 16) & 0xFF);
            let se = (imm & 0xFFFF) + elem_seg_base;
            (sub << 24) | ((dt & 0xFF) << 16) | (se & 0xFFFF)
        },
        OP_FC_ELEM_DROP => (sub << 24) | (((imm & 0x00FFFFFF) + elem_seg_base) & 0x00FFFFFF),
        OP_FC_TABLE_COPY => {
            let dt = map_u32(tbl_map, (imm >> 8) & 0xFF);
            let st = map_u32(tbl_map, imm & 0xFF);
            (sub << 24) | ((dt & 0xFF) << 8) | (st & 0xFF)
        },
        OP_FC_TABLE_GROW, OP_FC_TABLE_SIZE, OP_FC_TABLE_FILL =>
            (sub << 24) | (map_u32(tbl_map, imm & 0x00FFFFFF) & 0x00FFFFFF),
        _ => imm,
    };
}

fn remap_ir_instr(
    linker:        Linker&,
    mod:           Module&,
    src_imp_funcs: u32,
    caller_ext:    bool,
    ins_in:        IrInstr,
    func_map:      const u32[:],
    tbl_map:       const u32[:],
    mem_map:       const u32[:],
    global_map:    const u32[:],
    type_map:      const u32[:],
    tag_map:       const u32[:],
    ir_base:       u32,
    const64_base:  u32,
    br_table_base: u32,
    data_seg_base: u32,
    elem_seg_base: u32,
) -> IrInstr {
    var ins = ins_in;
    let lk, is_ml = mem0_load_kind(ins.op);
    if is_ml {
        let dst_m = map_u32(mem_map, 0);
        if dst_m != 0 {
            return IrInstr {
                op: IrOp.MemLoadIdx, r0: ins.r0, r1: ins.r1, r2: (((dst_m & 0xF) << 4) | lk) as! u8, imm: ins.imm,
            };
        }
        return ins;
    }
    let sk, is_ms = mem0_store_kind(ins.op);
    if is_ms {
        let dst_m = map_u32(mem_map, 0);
        if dst_m != 0 {
            return IrInstr {
                op: IrOp.MemStoreIdx, r0: (((dst_m & 0xF) << 4) | sk) as! u8, r1: ins.r1, r2: ins.r2, imm: ins.imm,
            };
        }
        return ins;
    }

    match ins.op {
        Br, BrIf, BrIfZero,
        BrIfI32Eq, BrIfI32Ne, BrIfI32LtS, BrIfI32LtU, BrIfI32GtS, BrIfI32GtU,
        BrIfI32LeS, BrIfI32LeU, BrIfI32GeS, BrIfI32GeU,
        BrIfI32EqImm, BrIfI32NeImm, BrIfI32LtSImm, BrIfI32LtUImm, BrIfI32GtSImm,
        BrIfI32GtUImm, BrIfI32LeSImm, BrIfI32LeUImm, BrIfI32GeSImm, BrIfI32GeUImm,
        BrIfF64Lt, BrIfF64Gt, BrIfF64Le, BrIfF64Ge,
        BrIfNotF64Lt, BrIfNotF64Gt, BrIfNotF64Le, BrIfNotF64Ge,
        BrIfF64LtConst, BrIfF64GtConst, BrIfF64LeConst, BrIfF64GeConst,
        BrIfNotF64LtConst, BrIfNotF64GtConst, BrIfNotF64LeConst, BrIfNotF64GeConst,
        F64AddBrIfGtConst,
        I32AddBrIfLeS, I32AddBrIfLtS, I32AddBrIfLeU, I32AddBrIfLtU, I32AddBrIfNe,
        I32IncBrIfLtS, I32IncBrIfLeS, I32IncBrIfLtU, I32IncBrIfLeU, I32IncBrIfNe,
        I32AddImmBrIfNe, I32DecBrIf => {
            ins.imm += ir_base;
        },
        BrTable => { ins.imm += br_table_base; },
        CallImport => {
            let dst_raw = map_u32(func_map, ins.imm);
            let hcnt = mod.import_func_count;
            if dst_raw < hcnt {
                ins.imm = dst_raw;
            } else {
                let ci = dst_raw - hcnt;
                let callee_ext = ci < mod.funcs.len && mod.funcs[ci as i64].ext_locals;
                ins.op = if caller_ext || callee_ext { IrOp.CallExt } else { IrOp.CallInternal };
                ins.imm = ci;
            }
        },
        CallInternal, CallExt => {
            let dst_raw = map_u32(func_map, src_imp_funcs + ins.imm);
            let hcnt = mod.import_func_count;
            if dst_raw >= hcnt {
                let ci = dst_raw - hcnt;
                let callee_ext = ci < mod.funcs.len && mod.funcs[ci as i64].ext_locals;
                ins.op = if caller_ext || callee_ext { IrOp.CallExt } else { IrOp.CallInternal };
                ins.imm = ci;
            }
        },
        ReturnCall => { ins.imm = map_u32(func_map, ins.imm); },
        CallIndirect, ReturnCallIndirect => {
            let dt = map_u32(tbl_map, ins.imm >> 24);
            let ty = map_u32(type_map, ins.imm & 0x00FFFFFF);
            ins.imm = (dt << 24) | (ty & 0x00FFFFFF);
        },
        CallRef, ReturnCallRef => { ins.imm = map_u32(type_map, ins.imm); },
        Throw => { ins.imm = map_u32(tag_map, ins.imm); },
        RefFunc => { ins.imm = map_u32(func_map, ins.imm); },
        GlobalGet, GlobalSet, GlobalGetV128, GlobalSetV128 => { ins.imm = map_u32(global_map, ins.imm); },
        TableGet, TableSet => { ins.imm = map_u32(tbl_map, ins.imm); },
        MemorySize => {
            let dm = map_u32(mem_map, 0);
            if dm != 0 { ins.op = IrOp.MemorySizeIdx; ins.imm = dm; }
        },
        MemoryGrow => {
            let dm = map_u32(mem_map, 0);
            if dm != 0 { ins.op = IrOp.MemoryGrowIdx; ins.imm = dm; }
        },
        MemorySizeIdx, MemoryGrowIdx, MemoryGrow64 => { ins.imm = map_u32(mem_map, ins.imm); },
        MemLoadIdx => {
            let dm = map_u32(mem_map, ins.r2 >> 4);
            ins.r2 = (((dm & 0xF) << 4) | (ins.r2 & 0x0F)) as! u8;
        },
        MemStoreIdx => {
            let dm = map_u32(mem_map, ins.r0 >> 4);
            ins.r0 = (((dm & 0xF) << 4) | (ins.r0 & 0x0F)) as! u8;
        },
        MemLoad64 => {
            let dm = map_u32(mem_map, ins.r2 >> 4);
            ins.r2 = (((dm & 0xF) << 4) | (ins.r2 & 0x0F)) as! u8;
            ins.imm += const64_base;
        },
        MemStore64 => {
            let dm = map_u32(mem_map, ins.r0 >> 4);
            ins.r0 = (((dm & 0xF) << 4) | (ins.r0 & 0x0F)) as! u8;
            ins.imm += const64_base;
        },
        BulkOp => { ins.imm = remap_bulk_imm(ins.imm, mem_map, tbl_map, data_seg_base, elem_seg_base); },
        AtomicOp => {
            let sub = ins.imm >> 24;
            if sub != OP_FE_ATOMIC_FENCE {
                let dm = map_u32(mem_map, (ins.imm >> 20) & 0xF);
                let cidx = (ins.imm & 0x000FFFFF) + const64_base;
                ins.imm = (sub << 24) | ((dm & 0xF) << 20) | (cidx & 0x000FFFFF);
            }
        },
        Const64, I64MulConst, F64AddConst, F64SubConst, F64MulConst, F64CmpConst, V128Const, SimdShuffle => {
            ins.imm += const64_base;
        },
        SimdMem => {
            let ci = ins.imm + const64_base;
            ins.imm = ci;
            if ci < mod.const64.len {
                let meta = mod.const64[ci as i64];
                let sm = ((meta >> 40) & 0xFF) as! u32;
                let dm = map_u32(mem_map, sm);
                if dm != sm {
                    let nmeta = (meta & (~((0xFF as u64) << 40))) | (((dm & 0xFF) as u64) << 40);
                    let new_ci = linker_push_const64(linker, mod, nmeta);
                    if (meta >> 63) != 0 && (ci as i64) + 1 < mod.const64.len {
                        let off64 = mod.const64[(ci as i64) + 1];
                        let _ = linker_push_const64(linker, mod, off64);
                    }
                    ins.imm = new_ci;
                }
            }
        },
        _ => {},
    }
    return ins;
}

fn linker_dispatch_host(mod: const Module&, inst: Instance&, imp_idx: u32, args_base: i64) -> TrapCode {
    guard imp_idx < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
    let imp = mod.import_funcs[imp_idx as i64];
    if imp.module_name[..] == "spectest" {
        let nm = imp.field_name[..];
        if nm == "print" || nm == "print_i32" || nm == "print_i64" || nm == "print_f32"
            || nm == "print_f64" || nm == "print_i32_f32" || nm == "print_f64_f64"
        {
            return TrapCode.None;
        }
        return TrapCode.HostTrap;
    }
    return dispatch_import_regs(inst, mod, imp_idx, args_base);
}

fn linker_ensure_jit(linker: Linker&, mod: const Module&, jit: JitModule&) -> bool {
    if !linker.jit_dirty && jit.ready { return true; }
    linker.jit_dirty = false;
    return jit_compile_module(jit, mod);
}

fn linker_drive_exec(
    mod:     const Module&,
    inst:    Instance&,
    jit:     const JitModule&,
    use_jit: bool,
    exec:    ExecState&,
) -> TrapCode {
    while true {
        let ev = if use_jit { jit_step(inst, mod, jit, exec) } else { step(inst, mod, exec) };
        match ev.kind {
            Done => { return TrapCode.None; },
            Trap => { return ev.trap; },
            OutOfFuel => { return TrapCode.OutOfFuel; },
            HostCall => {
                let tr_i = linker_dispatch_host(mod, inst, ev.import_idx, ev.args_base);
                guard tr_i == TrapCode.None else { return tr_i; }
            },
            MemoryGrow => { complete_memory_grow_event(inst, ev); },
        }
    }
    return TrapCode.None;
}

inline fn remap_ref_qual(rq: u32, type_base: u32) -> u32 {
    if (rq & REFQ_CONCRETE) != 0 {
        return (rq & (~REFQ_IDX_MASK)) | (((rq & REFQ_IDX_MASK) + type_base) & REFQ_IDX_MASK);
    }
    return rq;
}

struct LinkerRollbackMark {
    types:    i64 = 0,
    tvals:    i64 = 0,
    tquals:   i64 = 0,
    mems:     i64 = 0,
    tbls:     i64 = 0,
    tags:     i64 = 0,
    globals:  i64 = 0,
    raw:      i64 = 0,
    locals:   i64 = 0,
    c64_used: i64 = 0,
    ir:       i64 = 0,
    bt:       i64 = 0,
    btgt:     i64 = 0,
    exnh:     i64 = 0,
    funcs:    i64 = 0,
    dseg:     i64 = 0,
    eseg:     i64 = 0,
    efn:      i64 = 0,
    ig:       i64 = 0,
    ighi:     i64 = 0,
    emems:    i64 = 0,
    embytes:  i64 = 0,
    etbls:    i64 = 0,
    etelems:  i64 = 0,
    dd:       i64 = 0,
    ed:       i64 = 0,
    exps:     i64 = 0,
}

fn linker_rollback(linker: Linker&, mod: Module&, inst: Instance&, mark: const LinkerRollbackMark&) {
    if mod.types.len > mark.types { mod.types.resize(mark.types, FuncType { .. }); }
    if mod.type_vals.len > mark.tvals { mod.type_vals.resize(mark.tvals, ValType.I32); }
    if mod.type_quals.len > mark.tquals { mod.type_quals.resize(mark.tquals, 0); }
    if mod.memories.len > mark.mems { mod.memories.resize(mark.mems, MemoryType { .. }); }
    if mod.tables.len > mark.tbls { mod.tables.resize(mark.tbls, TableType { .. }); }
    if mod.tags.len > mark.tags { mod.tags.resize(mark.tags, TagItem { .. }); }
    if mod.globals.len > mark.globals { mod.globals.resize(mark.globals, GlobalItem { .. }); }
    if mod.raw_wasm.len > mark.raw { mod.raw_wasm.resize(mark.raw, 0); }
    if mod.local_decls.len > mark.locals { mod.local_decls.resize(mark.locals, LocalDecl { .. }); }
    linker.const64_used = mark.c64_used;
    if mod.ir.len > mark.ir { mod.ir.resize(mark.ir); }
    if mod.br_tables.len > mark.bt { mod.br_tables.resize(mark.bt, BrTableDesc { .. }); }
    if mod.br_targets.len > mark.btgt { mod.br_targets.resize(mark.btgt, 0); }
    if mod.exn_handlers.len > mark.exnh { mod.exn_handlers.resize(mark.exnh, ExnHandler { .. }); }
    if mod.funcs.len > mark.funcs { mod.funcs.resize(mark.funcs, FunctionBody { .. }); }
    if mod.data_segments.len > mark.dseg { mod.data_segments.resize(mark.dseg, DataSegment { .. }); }
    if mod.elem_segments.len > mark.eseg { mod.elem_segments.resize(mark.eseg, ElementSegment { .. }); }
    if mod.elem_funcs.len > mark.efn { mod.elem_funcs.resize(mark.efn, 0); }
    if inst.globals.len > mark.ig { inst.globals.resize(mark.ig, 0); }
    if inst.globals_hi.len > mark.ighi { inst.globals_hi.resize(mark.ighi, 0); }
    if inst.ext_mems.len > mark.emems { inst.ext_mems.resize(mark.emems, ExtMemDesc { .. }); }
    if inst.ext_mem_bytes.len > mark.embytes { inst.ext_mem_bytes.resize(mark.embytes, 0); }
    if inst.ext_tbls.len > mark.etbls { inst.ext_tbls.resize(mark.etbls, ExtTableDesc { .. }); }
    if inst.ext_tbl_elems.len > mark.etelems { inst.ext_tbl_elems.resize(mark.etelems, 0); }
    if mark.mems < 4 {
        for mi in mark.mems..4 {
            let _ = inst_init_memory(inst, mi as! u32, 0, 0, false, linker.limits.max_memory_pages);
        }
    }
    if mark.tbls < 4 {
        for ti in mark.tbls..4 {
            let _ = inst_init_table(
                inst, ti as! u32, ValType.FuncRef, 0, 0, false, linker.limits.max_table_elements,
            );
        }
    }
    if inst.data_dropped.len > mark.dd { inst.data_dropped.resize(mark.dd, false); }
    if inst.elem_dropped.len > mark.ed { inst.elem_dropped.resize(mark.ed, false); }
    if linker.mod_exports.len > mark.exps { linker.mod_exports.resize(mark.exps, LinkedExport { .. }); }
    linker.jit_dirty = true;
}

// Instantiates validated module `src` (parsed with `for_linking = true`) into `(linker, mod, inst, jit)`,
// resolving all imports against `linker.reg_exports`, initializing active segments (Wasm 2.0 order),
// and running the module's `start` function if present. Returns `(mod_slot, TrapCode)`.
fn linker_instantiate(
    linker:    Linker&,
    mod:       Module&,
    inst:      Instance&,
    jit:       JitModule&,
    src:       const Module&,
    inst_name: const u8[:] = "",
    use_jit:   bool        = false,
) -> i64, TrapCode {
    guard src.validated && src.compiled_for_linking else { return -1, TrapCode.InvalidCodeBody; }

    var func_map:   u32[>..] = [];
    var tbl_map:    u32[>..] = [];
    var mem_map:    u32[>..] = [];
    var global_map: u32[>..] = [];
    var type_map:   u32[>..] = [];
    var tag_map:    u32[>..] = [];

    // 1. Resolve and type-check all imports BEFORE mutating store state.
    let tr_imp = linker_resolve_imports(linker, mod, inst, src, func_map, tbl_map, mem_map, global_map, tag_map);
    guard tr_imp == TrapCode.None else { return -1, tr_imp; }

    let new_mems = src.memories.len - src.import_mem_cnt;
    let new_tbls = src.tables.len - src.import_table_cnt;
    guard mod.memories.len + new_mems <= 16 else { return -1, TrapCode.MemoryOutOfBounds; }
    guard mod.tables.len + new_tbls <= 256 else { return -1, TrapCode.TableOutOfBounds; }
    for mi in (src.import_mem_cnt as i64)..src.memories.len {
        guard src.memories[mi].limits.min64 <= linker.limits.max_memory_pages else {
            return -1, TrapCode.MemoryOutOfBounds;
        }
    }
    for ti in (src.import_table_cnt as i64)..src.tables.len {
        guard src.tables[ti].limits.min64 <= linker.limits.max_table_elements else {
            return -1, TrapCode.TableOutOfBounds;
        }
    }

    // 2. Append types, defined memories, defined tables, and function index mappings.
    // Save store lengths so any failure/trap rolls back this module's unexposed store allocations
    // (preserving side effects to pre-existing imported memories/tables/globals per W3C Section 4.5.4).
    let mark = LinkerRollbackMark {
        types:    mod.types.len,
        tvals:    mod.type_vals.len,
        tquals:   mod.type_quals.len,
        mems:     mod.memories.len,
        tbls:     mod.tables.len,
        tags:     mod.tags.len,
        globals:  mod.globals.len,
        raw:      mod.raw_wasm.len,
        locals:   mod.local_decls.len,
        c64_used: linker.const64_used,
        ir:       mod.ir.len,
        bt:       mod.br_tables.len,
        btgt:     mod.br_targets.len,
        exnh:     mod.exn_handlers.len,
        funcs:    mod.funcs.len,
        dseg:     mod.data_segments.len,
        eseg:     mod.elem_segments.len,
        efn:      mod.elem_funcs.len,
        ig:       inst.globals.len,
        ighi:     inst.globals_hi.len,
        emems:    inst.ext_mems.len,
        embytes:  inst.ext_mem_bytes.len,
        etbls:    inst.ext_tbls.len,
        etelems:  inst.ext_tbl_elems.len,
        dd:       inst.data_dropped.len,
        ed:       inst.elem_dropped.len,
        exps:     linker.mod_exports.len,
    };
    var committed = false;
    defer if !committed { linker_rollback(linker, mod, inst, mark); };

    let type_base = mod.types.len as! u32;
    for &ft in src.types {
        let ps = mod.type_vals.len as! u32;
        let s_ps: i64 = ft.param_start;
        let s_pe = s_ps + ft.param_len;
        guard s_ps >= 0 && s_ps <= s_pe && s_pe <= src.type_vals.len && s_pe <= src.type_quals.len else {
            return -1, TrapCode.InvalidTypeIndex;
        }
        for k in s_ps..s_pe {
            mod.type_vals.push(src.type_vals[k]);
            mod.type_quals.push(remap_ref_qual(src.type_quals[k], type_base));
        }
        let rs = mod.type_vals.len as! u32;
        let s_rs: i64 = ft.result_start;
        let s_re = s_rs + ft.result_len;
        guard s_rs >= 0 && s_rs <= s_re && s_re <= src.type_vals.len && s_re <= src.type_quals.len else {
            return -1, TrapCode.InvalidTypeIndex;
        }
        for k in s_rs..s_re {
            mod.type_vals.push(src.type_vals[k]);
            mod.type_quals.push(remap_ref_qual(src.type_quals[k], type_base));
        }
        type_map.push(mod.types.len as! u32);
        let mapped_sup: i32 = if ft.super_idx >= 0 { ft.super_idx + (type_base as! i32) } else { -1 };
        mod.types.push(FuncType {
            param_start:  ps,
            param_len:    ft.param_len,
            result_start: rs,
            result_len:   ft.result_len,
            rec_size:     ft.rec_size,
            rec_pos:      ft.rec_pos,
            super_idx:    mapped_sup,
            is_final:     ft.is_final,
        });
    }

    let im_s: i64 = src.import_mem_cnt;
    let it_s: i64 = src.import_table_cnt;
    guard im_s >= 0 && im_s <= src.memories.len && it_s >= 0 && it_s <= src.tables.len else {
        return -1, TrapCode.InvalidCodeBody;
    }
    for &m in src.memories[im_s..] {
        let dst_mi = mod.memories.len as! u32;
        guard m.limits.min64 <= linker.limits.max_memory_pages && m.limits.min64 < 0xFFFFFFFF else {
            return -1, TrapCode.MemoryOutOfBounds;
        }
        guard inst_init_memory(
            inst, dst_mi, m.limits.min, m.limits.max, m.limits.has_max, linker.limits.max_memory_pages, m.limits.is_shared,
        ) else {
            return -1, TrapCode.MemoryOutOfBounds;
        }
        mod.memories.push(m);
        mem_map.push(dst_mi);
    }

    guard it_s >= 0 && it_s <= src.tables.len else { return -1, TrapCode.InvalidCodeBody; }
    for &t in src.tables[it_s..] {
        let dst_ti = mod.tables.len as! u32;
        guard t.limits.min64 <= linker.limits.max_table_elements && t.limits.min64 < 0xFFFFFFFF else {
            return -1, TrapCode.TableOutOfBounds;
        }
        guard inst_init_table(
            inst, dst_ti, t.elem_type, t.limits.min, t.limits.max, t.limits.has_max, linker.limits.max_table_elements,
        ) else {
            return -1, TrapCode.TableOutOfBounds;
        }
        var mt = t;
        mt.ref_qual = remap_ref_qual(t.ref_qual, type_base);
        mod.tables.push(mt);
        tbl_map.push(dst_ti);
    }

    let store_fn_base = mod.funcs.len as! u32;
    let host_cnt = mod.import_func_count;
    for fi in src.funcs.len {
        func_map.push(host_cnt + store_fn_base + (fi as! u32));
    }

    let itag_s: i64 = src.import_tag_cnt;
    guard itag_s >= 0 && itag_s <= src.tags.len else { return -1, TrapCode.InvalidCodeBody; }
    for &tg in src.tags[itag_s..] {
        let dst_tgi = mod.tags.len as! u32;
        mod.tags.push(TagItem { type_idx: map_u32(type_map[..], tg.type_idx), is_import: false });
        tag_map.push(dst_tgi);
    }

    // 3. Evaluate and append defined globals.
    if src.uses_v128 && !mod.uses_v128 {
        mod.uses_v128 = true;
        if inst.globals_hi.len < inst.globals.len {
            inst.globals_hi.resize(inst.globals.len, 0);
        }
        if inst.v128_hi.len < inst.regs.len {
            inst.v128_hi.resize(inst.regs.len, 0);
        }
    }
    for &g in src.globals {
        if g.is_import { continue; }
        var val_bits: u64 = g.init_val.bits;
        var val_hi:   u64 = g.init_val.bits_hi;
        if g.expr_len > 0 {
            let es: i64 = g.expr_off;
            let ee = es + g.expr_len;
            guard es >= 0 && es <= ee && ee <= src.raw_wasm.len else { return -1, TrapCode.InvalidCodeBody; }
            let lo_e, hi_e, ok_e = eval_const_expr_runtime(
                src.raw_wasm[es..ee], inst.globals[..], inst.globals_hi[..], global_map[..],
            );
            guard ok_e else { return -1, TrapCode.InvalidCodeBody; }
            val_bits = lo_e;
            val_hi = hi_e;
        } else if g.init_global_idx >= 0 {
            let mg = map_u32(global_map[..], g.init_global_idx as! u32) as i64;
            guard mg >= 0 && mg < inst.globals.len else { return -1, TrapCode.InvalidGlobalIndex; }
            val_bits = inst.globals[mg];
            if mg < inst.globals_hi.len { val_hi = inst.globals_hi[mg]; }
        } else if g.global_type.val_type == ValType.FuncRef && val_bits != REF_NULL_BITS {
            val_bits = map_u32(func_map[..], val_bits as! u32);
        }
        let dst_gi = mod.globals.len as! u32;
        global_map.push(dst_gi);
        var mgt = g.global_type;
        mgt.ref_qual = remap_ref_qual(g.global_type.ref_qual, type_base);
        mod.globals.push(GlobalItem {
            global_type:     mgt,
            init_val:        Val { kind: g.global_type.val_type, bits: val_bits, bits_hi: val_hi },
            init_global_idx: -1,
            is_import:       false,
            ..
        });
        inst.globals.push(val_bits);
        inst.globals_hi.push(val_hi);
    }

    // Apply Wasm 3.0 table init expressions on defined tables now that func_map & globals are ready.
    guard it_s >= 0 && it_s <= src.tables.len else { return -1, TrapCode.InvalidCodeBody; }
    for &t, off in src.tables[it_s..] {
        if t.has_init && t.limits.min > 0 {
            let dst_ti = map_u32(tbl_map[..], (it_s + off) as! u32);
            let iv: u32 = if t.init_global_idx >= 0 {
                let mg = map_u32(global_map[..], t.init_global_idx as! u32) as i64;
                guard mg >= 0 && mg < inst.globals.len else { return -1, TrapCode.InvalidGlobalIndex; }
                inst.globals[mg] as! u32
            } else if t.init_is_func {
                map_u32(func_map[..], t.init_val)
            } else {
                t.init_val
            };
            let tr_tf = inst_table_fill(inst, dst_ti, 0, iv, t.limits.min);
            guard tr_tf == TrapCode.None else { return -1, tr_tf; }
        }
    }

    // 4. Merge raw_wasm, local_decls, const64, br_tables, br_targets, segments, funcs, and remapped IR.
    let raw_base = mod.raw_wasm.len as! u32;
    mod.raw_wasm.append(src.raw_wasm[..]);
    let local_base = mod.local_decls.len as! u32;
    for &ld in src.local_decls {
        var mld = ld;
        mld.ref_qual = remap_ref_qual(ld.ref_qual, type_base);
        mod.local_decls.push(mld);
    }

    let const64_base = linker.const64_used as! u32;
    for cv in src.const64 { let _ = linker_push_const64(linker, mod, cv); }

    let ir_base = mod.ir.len as! u32;
    let br_table_base = mod.br_tables.len as! u32;
    let br_target_base = mod.br_targets.len as! u32;
    for &bt in src.br_tables {
        mod.br_tables.push(BrTableDesc {
            start:      bt.start + br_target_base,
            count:      bt.count,
            default_pc: bt.default_pc + br_target_base,
        });
    }
    for t in src.br_targets { mod.br_targets.push(t + ir_base); }

    for &h in src.exn_handlers {
        var nh = h;
        nh.start_pc += ir_base;
        nh.end_pc += ir_base;
        nh.target_pc += ir_base;
        if nh.kind == CATCH_TAG || nh.kind == CATCH_TAG_REF {
            nh.tag_idx = map_u32(tag_map[..], h.tag_idx);
        }
        mod.exn_handlers.push(nh);
    }

    let data_seg_base = mod.data_segments.len as! u32;
    for &ds in src.data_segments {
        var n_ds = ds;
        n_ds.data_off += raw_base;
        if n_ds.expr_len > 0 { n_ds.expr_off += raw_base; }
        if !n_ds.is_passive {
            n_ds.mem_idx = map_u32(mem_map[..], ds.mem_idx);
            if n_ds.offset_global_idx >= 0 {
                n_ds.offset_global_idx = map_u32(global_map[..], ds.offset_global_idx as! u32) as! i32;
            }
        }
        mod.data_segments.push(n_ds);
        inst.data_dropped.push(!n_ds.is_passive);
    }

    let elem_seg_base = mod.elem_segments.len as! u32;
    for &es in src.elem_segments {
        var n_es = es;
        n_es.elem_start = mod.elem_funcs.len as! u32;
        n_es.ref_qual = remap_ref_qual(es.ref_qual, type_base);
        if n_es.expr_len > 0 { n_es.expr_off += raw_base; }
        if !n_es.is_passive && !n_es.is_declarative {
            n_es.table_idx = map_u32(tbl_map[..], es.table_idx);
            if n_es.offset_global_idx >= 0 {
                n_es.offset_global_idx = map_u32(global_map[..], es.offset_global_idx as! u32) as! i32;
            }
        }
        let s0: i64 = es.elem_start;
        let s1 = s0 + es.elem_len;
        guard s0 >= 0 && s0 <= s1 && s1 <= src.elem_funcs.len else { return -1, TrapCode.TableOutOfBounds; }
        for raw in src.elem_funcs[s0..s1] {
            if raw == (REF_NULL_BITS as! u32) {
                mod.elem_funcs.push(REF_NULL_BITS as! u32);
            } else if (raw & ELEM_GLOBAL_FLAG) != 0 {
                let mg = map_u32(global_map[..], raw & 0x7FFFFFFF) as i64;
                guard mg >= 0 && mg < inst.globals.len else { return -1, TrapCode.InvalidGlobalIndex; }
                mod.elem_funcs.push(inst.globals[mg] as! u32);
            } else if es.elem_type == ValType.FuncRef {
                mod.elem_funcs.push(map_u32(func_map[..], raw));
            } else {
                mod.elem_funcs.push(raw);
            }
        }
        mod.elem_segments.push(n_es);
        inst.elem_dropped.push(!n_es.is_passive);
    }

    for &f in src.funcs {
        var nf = f;
        nf.type_idx = map_u32(type_map[..], f.type_idx);
        nf.local_start += local_base;
        nf.code_off += raw_base;
        nf.ir_start += ir_base;
        mod.funcs.push(nf);
    }

    for &f in src.funcs {
        let s0: i64 = f.ir_start;
        let s1 = s0 + f.ir_len;
        guard s0 >= 0 && s0 <= s1 && s1 <= src.ir.len else { return -1, TrapCode.InvalidCodeBody; }
        for &ins in src.ir[s0..s1] {
            let remapped = remap_ir_instr(
                linker, mod, src.import_func_count, f.ext_locals, ins,
                func_map[..], tbl_map[..], mem_map[..], global_map[..], type_map[..], tag_map[..],
                ir_base, const64_base, br_table_base, data_seg_base, elem_seg_base,
            );
            mod.ir.push(remapped);
        }
    }
    linker.jit_dirty = true;

    // 5. Commit store allocations before active elem/data writes and `start` (W3C Section 4.5.4):
    // once active elem writes publish function indices into imported tables, those store functions must stay live
    // even if a later segment or `start` traps. Pre-Step-5 failures (imports, limits, const exprs) still roll back.
    committed = true;

    // Initialize active elem segments first, then active data segments (W3C Wasm 2.0 Section 4.5.4).
    let eb_i: i64 = elem_seg_base;
    guard eb_i >= 0 && eb_i <= mod.elem_segments.len else { return -1, TrapCode.TableOutOfBounds; }
    for &seg in mod.elem_segments[eb_i..] {
        if seg.is_passive || seg.is_declarative { continue; }
        let off64: u64 = if seg.expr_len > 0 {
            let es: i64 = seg.expr_off;
            let ee = es + seg.expr_len;
            guard es >= 0 && es <= ee && ee <= mod.raw_wasm.len else { return -1, TrapCode.InvalidCodeBody; }
            let lo_e, _, ok_e = eval_const_expr_runtime(
                mod.raw_wasm[es..ee], inst.globals[..], inst.globals_hi[..], global_map[..],
            );
            guard ok_e else { return -1, TrapCode.InvalidCodeBody; }
            lo_e
        } else if seg.offset_global_idx >= 0 {
            let gi: i64 = seg.offset_global_idx;
            guard gi >= 0 && gi < inst.globals.len else { return -1, TrapCode.InvalidGlobalIndex; }
            inst.globals[gi]
        } else {
            seg.offset64
        };
        let seg_ti: i64 = seg.table_idx;
        let is_t64 = seg_ti >= 0 && seg_ti < mod.tables.len && mod.tables[seg_ti].limits.is_mem64;
        let eff_off: u64 = if is_t64 { off64 } else { off64 as! u32 };
        guard eff_off <= 0xFFFFFFFF else { return -1, TrapCode.TableOutOfBounds; }
        let s0: i64 = seg.elem_start;
        let s1 = s0 + seg.elem_len;
        guard s0 >= 0 && s0 <= s1 && s1 <= mod.elem_funcs.len else { return -1, TrapCode.TableOutOfBounds; }
        let tr_e = inst_table_init(inst, seg.table_idx, eff_off as! u32, mod.elem_funcs[s0..s1]);
        guard tr_e == TrapCode.None else { return -1, tr_e; }
    }

    let db_i: i64 = data_seg_base;
    guard db_i >= 0 && db_i <= mod.data_segments.len else { return -1, TrapCode.MemoryOutOfBounds; }
    for &seg in mod.data_segments[db_i..] {
        if seg.is_passive { continue; }
        let off64: u64 = if seg.expr_len > 0 {
            let es: i64 = seg.expr_off;
            let ee = es + seg.expr_len;
            guard es >= 0 && es <= ee && ee <= mod.raw_wasm.len else { return -1, TrapCode.InvalidCodeBody; }
            let lo_e, _, ok_e = eval_const_expr_runtime(
                mod.raw_wasm[es..ee], inst.globals[..], inst.globals_hi[..], global_map[..],
            );
            guard ok_e else { return -1, TrapCode.InvalidCodeBody; }
            lo_e
        } else if seg.offset_global_idx >= 0 {
            let gi: i64 = seg.offset_global_idx;
            guard gi >= 0 && gi < inst.globals.len else { return -1, TrapCode.InvalidGlobalIndex; }
            inst.globals[gi]
        } else {
            seg.offset64
        };
        let seg_mi: i64 = seg.mem_idx;
        let is_m64 = seg_mi >= 0 && seg_mi < mod.memories.len && mod.memories[seg_mi].limits.is_mem64;
        let eff_off: u64 = if is_m64 { off64 } else { off64 as! u32 };
        guard eff_off <= 0xFFFFFFFF else { return -1, TrapCode.MemoryOutOfBounds; }
        let tr_d = inst_memory_init(inst, seg.mem_idx, eff_off as! u32, data_segment_slice(mod, seg));
        guard tr_d == TrapCode.None else { return -1, tr_d; }
    }

    // 6. Execute `start` function if present.
    if src.start_func_idx >= 0 {
        let start_raw = map_u32(func_map[..], src.start_func_idx as! u32);
        if use_jit {
            guard linker_ensure_jit(linker, mod, jit) else { return -1, TrapCode.HostTrap; }
        }
        var exec = ExecState { .. };
        let tr_b = begin_call(inst, mod, start_raw, exec);
        guard tr_b == TrapCode.None else { return -1, tr_b; }
        let tr_s = linker_drive_exec(mod, inst, jit, use_jit, exec);
        guard tr_s == TrapCode.None else { return -1, tr_s; }
    }

    // 7. Record instantiated module metadata and exports.
    let exp_start = linker.mod_exports.len as! u32;
    for &ex in src.exports {
        let nm = export_name_slice(src, ex);
        let mapped_idx = match ex.kind {
            Function => map_u32(func_map[..], ex.index),
            Table => map_u32(tbl_map[..], ex.index),
            Memory => map_u32(mem_map[..], ex.index),
            Global => map_u32(global_map[..], ex.index),
            Tag => map_u32(tag_map[..], ex.index),
        };
        var le = LinkedExport {
            field_hash:  ex.name_hash,
            kind:        ex.kind,
            store_index: mapped_idx,
            valid:       true,
            ..
        };
        guard nm.len <= le.field_name.cap else { return -1, TrapCode.HostTrap; }
        le.field_name.append(nm);
        linker.mod_exports.push(le);
    }

    var meta = LinkedModMeta {
        export_start: exp_start,
        export_len:   src.exports.len as! u32,
        valid:        true,
        ..
    };
    if inst_name.len > 0 && inst_name.len <= meta.name.cap {
        meta.name.append(inst_name);
    }
    let slot = linker.mods.len;
    linker.mods.push(meta);
    return slot, TrapCode.None;
}

// Invokes an exported function on instantiated module `mod_slot` using Interp or JIT.
fn linker_call(
    linker:   Linker&,
    mod:      const Module&,
    inst:     Instance&,
    jit:      JitModule&,
    mod_slot: i64,
    field:    const u8[:],
    args:     const Val[:],
    use_jit:  bool,
    out_res:  Val[..32]&,
) -> TrapCode {
    out_res.clear();
    let ex, ok = linker_find_mod_export(linker, mod_slot, field);
    guard ok && ex.kind == ExternalKind.Function else { return TrapCode.InvalidFunctionIndex; }
    let raw_f = ex.store_index;
    let type_idx = if raw_f < mod.import_func_count {
        let ii: i64 = raw_f;
        guard ii < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
        mod.import_funcs[ii].type_idx
    } else {
        let fi: i64 = raw_f - mod.import_func_count;
        guard fi >= 0 && fi < mod.funcs.len else { return TrapCode.InvalidFunctionIndex; }
        mod.funcs[fi].type_idx
    };
    let ti: i64 = type_idx;
    guard ti >= 0 && ti < mod.types.len else { return TrapCode.InvalidTypeIndex; }
    let ft = mod.types[ti];
    guard args.len == ft.param_len else { return TrapCode.TypeMismatch; }
    let ps: i64 = ft.param_start;
    let pe = ps + ft.param_len;
    guard ps >= 0 && ps <= pe && pe <= mod.type_vals.len && pe <= mod.type_quals.len else {
        return TrapCode.TypeMismatch;
    }
    let pvals = mod.type_vals[ps..pe];
    let pquals = mod.type_quals[ps..pe];
    guard pvals.len == args.len && pquals.len == args.len else { return TrapCode.TypeMismatch; }
    for i in args.len {
        guard check_call_arg_qual(mod, args[i], pvals[i], pquals[i]) else { return TrapCode.TypeMismatch; }
    }
    let min_regs = max(max(args.len, ft.result_len), 16);
    let tr_cap = ensure_reg_capacity(inst, mod, min_regs, 0);
    guard tr_cap == TrapCode.None else { return tr_cap; }
    guard args.len <= inst.regs.len else { return TrapCode.ValueStackExhausted; }
    for i in args.len {
        inst.regs[i] = args[i].bits;
        if mod.uses_v128 && i < inst.v128_hi.len { inst.v128_hi[i] = args[i].bits_hi; }
    }
    if use_jit {
        guard linker_ensure_jit(linker, mod, jit) else { return TrapCode.HostTrap; }
    }
    var exec = ExecState { .. };
    let tr_b = begin_call(inst, mod, raw_f, exec);
    guard tr_b == TrapCode.None else { return tr_b; }
    let tr_d = linker_drive_exec(mod, inst, jit, use_jit, exec);
    guard tr_d == TrapCode.None else { return tr_d; }

    let rs:    i64 = ft.result_start;
    let r_len: i64 = ft.result_len;
    let re = rs + r_len;
    guard r_len >= 0 && r_len <= out_res.cap && r_len <= inst.regs.len else { return TrapCode.ValueStackExhausted; }
    guard rs >= 0 && rs <= re && re <= mod.type_vals.len else { return TrapCode.TypeMismatch; }
    let rvals = mod.type_vals[rs..re];
    let sregs = inst.regs[0..r_len];
    guard rvals.len == r_len && sregs.len == r_len else { return TrapCode.ValueStackExhausted; }
    for i in r_len {
        let vt = rvals[i];
        let hi = if vt == ValType.V128 && mod.uses_v128 && i < inst.v128_hi.len {
            inst.v128_hi[i]
        } else {
            0
        };
        out_res.push(Val { kind: vt, bits: sregs[i], bits_hi: hi });
    }
    return TrapCode.None;
}

// Reads the current value of an exported global on instantiated module `mod_slot`.
fn linker_get_global(
    linker:   const Linker&,
    mod:      const Module&,
    inst:     const Instance&,
    mod_slot: i64,
    field:    const u8[:],
) -> Val, bool {
    let ex, ok = linker_find_mod_export(linker, mod_slot, field);
    guard ok && ex.kind == ExternalKind.Global else { return Val { .. }, false; }
    let gi: i64 = ex.store_index;
    guard gi >= 0 && gi < inst.globals.len && gi < mod.globals.len else { return Val { .. }, false; }
    let vt = mod.globals[gi].global_type.val_type;
    let hi = if vt == ValType.V128 && gi < inst.globals_hi.len { inst.globals_hi[gi] } else { 0 };
    return Val { kind: vt, bits: inst.globals[gi], bits_hi: hi }, true;
}
