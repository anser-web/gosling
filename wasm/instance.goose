// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly instance lifecycle, single-pass segment initialization, fuel control, and export calls.
// Strictly adheres to W3C WebAssembly Core Specification Section 4.5.
namespace gosling;

import std;
import .types;
import .ir;
import .memory;
import .table;
import .stack;
import .module;
import .wasi;
import .state;
import .interp_cold;
import .exec;

// Optional host-provided import overrides for memory/table limits and deferred `start` execution.
struct HostImportOverrides {
    mem_limits:  Limits = Limits { .. },
    tbl0_limits: Limits = Limits { .. },
    has_mem:     bool   = false,
    has_tbl0:    bool   = false,
    run_start:   bool   = true,
}

// Instantiates a validated `Module` into `inst` under `limits`, binding values for imported globals
// in module import order (missing entries fall back to zero-initialized defaults).
// Preserves host-configured `inst.wasi` stdin/args/env/rng settings while clearing prior outputs.
fn instantiate_with_globals(
    inst:           Instance&,
    mod:            const Module&,
    import_globals: const Val[:],
    limits:         SandboxLimits       = SandboxLimits { .. },
    overrides:      HostImportOverrides = HostImportOverrides { .. },
) -> TrapCode {
    guard mod.validated else { return TrapCode.InvalidCodeBody; }

    inst.is_instantiated = false;
    inst.limits = limits;
    inst.fuel_enabled = limits.enable_fuel;
    inst.fuel_remaining = limits.initial_fuel;

    inst.wasi.exit_code = 0;
    inst.wasi.has_exited = false;
    if inst.wasi.captured_stdout.len > 0 { inst.wasi.captured_stdout.clear(); }
    if inst.wasi.captured_stderr.len > 0 { inst.wasi.captured_stderr.clear(); }

    if inst.vs.top > 0 { inst.vs.top = 0; }
    inst.vs.max_cap = max(limits.max_value_stack, 1);

    for mi in 4 {
        if mi < mod.memories.len {
            let m = if mi == 0 && mod.import_mem_cnt > 0 && overrides.has_mem {
                overrides.mem_limits
            } else {
                mod.memories[mi].limits
            };
            guard inst_init_memory(inst, mi as! u32, m.min, m.max, m.has_max, limits.max_memory_pages) else {
                return TrapCode.MemoryOutOfBounds;
            }
        } else {
            let _ = inst_init_memory(inst, mi as! u32, 0, 0, false, limits.max_memory_pages);
        }
    }

    if mod.tables.len > 0 {
        for ti in mod.tables.len {
            let t = mod.tables[ti];
            let tl = if ti == 0 && mod.import_table_cnt > 0 && overrides.has_tbl0 {
                overrides.tbl0_limits
            } else {
                t.limits
            };
            guard inst_init_table(
                inst, ti as! u32, t.elem_type, tl.min, tl.max, tl.has_max, limits.max_table_elements,
            ) else {
                return TrapCode.TableOutOfBounds;
            }
        }
    } else {
        let _ = inst_init_table(inst, 0, ValType.FuncRef, 0, 0, false, limits.max_table_elements);
    }

    if inst.globals.len > 0 { inst.globals.clear(); }
    var imp_g_pos: i64 = 0;
    for i in mod.globals.len {
        let g = mod.globals[i];
        var val_bits: u64 = 0;
        if g.is_import {
            if imp_g_pos < import_globals.len {
                let iv = import_globals[imp_g_pos];
                guard iv.kind == g.global_type.val_type else { return TrapCode.TypeMismatch; }
                val_bits = iv.bits;
                imp_g_pos += 1;
            } else {
                val_bits = g.init_val.bits;
            }
        } else if g.init_global_idx >= 0 {
            guard g.init_global_idx < inst.globals.len else { return TrapCode.InvalidGlobalIndex; }
            val_bits = inst.globals[g.init_global_idx as i64];
        } else {
            val_bits = g.init_val.bits;
        }
        inst.globals.push(val_bits);
    }

    // Active/declarative segments become dropped after instantiation; passive segments stay live.
    if inst.data_dropped.len > 0 { inst.data_dropped.clear(); }
    for i in mod.data_segments.len {
        let seg = mod.data_segments[i];
        if !seg.is_passive {
            let off = if seg.offset_global_idx >= 0 {
                guard seg.offset_global_idx < inst.globals.len else {
                    return TrapCode.InvalidGlobalIndex;
                }
                inst.globals[seg.offset_global_idx as i64] as! u32
            } else {
                seg.offset
            };
            let trap_d = inst_memory_init(inst, seg.mem_idx, off, data_segment_slice(mod, seg));
            guard trap_d == TrapCode.None else { return trap_d; }
            inst.data_dropped.push(true);
        } else {
            inst.data_dropped.push(false);
        }
    }

    if inst.elem_dropped.len > 0 { inst.elem_dropped.clear(); }
    for i in mod.elem_segments.len {
        let seg = mod.elem_segments[i];
        if !seg.is_passive && !seg.is_declarative {
            let off = if seg.offset_global_idx >= 0 {
                guard seg.offset_global_idx < inst.globals.len else {
                    return TrapCode.InvalidGlobalIndex;
                }
                inst.globals[seg.offset_global_idx as i64] as! u32
            } else {
                seg.offset
            };
            let start = seg.elem_start as i64;
            let end = start + seg.elem_len;
            let trap_e = inst_table_init(inst, seg.table_idx, off, mod.elem_funcs[start..end]);
            guard trap_e == TrapCode.None else { return trap_e; }
            inst.elem_dropped.push(true);
        } else if seg.is_declarative {
            inst.elem_dropped.push(true);
        } else {
            inst.elem_dropped.push(false);
        }
    }

    if overrides.run_start && mod.start_func_idx >= 0 {
        let trap_s = execute_ir_entry(inst, mod, mod.start_func_idx as! u32);
        guard trap_s == TrapCode.None else { return trap_s; }
    }

    inst.is_instantiated = true;
    return TrapCode.None;
}

// Instantiates a validated `Module` into `inst` under `limits` with default imported globals.
fn instantiate(
    inst:   Instance&,
    mod:    const Module&,
    limits: SandboxLimits = SandboxLimits { .. },
) -> TrapCode {
    let empty: Val[..1] = [];
    return instantiate_with_globals(inst, mod, empty[..], limits);
}

inline fn set_fuel(inst: Instance&, fuel: u64) {
    inst.fuel_remaining = fuel;
    inst.fuel_enabled = true;
}

inline fn remaining_fuel(inst: const Instance&) -> u64 {
    return inst.fuel_remaining;
}

// Prepares a typed exported function call for caller-controlled Sans-IO `step()` execution.
// Pass `base_fp = outer.base_fp + outer.fp + MAX_FRAME_SLOTS` and `base_csp = outer.base_csp + outer.csp`
// for re-entrant `Wasm -> Host -> Wasm` calls on the same `Instance`.
fn begin_export_call(
    inst:           Instance&,
    mod:            const Module&,
    export_name:    const u8[:],
    args:           const Val[:],
    exec:           ExecState&,
    base_fp:        i64  = 0,
    base_csp:       i64  = 0,
    intercept_grow: bool = false,
) -> FuncType, TrapCode {
    guard inst.is_instantiated else { return FuncType { .. }, TrapCode.HostTrap; }
    let exp, ok = find_export(mod, export_name);
    guard ok && exp.kind == ExternalKind.Function else {
        return FuncType { .. }, TrapCode.InvalidFunctionIndex;
    }
    let type_idx = if exp.index < mod.import_func_count {
        guard exp.index < mod.import_funcs.len else { return FuncType { .. }, TrapCode.InvalidFunctionIndex; }
        mod.import_funcs[exp.index as i64].type_idx
    } else {
        let fidx = exp.index - mod.import_func_count;
        guard fidx < mod.funcs.len else { return FuncType { .. }, TrapCode.InvalidFunctionIndex; }
        mod.funcs[fidx as i64].type_idx
    };
    guard type_idx < mod.types.len else { return FuncType { .. }, TrapCode.InvalidTypeIndex; }
    let ft = mod.types[type_idx as i64];
    guard args.len == ft.param_len else { return FuncType { .. }, TrapCode.TypeMismatch; }
    let ps: i64 = ft.param_start;
    let pl: i64 = ft.param_len;
    guard ps >= 0 && pl >= 0 && ps <= mod.type_vals.len - pl else {
        return FuncType { .. }, TrapCode.TypeMismatch;
    }
    let pvals = mod.type_vals[ps..ps + pl];
    for i in args.len {
        if args[i].kind != pvals[i] { return FuncType { .. }, TrapCode.TypeMismatch; }
    }
    let min_regs = base_fp + max(max(args.len, ft.result_len), 16);
    let tr_cap = ensure_reg_capacity(inst, mod, min_regs, base_fp);
    guard tr_cap == TrapCode.None else { return FuncType { .. }, tr_cap; }
    guard base_fp >= 0 && base_fp <= inst.regs.len - args.len else {
        return FuncType { .. }, TrapCode.ValueStackExhausted;
    }
    for i in args.len {
        inst.regs[base_fp + i] = args[i].bits;
        if mod.uses_v128 && base_fp + i < inst.v128_hi.len { inst.v128_hi[base_fp + i] = args[i].bits_hi; }
    }
    let tr_b = begin_call(inst, mod, exp.index, exec, base_fp, base_csp, intercept_grow);
    return ft, tr_b;
}

// Collects typed return values from `inst.regs[base_fp ..]` after `step()` yields `StepKind.Done`.
fn finish_export_call(
    inst:    const Instance&,
    mod:     const Module&,
    ft:      FuncType,
    base_fp: i64 = 0,
) -> Val[..8], TrapCode {
    var results: Val[..8] = [];
    let rs: i64 = ft.result_start;
    let return_arity = ft.result_len as i64;
    guard return_arity <= results.cap && base_fp >= 0 && base_fp <= inst.regs.len - return_arity else {
        return results, TrapCode.ValueStackExhausted;
    }
    guard rs >= 0 && return_arity >= 0 && rs <= mod.type_vals.len - return_arity else {
        return results, TrapCode.TypeMismatch;
    }
    let rvals = mod.type_vals[rs..rs + return_arity];
    for i in return_arity {
        let vt = rvals[i];
        let hi = if vt == ValType.V128 && mod.uses_v128 && base_fp + i < inst.v128_hi.len {
            inst.v128_hi[base_fp + i]
        } else {
            0
        };
        results.push(Val { kind: vt, bits: inst.regs[base_fp + i], bits_hi: hi });
    }
    return results, TrapCode.None;
}

// Calls an exported function by name, validating argument count & types and returning up to 8 results.
fn call(
    inst:        Instance&,
    mod:         const Module&,
    export_name: const u8[:],
    args:        const Val[:],
) -> Val[..8], TrapCode {
    var results: Val[..8] = [];
    var exec = ExecState { .. };
    let ft, tr_b = begin_export_call(inst, mod, export_name, args, exec);
    guard tr_b == TrapCode.None else { return results, tr_b; }
    while true {
        let ev = step(inst, mod, exec);
        match ev.kind {
            Done => { break; },
            Trap => { return results, ev.trap; },
            OutOfFuel => { return results, TrapCode.OutOfFuel; },
            HostCall => {
                let tr_i = dispatch_import_regs(inst, mod, ev.import_idx, ev.args_base);
                guard tr_i == TrapCode.None else { return results, tr_i; }
            },
            MemoryGrow => {
                let prev = inst_memory_grow(inst, ev.grow_mem_idx, ev.grow_delta);
                if ev.grow_dst >= 0 && ev.grow_dst < inst.regs.len {
                    inst.regs[ev.grow_dst] = prev as! u32;
                }
            },
        }
    }
    return finish_export_call(inst, mod, ft, 0);
}

// Looks up an exported global's current runtime value.
fn get_export_global(inst: const Instance&, mod: const Module&, export_name: const u8[:]) -> Val, bool {
    let exp, ok = find_export(mod, export_name);
    guard ok && exp.kind == ExternalKind.Global else { return Val { .. }, false; }
    guard exp.index < inst.globals.len && exp.index < mod.globals.len else { return Val { .. }, false; }
    let vt = mod.globals[exp.index as i64].global_type.val_type;
    return Val { kind: vt, bits: inst.globals[exp.index as i64], bits_hi: 0 }, true;
}

// Returns a bounds-checked read-only slice of linear memory 0.
fn get_memory_slice(inst: const Instance&, addr: u32, count: u32) -> const u8[:], bool {
    return inst_memory_slice(inst, 0, addr, count);
}

// Returns a bounds-checked read-only slice of linear memory `mem_idx` (0..3).
fn get_memory_slice_idx(inst: const Instance&, mem_idx: u32, addr: u32, count: u32) -> const u8[:], bool {
    return inst_memory_slice(inst, mem_idx, addr, count);
}

fn captured_stdout(inst: const Instance&) -> const u8[:] {
    return inst.wasi.captured_stdout[..];
}

fn captured_stderr(inst: const Instance&) -> const u8[:] {
    return inst.wasi.captured_stderr[..];
}
