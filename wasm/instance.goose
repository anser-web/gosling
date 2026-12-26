// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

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

    if inst.ext_mems.len > 0 { inst.ext_mems.clear(); }
    if inst.ext_mem_bytes.len > 0 { inst.ext_mem_bytes.clear(); }
    if inst.ext_tbls.len > 0 { inst.ext_tbls.clear(); }
    if inst.ext_tbl_elems.len > 0 { inst.ext_tbl_elems.clear(); }
    if inst.exn_objs.len > 0 { inst.exn_objs.clear(); }
    if inst.exn_vals.len > 0 { inst.exn_vals.clear(); }
    if inst.exn_vals_hi.len > 0 { inst.exn_vals_hi.clear(); }

    let mem_slots = max(mod.memories.len, 4);
    for mi in mem_slots {
        if mi < mod.memories.len {
            let m = if mi == 0 && mod.import_mem_cnt > 0 && overrides.has_mem {
                overrides.mem_limits
            } else {
                mod.memories[mi].limits
            };
            guard m.min64 <= limits.max_memory_pages && m.min64 < 0xFFFFFFFF else {
                return TrapCode.MemoryOutOfBounds;
            }
            guard inst_init_memory(
                inst, mi as! u32, m.min, m.max, m.has_max, limits.max_memory_pages, m.is_shared,
            ) else {
                return TrapCode.MemoryOutOfBounds;
            }
        } else {
            let need_clear = match mi {
                0 => inst.mem.pages > 0 || inst.mem.bytes.len > 0,
                1 => inst.mem1.pages > 0 || inst.mem1.bytes.len > 0,
                2 => inst.mem2.pages > 0 || inst.mem2.bytes.len > 0,
                _ => inst.mem3.pages > 0 || inst.mem3.bytes.len > 0,
            };
            if need_clear {
                let _ = inst_init_memory(inst, mi as! u32, 0, 0, false, limits.max_memory_pages);
            }
        }
    }

    if mod.tables.len > 0 {
        for &t, ti in mod.tables {
            let tl = if ti == 0 && mod.import_table_cnt > 0 && overrides.has_tbl0 {
                overrides.tbl0_limits
            } else {
                t.limits
            };
            guard tl.min64 <= limits.max_table_elements && tl.min64 < 0xFFFFFFFF else {
                return TrapCode.TableOutOfBounds;
            }
            guard inst_init_table(
                inst, ti as! u32, t.elem_type, tl.min, tl.max, tl.has_max, limits.max_table_elements,
            ) else {
                return TrapCode.TableOutOfBounds;
            }
        }
        for clear_ti in mod.tables.len..4 {
            let _ = inst_init_table(inst, clear_ti as! u32, ValType.FuncRef, 0, 0, false, limits.max_table_elements);
        }
    } else {
        for clear_ti in 4 {
            let _ = inst_init_table(inst, clear_ti as! u32, ValType.FuncRef, 0, 0, false, limits.max_table_elements);
        }
    }

    if inst.globals.len > 0 { inst.globals.clear(); }
    if inst.globals_hi.len > 0 { inst.globals_hi.clear(); }
    var imp_g_pos: i64 = 0;
    for &g in mod.globals {
        var val_bits: u64 = 0;
        var val_hi:   u64 = 0;
        if g.is_import {
            if imp_g_pos < import_globals.len {
                let iv = import_globals[imp_g_pos];
                guard iv.kind == g.global_type.val_type else { return TrapCode.TypeMismatch; }
                val_bits = iv.bits;
                val_hi = iv.bits_hi;
                imp_g_pos += 1;
            } else {
                val_bits = g.init_val.bits;
                val_hi = g.init_val.bits_hi;
            }
        } else if g.expr_len > 0 {
            let es: i64 = g.expr_off;
            let ee = es + g.expr_len;
            guard es >= 0 && es <= ee && ee <= mod.raw_wasm.len else { return TrapCode.InvalidCodeBody; }
            let empty_map: u32[..1] = [];
            let lo_e, hi_e, ok_e = eval_const_expr_runtime(
                mod.raw_wasm[es..ee], inst.globals[..], inst.globals_hi[..], empty_map[..],
            );
            guard ok_e else { return TrapCode.InvalidCodeBody; }
            val_bits = lo_e;
            val_hi = hi_e;
        } else if g.init_global_idx >= 0 {
            let gi: i64 = g.init_global_idx;
            guard gi >= 0 && gi < inst.globals.len else { return TrapCode.InvalidGlobalIndex; }
            val_bits = inst.globals[gi];
            if gi < inst.globals_hi.len { val_hi = inst.globals_hi[gi]; }
        } else {
            val_bits = g.init_val.bits;
            val_hi = g.init_val.bits_hi;
        }
        inst.globals.push(val_bits);
        if mod.uses_v128 { inst.globals_hi.push(val_hi); }
    }

    // Apply Wasm 3.0 table init expressions (`0x40 0x00`) now that globals are initialized.
    for &t, ti in mod.tables {
        if t.has_init && t.limits.min > 0 {
            let iv: u32 = if t.init_global_idx >= 0 {
                let gi: i64 = t.init_global_idx;
                guard gi >= 0 && gi < inst.globals.len else { return TrapCode.InvalidGlobalIndex; }
                inst.globals[gi] as! u32
            } else {
                t.init_val
            };
            let tr_tf = inst_table_fill(inst, ti as! u32, 0, iv, t.limits.min);
            guard tr_tf == TrapCode.None else { return tr_tf; }
        }
    }

    // Active elem segments run before active data segments (W3C Wasm 2.0 Section 4.5.4).
    // Active/declarative segments become dropped after instantiation; passive segments stay live.
    let empty_gmap: u32[..1] = [];
    if inst.elem_dropped.len > 0 { inst.elem_dropped.clear(); }
    for &seg in mod.elem_segments {
        if !seg.is_passive && !seg.is_declarative {
            let off64: u64 = if seg.expr_len > 0 {
                let es: i64 = seg.expr_off;
                let ee = es + seg.expr_len;
                guard es >= 0 && es <= ee && ee <= mod.raw_wasm.len else { return TrapCode.InvalidCodeBody; }
                let lo_e, _, ok_e = eval_const_expr_runtime(
                    mod.raw_wasm[es..ee], inst.globals[..], inst.globals_hi[..], empty_gmap[..],
                );
                guard ok_e else { return TrapCode.InvalidCodeBody; }
                lo_e
            } else if seg.offset_global_idx >= 0 {
                let gi: i64 = seg.offset_global_idx;
                guard gi >= 0 && gi < inst.globals.len else {
                    return TrapCode.InvalidGlobalIndex;
                }
                inst.globals[gi]
            } else {
                seg.offset64
            };
            let seg_ti: i64 = seg.table_idx;
            let is_t64 = seg_ti >= 0 && seg_ti < mod.tables.len && mod.tables[seg_ti].limits.is_mem64;
            let eff_off: u64 = if is_t64 { off64 } else { off64 as! u32 };
            guard eff_off <= 0xFFFFFFFF else { return TrapCode.TableOutOfBounds; }
            let off = eff_off as! u32;
            let start = seg.elem_start as i64;
            let end = start + seg.elem_len;
            guard start >= 0 && start <= end && end <= mod.elem_funcs.len else {
                return TrapCode.TableOutOfBounds;
            }
            let raw_elems = mod.elem_funcs[start..end];
            guard (off as u64) + seg.elem_len <= inst_table_size(inst, seg.table_idx) else {
                return TrapCode.TableOutOfBounds;
            }
            for raw, idx in raw_elems {
                let resolved = if raw != (REF_NULL_BITS as! u32) && (raw & ELEM_GLOBAL_FLAG) != 0 {
                    let gi: i64 = raw & 0x7FFFFFFF;
                    guard gi >= 0 && gi < inst.globals.len else { return TrapCode.InvalidGlobalIndex; }
                    inst.globals[gi] as! u32
                } else {
                    raw
                };
                let trap_e = inst_table_set(inst, seg.table_idx, off + (idx as! u32), resolved);
                guard trap_e == TrapCode.None else { return trap_e; }
            }
            inst.elem_dropped.push(true);
        } else if seg.is_declarative {
            inst.elem_dropped.push(true);
        } else {
            inst.elem_dropped.push(false);
        }
    }

    if inst.data_dropped.len > 0 { inst.data_dropped.clear(); }
    for &seg in mod.data_segments {
        if !seg.is_passive {
            let off64: u64 = if seg.expr_len > 0 {
                let es: i64 = seg.expr_off;
                let ee = es + seg.expr_len;
                guard es >= 0 && es <= ee && ee <= mod.raw_wasm.len else { return TrapCode.InvalidCodeBody; }
                let lo_e, _, ok_e = eval_const_expr_runtime(
                    mod.raw_wasm[es..ee], inst.globals[..], inst.globals_hi[..], empty_gmap[..],
                );
                guard ok_e else { return TrapCode.InvalidCodeBody; }
                lo_e
            } else if seg.offset_global_idx >= 0 {
                let gi: i64 = seg.offset_global_idx;
                guard gi >= 0 && gi < inst.globals.len else {
                    return TrapCode.InvalidGlobalIndex;
                }
                inst.globals[gi]
            } else {
                seg.offset64
            };
            let seg_mi: i64 = seg.mem_idx;
            let is_m64 = seg_mi >= 0 && seg_mi < mod.memories.len && mod.memories[seg_mi].limits.is_mem64;
            let eff_off: u64 = if is_m64 { off64 } else { off64 as! u32 };
            guard eff_off <= 0xFFFFFFFF else { return TrapCode.MemoryOutOfBounds; }
            let trap_d = inst_memory_init(inst, seg.mem_idx, eff_off as! u32, data_segment_slice(mod, seg));
            guard trap_d == TrapCode.None else { return trap_d; }
            inst.data_dropped.push(true);
        } else {
            inst.data_dropped.push(false);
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
inline fn instantiate(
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

// Computes a non-overlapping `base_fp` for a re-entrant `Wasm -> Host -> Wasm` call from `outer`,
// accounting for callers with >192 locals (`ext_locals`) and tail-called host argument staging.
fn next_reentrant_fp(mod: const Module&, outer: const ExecState&) -> i64 {
    let caller_slots = find_fn_frame_slots(mod, max(outer.pc - 1, 0));
    return max(outer.base_fp + outer.fp + caller_slots, outer.reentrant_floor);
}

// Validates that an external caller argument matches parameter value type and Wasm 3.0 reference qualifier.
checkfree fn check_call_arg_qual(mod: const Module&, arg: const Val&, vt: ValType, rq: u32) -> bool {
    guard arg.kind == vt else { return false; }
    if !is_ref_type(vt) { return true; }
    if arg.bits == REF_NULL_BITS {
        return (rq & REFQ_NON_NULL) == 0;
    }
    if vt == ValType.FuncRef && (rq & REFQ_CONCRETE) != 0 {
        let f_idx = arg.bits as! u32;
        let act_ti: i64 = if f_idx < mod.import_func_count {
            let ii: i64 = f_idx;
            guard ii >= 0 && ii < mod.import_funcs.len else { return false; }
            mod.import_funcs[ii].type_idx
        } else {
            let fi: i64 = f_idx - mod.import_func_count;
            guard fi >= 0 && fi < mod.funcs.len else { return false; }
            mod.funcs[fi].type_idx
        };
        return type_is_subtype(mod.types[..], mod.type_vals[..], mod.type_quals[..], act_ti, rq & REFQ_IDX_MASK);
    }
    return true;
}

// Prepares a typed exported function call for caller-controlled Sans-IO `step()` execution.
// Pass `base_fp = next_reentrant_fp(mod, outer)` and `base_csp = outer.base_csp + outer.csp`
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
        let ii: i64 = exp.index;
        guard ii >= 0 && ii < mod.import_funcs.len else { return FuncType { .. }, TrapCode.InvalidFunctionIndex; }
        mod.import_funcs[ii].type_idx
    } else {
        let fidx: i64 = exp.index - mod.import_func_count;
        guard fidx >= 0 && fidx < mod.funcs.len else { return FuncType { .. }, TrapCode.InvalidFunctionIndex; }
        mod.funcs[fidx].type_idx
    };
    let tidx: i64 = type_idx;
    guard tidx >= 0 && tidx < mod.types.len else { return FuncType { .. }, TrapCode.InvalidTypeIndex; }
    let ft = mod.types[tidx];
    guard args.len == ft.param_len else { return FuncType { .. }, TrapCode.TypeMismatch; }
    let ps: i64 = ft.param_start;
    let pl: i64 = ft.param_len;
    let pe = ps + pl;
    guard ps >= 0 && pl >= 0 && ps <= pe && pe <= mod.type_vals.len && pe <= mod.type_quals.len else {
        return FuncType { .. }, TrapCode.TypeMismatch;
    }
    let pvals = mod.type_vals[ps..pe];
    let pquals = mod.type_quals[ps..pe];
    guard pvals.len == args.len && pquals.len == args.len else { return FuncType { .. }, TrapCode.TypeMismatch; }
    for i in args.len {
        guard check_call_arg_qual(mod, args[i], pvals[i], pquals[i]) else {
            return FuncType { .. }, TrapCode.TypeMismatch;
        }
    }
    let min_regs = base_fp + max(max(args.len, ft.result_len), 16);
    let tr_cap = ensure_reg_capacity(inst, mod, min_regs, base_fp);
    guard tr_cap == TrapCode.None else { return FuncType { .. }, tr_cap; }
    let arg_end = base_fp + args.len;
    guard base_fp >= 0 && base_fp <= arg_end && arg_end <= inst.regs.len else {
        return FuncType { .. }, TrapCode.ValueStackExhausted;
    }
    let dst_regs = inst.regs[base_fp..arg_end];
    guard dst_regs.len == args.len else { return FuncType { .. }, TrapCode.ValueStackExhausted; }
    for i in args.len {
        dst_regs[i] = args[i].bits;
        let hi_idx = base_fp + i;
        if mod.uses_v128 && hi_idx >= 0 && hi_idx < inst.v128_hi.len { inst.v128_hi[hi_idx] = args[i].bits_hi; }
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
    let re = rs + return_arity;
    let reg_end = base_fp + return_arity;
    guard return_arity >= 0 && return_arity <= results.cap && base_fp >= 0 && base_fp <= reg_end && reg_end <= inst.regs.len else {
        return results, TrapCode.ValueStackExhausted;
    }
    guard rs >= 0 && rs <= re && re <= mod.type_vals.len else {
        return results, TrapCode.TypeMismatch;
    }
    let rvals = mod.type_vals[rs..re];
    let src_regs = inst.regs[base_fp..reg_end];
    guard rvals.len == return_arity && src_regs.len == return_arity else {
        return results, TrapCode.ValueStackExhausted;
    }
    for i in return_arity {
        let vt = rvals[i];
        let hi_idx = base_fp + i;
        let hi = if vt == ValType.V128 && mod.uses_v128 && hi_idx >= 0 && hi_idx < inst.v128_hi.len {
            inst.v128_hi[hi_idx]
        } else {
            0
        };
        results.push(Val { kind: vt, bits: src_regs[i], bits_hi: hi });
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
            MemoryGrow => { complete_memory_grow_event(inst, ev); },
        }
    }
    return finish_export_call(inst, mod, ft, 0);
}

// Looks up an exported global's current runtime value.
fn get_export_global(inst: const Instance&, mod: const Module&, export_name: const u8[:]) -> Val, bool {
    let exp, ok = find_export(mod, export_name);
    guard ok && exp.kind == ExternalKind.Global else { return Val { .. }, false; }
    let gi: i64 = exp.index;
    guard gi >= 0 && gi < inst.globals.len && gi < mod.globals.len else { return Val { .. }, false; }
    let vt = mod.globals[gi].global_type.val_type;
    let hi = if vt == ValType.V128 && gi < inst.globals_hi.len { inst.globals_hi[gi] } else { 0 };
    return Val { kind: vt, bits: inst.globals[gi], bits_hi: hi }, true;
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
