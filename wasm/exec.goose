// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Sans-IO WebAssembly execution cursor (`begin_call`, `step`, `step_exec`),
// JIT/interpreter dispatch bridge, cold call/table/ext-local handlers, and WASI driver.
namespace gosling;

import std;
import .types;
import .ir;
import .memory;
import .stack;
import .module;
import .state;
import .simd_exec;
import .interp_cold;
import .atomics;
import .interp;

const ZERO_CONSTS256: u64[256] = default<u64[256]>();

extern fn native_jit_run(
    code_base:  u64,
    pc_table:   const u32[:],
    consts:     const u64[:],
    br_targets: const u32[:],
    regs:       u64[:],
    v128_hi:    u64[:],
    frames:     FastCallFrame[:],
    globals:    u64[:],
    mem:        u8[:],
    pc:         i64&,
    fp:         i64&,
    csp:        i64&,
    fuel:       u64&,
    fuel_on:    i32,
    out_trap:   i32&,
) -> u8 = "gosling_jit_run";

fn jit_code_to_trap(code: i32) -> TrapCode {
    return match code {
        0 => TrapCode.None,
        1 => TrapCode.Unreachable,
        2 => TrapCode.MemoryOutOfBounds,
        3 => TrapCode.IntegerDivideByZero,
        4 => TrapCode.IntegerOverflow,
        5 => TrapCode.CallStackExhausted,
        6 => TrapCode.ValueStackExhausted,
        7 => TrapCode.OutOfFuel,
        8 => TrapCode.InvalidGlobalIndex,
        _ => TrapCode.HostTrap,
    };
}

// Prepares a resumable Sans-IO execution cursor for `raw_func_idx`.
// Arguments must already be placed in `inst.regs[base_fp .. base_fp + param_count - 1]`.
// Passing `base_fp > 0` / `base_csp > 0` enables re-entrant `Wasm -> Host -> Wasm` calls on the same `Instance`.
fn begin_call(
    inst:           Instance&,
    mod:            const Module&,
    raw_func_idx:   u32,
    exec:           ExecState&,
    base_fp:        i64  = 0,
    base_csp:       i64  = 0,
    intercept_grow: bool = false,
) -> TrapCode {
    guard base_csp >= 0 && base_csp < inst.limits.max_call_depth else { return TrapCode.CallStackExhausted; }
    if raw_func_idx < mod.import_func_count {
        guard raw_func_idx < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
        let tr_cap = ensure_reg_capacity(inst, mod, base_fp + 16, base_fp);
        guard tr_cap == TrapCode.None else { return tr_cap; }
        exec = ExecState {
            base_fp:         base_fp,
            base_csp:        base_csp,
            fuel:            inst.fuel_remaining,
            last_inst_fuel:  inst.fuel_remaining,
            fuel_on:         inst.fuel_enabled,
            intercept_grow:  intercept_grow,
            pending_import:  true,
            pending_imp_idx: raw_func_idx,
            active:          true,
            ..
        };
        return TrapCode.None;
    }
    let internal_idx: i64 = raw_func_idx - mod.import_func_count;
    guard internal_idx >= 0 && internal_idx < mod.funcs.len else { return TrapCode.InvalidFunctionIndex; }
    let entry_fn = mod.funcs[internal_idx];
    let fs_i: i64 = entry_fn.frame_slots;
    let tr_cap = ensure_reg_capacity(inst, mod, base_fp + fs_i, base_fp);
    guard tr_cap == TrapCode.None else { return tr_cap; }
    let need_frames = inst.limits.max_call_depth;
    if inst.fast_frames.len < need_frames {
        inst.fast_frames.resize(need_frames, FastCallFrame { .. });
    }

    if entry_fn.ext_locals {
        init_ext_frame_for_fn(inst, mod, entry_fn, base_fp);
    } else if entry_fn.non_param_locals > 0 {
        if entry_fn.has_ref_locals {
            init_ref_locals_for_fn(inst, mod, entry_fn, base_fp);
        } else {
            let lb: i64 = entry_fn.param_count;
            let le = lb + entry_fn.non_param_locals;
            let z_start = base_fp + lb;
            let z_end = base_fp + le;
            guard z_start >= 0 && z_start <= z_end && z_end <= inst.regs.len && le <= MAX_FRAME_SLOTS else {
                return TrapCode.ValueStackExhausted;
            }
            for &slot in inst.regs[z_start..z_end] {
                slot = 0;
            }
        }
    }

    exec = ExecState {
        pc:             entry_fn.ir_start,
        fp:             0,
        csp:            0,
        base_fp:        base_fp,
        base_csp:       base_csp,
        fuel:           inst.fuel_remaining,
        last_inst_fuel: inst.fuel_remaining,
        fuel_on:        inst.fuel_enabled,
        intercept_grow: intercept_grow,
        active:         true,
        ..
    };
    return TrapCode.None;
}

// Shared callee-frame push and local initialization for cold `CallIndirect` and `CallExt`.
fn enter_cold_callee(
    inst:     Instance&,
    mod:      const Module&,
    exec:     ExecState&,
    abs_fp:   i64,
    callee:   FunctionBody,
    ret_slot: u8,
) -> TrapCode {
    let r0_i: i64 = ret_slot;
    let caller_slots = find_fn_frame_slots(mod, exec.pc - 1);
    let shift = if caller_slots > MAX_FRAME_SLOTS { caller_slots } else { r0_i };
    let new_rel_fp = exec.fp + shift;
    let new_abs_fp = abs_fp + shift;
    let abs_csp = exec.base_csp + exec.csp;
    guard abs_csp >= 0 && abs_csp < inst.fast_frames.len else { return TrapCode.CallStackExhausted; }

    let fs_i: i64 = callee.frame_slots;
    let tr_c = ensure_reg_capacity(inst, mod, new_abs_fp + fs_i, new_abs_fp);
    guard tr_c == TrapCode.None else { return tr_c; }

    if shift != r0_i {
        let pc_i: i64 = callee.param_count;
        let src = abs_fp + r0_i;
        let src_end = src + pc_i;
        let dst_end = new_abs_fp + pc_i;
        guard src >= 0 && src <= src_end && src_end <= inst.regs.len
            && new_abs_fp >= 0 && new_abs_fp <= dst_end && dst_end <= inst.regs.len
        else {
            return TrapCode.ValueStackExhausted;
        }
        inst.regs[new_abs_fp..dst_end].move_from(inst.regs[src..src_end]);
        if mod.uses_v128 && src_end <= inst.v128_hi.len && dst_end <= inst.v128_hi.len {
            inst.v128_hi[new_abs_fp..dst_end].move_from(inst.v128_hi[src..src_end]);
        }
    }

    guard abs_csp >= 0 && abs_csp < inst.fast_frames.len else { return TrapCode.CallStackExhausted; }
    inst.fast_frames[abs_csp] = FastCallFrame {
        return_pc: exec.pc as! u32, prev_fp: exec.fp as! u32, ret_slot: ret_slot,
    };
    exec.csp += 1;
    exec.fp = new_rel_fp;
    exec.pc = callee.ir_start;

    if callee.ext_locals {
        init_ext_frame_for_fn(inst, mod, callee, new_abs_fp);
    } else if callee.non_param_locals > 0 {
        if callee.has_ref_locals {
            init_ref_locals_for_fn(inst, mod, callee, new_abs_fp);
        } else {
            let lb: i64 = callee.param_count;
            let le = lb + callee.non_param_locals;
            let z_start = new_abs_fp + lb;
            let z_end = new_abs_fp + le;
            if z_start >= 0 && z_start <= z_end && z_end <= inst.regs.len {
                for &slot in inst.regs[z_start..z_end] { slot = 0; }
            }
        }
    }
    return TrapCode.None;
}

checkfree fn import_host_slots(mod: const Module&, imp_idx: u32) -> i64 {
    let ii: i64 = imp_idx;
    if ii >= 0 && ii < mod.import_funcs.len {
        let ti: i64 = mod.import_funcs[ii].type_idx;
        if ti >= 0 && ti < mod.types.len {
            let p_len: i64 = mod.types[ti].param_len;
            let r_len: i64 = mod.types[ti].result_len;
            return max(max(p_len, r_len), 16);
        }
    }
    return 16;
}

// Handles cold `CallIndirect` (`is_tail == false`) and `ReturnCallIndirect` (`is_tail == true`).
fn exec_cold_call_indirect(
    inst:    Instance&,
    mod:     const Module&,
    exec:    ExecState&,
    abs_fp:  i64,
    ins:     IrInstr,
    is_tail: bool,
) -> bool, StepEvent {
    if !charge_fuel(exec.fuel, ins.r2, exec.fuel_on) {
        exec.pc -= 1;
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
        return true, StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
    }
    let f_end = abs_fp + MAX_FRAME_SLOTS;
    guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
        return true, fail_exec(exec, TrapCode.ValueStackExhausted);
    }
    let fregs = inst.regs[abs_fp..f_end];
    guard fregs.len == MAX_FRAME_SLOTS else { return true, fail_exec(exec, TrapCode.ValueStackExhausted); }
    let tbl_idx = ins.imm >> 24;
    let type_idx: i64 = ins.imm & 0x00FFFFFF;
    let t_i:      i64 = tbl_idx;
    if t_i >= 0 && t_i < mod.tables.len && mod.tables[t_i].limits.is_mem64 {
        guard fregs[ins.r1] <= 0xFFFFFFFF else { return true, fail_exec(exec, TrapCode.TableOutOfBounds); }
    }
    let elem_idx = fregs[ins.r1] as! u32;
    let target_func, t_get = inst_table_get(inst, tbl_idx, elem_idx);
    guard t_get == TrapCode.None else { return true, fail_exec(exec, t_get); }
    guard type_idx >= 0 && type_idx < mod.types.len else { return true, fail_exec(exec, TrapCode.InvalidTypeIndex); }

    let expected_type = mod.types[type_idx];
    let actual_tidx: i64 = if target_func < mod.import_func_count {
        let ii: i64 = target_func;
        guard ii >= 0 && ii < mod.import_funcs.len else { return true, fail_exec(exec, TrapCode.InvalidFunctionIndex); }
        mod.import_funcs[ii].type_idx
    } else {
        let fidx: i64 = target_func - mod.import_func_count;
        guard fidx >= 0 && fidx < mod.funcs.len else { return true, fail_exec(exec, TrapCode.InvalidFunctionIndex); }
        mod.funcs[fidx].type_idx
    };
    guard actual_tidx >= 0 && actual_tidx < mod.types.len else { return true, fail_exec(exec, TrapCode.InvalidTypeIndex); }
    guard type_is_subtype(mod.types[..], mod.type_vals[..], mod.type_quals[..], actual_tidx, type_idx) else {
        return true, fail_exec(exec, TrapCode.IndirectCallTypeMismatch);
    }

    if is_tail {
        return enter_tail_callee(inst, mod, exec, abs_fp, target_func, ins.r0);
    }
    if target_func < mod.import_func_count {
        let a_base = abs_fp + ins.r0;
        exec.reentrant_floor = a_base + import_host_slots(mod, target_func);
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
        return true, StepEvent {
            kind:       StepKind.HostCall,
            import_idx: target_func,
            args_base:  a_base,
            ..
        };
    }
    let fidx: i64 = target_func - mod.import_func_count;
    guard fidx >= 0 && fidx < mod.funcs.len else { return true, fail_exec(exec, TrapCode.InvalidFunctionIndex); }
    let tr = enter_cold_callee(inst, mod, exec, abs_fp, mod.funcs[fidx], ins.r0);
    guard tr == TrapCode.None else { return true, fail_exec(exec, tr); }
    return false, StepEvent { .. };
}

// Handles cold `CallRef` (`is_tail == false`) and `ReturnCallRef` (`is_tail == true`).
fn exec_cold_call_ref(
    inst:    Instance&,
    mod:     const Module&,
    exec:    ExecState&,
    abs_fp:  i64,
    ins:     IrInstr,
    is_tail: bool,
) -> bool, StepEvent {
    if !charge_fuel(exec.fuel, ins.r2, exec.fuel_on) {
        exec.pc -= 1;
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
        return true, StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
    }
    let f_end = abs_fp + MAX_FRAME_SLOTS;
    guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
        return true, fail_exec(exec, TrapCode.ValueStackExhausted);
    }
    let fregs = inst.regs[abs_fp..f_end];
    guard fregs.len == MAX_FRAME_SLOTS else { return true, fail_exec(exec, TrapCode.ValueStackExhausted); }
    let raw_ref = fregs[ins.r1];
    guard raw_ref != REF_NULL_BITS else { return true, fail_exec(exec, TrapCode.NullReference); }
    let target_func = raw_ref as! u32;
    let type_idx: i64 = ins.imm;
    guard type_idx >= 0 && type_idx < mod.types.len else { return true, fail_exec(exec, TrapCode.InvalidTypeIndex); }

    let expected_type = mod.types[type_idx];
    let actual_tidx: i64 = if target_func < mod.import_func_count {
        let ii: i64 = target_func;
        guard ii >= 0 && ii < mod.import_funcs.len else { return true, fail_exec(exec, TrapCode.InvalidFunctionIndex); }
        mod.import_funcs[ii].type_idx
    } else {
        let fidx: i64 = target_func - mod.import_func_count;
        guard fidx >= 0 && fidx < mod.funcs.len else { return true, fail_exec(exec, TrapCode.InvalidFunctionIndex); }
        mod.funcs[fidx].type_idx
    };
    guard actual_tidx >= 0 && actual_tidx < mod.types.len else { return true, fail_exec(exec, TrapCode.InvalidTypeIndex); }
    guard type_is_subtype(mod.types[..], mod.type_vals[..], mod.type_quals[..], actual_tidx, type_idx) else {
        return true, fail_exec(exec, TrapCode.IndirectCallTypeMismatch);
    }

    if is_tail {
        return enter_tail_callee(inst, mod, exec, abs_fp, target_func, ins.r0);
    }
    if target_func < mod.import_func_count {
        let a_base = abs_fp + ins.r0;
        exec.reentrant_floor = a_base + import_host_slots(mod, target_func);
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
        return true, StepEvent {
            kind:       StepKind.HostCall,
            import_idx: target_func,
            args_base:  a_base,
            ..
        };
    }
    let fidx: i64 = target_func - mod.import_func_count;
    guard fidx >= 0 && fidx < mod.funcs.len else { return true, fail_exec(exec, TrapCode.InvalidFunctionIndex); }
    let tr = enter_cold_callee(inst, mod, exec, abs_fp, mod.funcs[fidx], ins.r0);
    guard tr == TrapCode.None else { return true, fail_exec(exec, tr); }
    return false, StepEvent { .. };
}

// Handles Wasm 3.0 `throw` (`is_rethrow == false`) and `throw_ref` (`is_rethrow == true`),
// unwinding `fast_frames` to the innermost matching `ExnHandler` or trapping `UncaughtException`.
fn exec_cold_throw(
    inst:       Instance&,
    mod:        const Module&,
    exec:       ExecState&,
    abs_fp:     i64,
    ins:        IrInstr,
    is_rethrow: bool,
) -> TrapCode {
    if !charge_fuel(exec.fuel, max(ins.r2, 1), exec.fuel_on) {
        exec.pc -= 1;
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
        return TrapCode.OutOfFuel;
    }
    var exn_idx: u32 = 0;
    if !is_rethrow {
        let base_slot = abs_fp + ins.r0;
        let tgi: i64 = ins.imm;
        guard tgi >= 0 && tgi < mod.tags.len else { return TrapCode.InvalidTypeIndex; }
        let tag_ti: i64 = mod.tags[tgi].type_idx;
        guard tag_ti >= 0 && tag_ti < mod.types.len else { return TrapCode.InvalidTypeIndex; }
        let cnt: i64 = mod.types[tag_ti].param_len;
        let val_end = base_slot + cnt;
        guard base_slot >= 0 && base_slot <= val_end && val_end <= inst.regs.len else {
            return TrapCode.ValueStackExhausted;
        }
        let max_exns = max((inst.limits.max_table_elements as i64) * 16, 65536);
        let max_exn_vals = max(inst.limits.max_value_stack * 64, 262144);
        guard inst.exn_objs.len < max_exns && inst.exn_vals.len + cnt <= max_exn_vals else {
            return TrapCode.HostTrap;
        }
        let val_start = inst.exn_vals.len as! u32;
        for j in cnt {
            let s = base_slot + j;
            guard s >= 0 && s < inst.regs.len else { return TrapCode.ValueStackExhausted; }
            inst.exn_vals.push(inst.regs[s]);
            let hi: u64 = if mod.uses_v128 && s < inst.v128_hi.len { inst.v128_hi[s] } else { 0 };
            inst.exn_vals_hi.push(hi);
        }
        exn_idx = inst.exn_objs.len as! u32;
        inst.exn_objs.push(ExnObject { tag_idx: ins.imm, val_start: val_start, val_len: cnt as! u16 });
    } else {
        let slot = abs_fp + ins.r1;
        guard slot >= 0 && slot < inst.regs.len else { return TrapCode.ValueStackExhausted; }
        let raw = inst.regs[slot];
        guard raw != REF_NULL_BITS else { return TrapCode.NullReference; }
        exn_idx = raw as! u32;
    }

    let ei: i64 = exn_idx;
    guard ei >= 0 && ei < inst.exn_objs.len else { return TrapCode.NullReference; }
    let exn = inst.exn_objs[ei];

    var search_pc: i64 = exec.pc - 1;
    var cur_fp:    i64 = exec.fp;
    while true {
        var best_idx:   i64 = -1;
        var best_depth: u16 = 0;
        for &h, hi in mod.exn_handlers {
            let hs: i64 = h.start_pc;
            let he: i64 = h.end_pc;
            if search_pc >= hs && search_pc < he {
                let matches = h.kind == CATCH_ALL || h.kind == CATCH_ALL_REF || h.tag_idx == exn.tag_idx;
                if matches && (best_idx < 0 || h.depth > best_depth) {
                    best_idx = hi;
                    best_depth = h.depth;
                }
            }
        }
        if best_idx >= 0 && best_idx < mod.exn_handlers.len {
            let h = mod.exn_handlers[best_idx];
            let dst_abs = exec.base_fp + cur_fp + h.dst_slot;
            let copy_cnt: i64 = if h.kind == CATCH_TAG || h.kind == CATCH_TAG_REF { exn.val_len } else { 0 };
            let want_ref: i64 = if h.kind == CATCH_TAG_REF || h.kind == CATCH_ALL_REF { 1 } else { 0 };
            let dst_end = dst_abs + copy_cnt + want_ref;
            guard dst_abs >= 0 && dst_abs <= dst_end && dst_end <= inst.regs.len else {
                return TrapCode.ValueStackExhausted;
            }
            if copy_cnt > 0 {
                let vs: i64 = exn.val_start;
                let ve = vs + copy_cnt;
                guard vs >= 0 && vs <= ve && ve <= inst.exn_vals.len else { return TrapCode.HostTrap; }
                for j in copy_cnt {
                    let dj = dst_abs + j;
                    let sj = vs + j;
                    guard dj >= 0 && dj < inst.regs.len && sj >= 0 && sj < inst.exn_vals.len else {
                        return TrapCode.ValueStackExhausted;
                    }
                    inst.regs[dj] = inst.exn_vals[sj];
                    if mod.uses_v128 && dj < inst.v128_hi.len && sj < inst.exn_vals_hi.len {
                        inst.v128_hi[dj] = inst.exn_vals_hi[sj];
                    }
                }
            }
            if want_ref == 1 {
                let rslot = dst_abs + copy_cnt;
                guard rslot >= 0 && rslot < inst.regs.len else { return TrapCode.ValueStackExhausted; }
                inst.regs[rslot] = exn_idx;
                if mod.uses_v128 && rslot < inst.v128_hi.len { inst.v128_hi[rslot] = 0; }
            }
            exec.fp = cur_fp;
            exec.pc = h.target_pc;
            return TrapCode.None;
        }
        if exec.csp <= 0 {
            return TrapCode.UncaughtException;
        }
        exec.csp -= 1;
        let abs_csp = exec.base_csp + exec.csp;
        guard abs_csp >= 0 && abs_csp < inst.fast_frames.len else { return TrapCode.CallStackExhausted; }
        let cf = inst.fast_frames[abs_csp];
        cur_fp = cf.prev_fp;
        search_pc = (cf.return_pc as i64) - 1;
    }
    return TrapCode.UncaughtException;
}

fn exec_cold_ext_local(inst: Instance&, mod: const Module&, abs_fp: i64, ins: IrInstr, is_set: bool) -> TrapCode {
    let slot = abs_fp + ins.imm;
    let reg_slot = abs_fp + (if is_set { ins.r1 } else { ins.r0 });
    guard abs_fp >= 0 && reg_slot >= 0 && reg_slot < inst.regs.len && slot >= 0 && slot < inst.regs.len else {
        return TrapCode.ValueStackExhausted;
    }
    if is_set {
        inst.regs[slot] = inst.regs[reg_slot];
        if mod.uses_v128 && reg_slot < inst.v128_hi.len && slot < inst.v128_hi.len {
            inst.v128_hi[slot] = inst.v128_hi[reg_slot];
        }
    } else {
        inst.regs[reg_slot] = inst.regs[slot];
        if mod.uses_v128 && reg_slot < inst.v128_hi.len && slot < inst.v128_hi.len {
            inst.v128_hi[reg_slot] = inst.v128_hi[slot];
        }
    }
    return TrapCode.None;
}

// Advances a Sans-IO execution cursor using either the x86-64 JIT (`jit_code != 0`) or
// the register-IR interpreter (`jit_code == 0`), sharing all cold/host/grow/trap handlers.
fn step_exec(
    inst:         Instance&,
    mod:          const Module&,
    exec:         ExecState&,
    jit_code:     u64,
    jit_pc_table: const u32[:],
) -> StepEvent {
    guard exec.active else { return StepEvent { kind: StepKind.Done, .. }; }
    if exec.host_ret_cnt > 0 {
        let cnt = exec.host_ret_cnt;
        let src = exec.host_ret_src;
        let dst = exec.host_ret_dst;
        exec.host_ret_cnt = 0;
        let s_end = src + cnt;
        let d_end = dst + cnt;
        guard src >= 0 && src <= s_end && s_end <= inst.regs.len
            && dst >= 0 && dst <= d_end && d_end <= inst.regs.len
        else {
            return fail_exec(exec, TrapCode.ValueStackExhausted);
        }
        if src != dst {
            inst.regs[dst..d_end].move_from(inst.regs[src..s_end]);
            if mod.uses_v128 && s_end <= inst.v128_hi.len && d_end <= inst.v128_hi.len {
                inst.v128_hi[dst..d_end].move_from(inst.v128_hi[src..s_end]);
            }
        }
    }
    exec.reentrant_floor = 0;
    if inst.fuel_enabled {
        if !exec.fuel_on || inst.fuel_remaining != exec.last_inst_fuel {
            exec.fuel_on = true;
            exec.fuel = inst.fuel_remaining;
            exec.last_inst_fuel = exec.fuel;
        }
    } else {
        exec.fuel_on = false;
    }
    if exec.pending_import {
        exec.pending_import = false;
        exec.active = false;
        exec.reentrant_floor = exec.base_fp + import_host_slots(mod, exec.pending_imp_idx);
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
        return StepEvent {
            kind:       StepKind.HostCall,
            import_idx: exec.pending_imp_idx,
            args_base:  exec.base_fp,
            ..
        };
    }

    let consts_slice: const u64[:] = if mod.const64.len >= 256 { mod.const64[..] } else { ZERO_CONSTS256[..] };

    while true {
        let bfp = exec.base_fp;
        let bcsp = exec.base_csp;
        guard bfp >= 0 && bfp <= inst.regs.len else { return fail_exec(exec, TrapCode.ValueStackExhausted); }
        guard bcsp >= 0 && bcsp <= inst.fast_frames.len else { return fail_exec(exec, TrapCode.CallStackExhausted); }

        var trap = TrapCode.None;
        var status: u8 = RUN_DONE;
        if jit_code != 0 && jit_pc_table.len > 0 {
            var trap_code: i32 = 0;
            let hi_slice: u64[:] = if mod.uses_v128 && bfp <= inst.v128_hi.len {
                inst.v128_hi[bfp..]
            } else {
                inst.v128_hi[0..0]
            };
            status = native_jit_run(
                jit_code, jit_pc_table, consts_slice, mod.br_targets[..],
                inst.regs[bfp..], hi_slice, inst.fast_frames[bcsp..], inst.globals[..],
                inst.mem.bytes[..],
                exec.pc, exec.fp, exec.csp, exec.fuel,
                if exec.fuel_on { 1 } else { 0 },
                trap_code,
            );
            trap = jit_code_to_trap(trap_code);
        } else {
            let t_i, s_i = run_ir_loop(
                mod.ir[..], consts_slice, mod.funcs[..], mod.br_tables[..], mod.br_targets[..],
                inst.regs[bfp..], inst.fast_frames[bcsp..], inst.globals[..],
                inst.mem.bytes[..],
                exec.pc, exec.fp, exec.csp, exec.fuel, exec.fuel_on,
            );
            trap = t_i;
            status = s_i;
        }
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
        if status == RUN_DONE {
            exec.active = false;
            return StepEvent { kind: StepKind.Done, .. };
        }
        if status == RUN_TRAP {
            if trap == TrapCode.OutOfFuel {
                return StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
            }
            return fail_exec(exec, trap);
        }

        let abs_fp = bfp + exec.fp;
        if status == RUN_GROW_REGS {
            let pc_i = exec.pc;
            guard pc_i >= 0 && pc_i < mod.ir.len else { return fail_exec(exec, TrapCode.InvalidCodeBody); }
            let call_ins = mod.ir[pc_i];
            let ci: i64 = call_ins.imm;
            guard ci >= 0 && ci < mod.funcs.len else { return fail_exec(exec, TrapCode.InvalidFunctionIndex); }
            let callee = mod.funcs[ci];
            let new_abs_fp = abs_fp + call_ins.r0;
            let tr_g = ensure_reg_capacity(inst, mod, new_abs_fp + callee.frame_slots, new_abs_fp);
            guard tr_g == TrapCode.None else { return fail_exec(exec, tr_g); }
            continue;
        }
        if status == RUN_INIT_REF_LOCALS {
            let abs_csp = bcsp + exec.csp;
            guard exec.csp > 0 && abs_csp > 0 && abs_csp <= inst.fast_frames.len else {
                return fail_exec(exec, TrapCode.CallStackExhausted);
            }
            let rpc: i64 = inst.fast_frames[abs_csp - 1].return_pc;
            guard rpc > 0 && rpc <= mod.ir.len else { return fail_exec(exec, TrapCode.InvalidCodeBody); }
            let cidx: i64 = mod.ir[rpc - 1].imm;
            guard cidx >= 0 && cidx < mod.funcs.len else { return fail_exec(exec, TrapCode.InvalidFunctionIndex); }
            init_ref_locals_for_fn(inst, mod, mod.funcs[cidx], abs_fp);
            continue;
        }

        // RUN_COLD: execute cold instruction at `exec.pc` and advance `exec.pc`
        let pc_i = exec.pc;
        guard pc_i >= 0 && pc_i < mod.ir.len else { return fail_exec(exec, TrapCode.InvalidCodeBody); }
        let ins = mod.ir[pc_i];
        exec.pc = pc_i + 1;
        let f_end = abs_fp + MAX_FRAME_SLOTS;

        match ins.op {
            MovV128 => {
                guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len && f_end <= inst.v128_hi.len else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                let fregs = inst.regs[abs_fp..f_end];
                let fhi = inst.v128_hi[abs_fp..f_end];
                guard fregs.len == MAX_FRAME_SLOTS && fhi.len == MAX_FRAME_SLOTS else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                fregs[ins.r0] = fregs[ins.r1];
                fhi[ins.r0] = fhi[ins.r1];
            },
            CallImport => {
                if !charge_fuel(exec.fuel, ins.r1, exec.fuel_on) {
                    exec.pc -= 1;
                    inst.fuel_remaining = exec.fuel;
                    exec.last_inst_fuel = exec.fuel;
                    return StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
                }
                let a_base = abs_fp + ins.r0;
                exec.reentrant_floor = a_base + import_host_slots(mod, ins.imm);
                inst.fuel_remaining = exec.fuel;
                exec.last_inst_fuel = exec.fuel;
                return StepEvent {
                    kind:       StepKind.HostCall,
                    import_idx: ins.imm,
                    args_base:  a_base,
                    ..
                };
            },
            CallIndirect => {
                let stop, ev = exec_cold_call_indirect(inst, mod, exec, abs_fp, ins, false);
                if stop { return ev; }
            },
            ReturnCall => {
                if !charge_fuel(exec.fuel, ins.r1, exec.fuel_on) {
                    exec.pc -= 1;
                    inst.fuel_remaining = exec.fuel;
                    exec.last_inst_fuel = exec.fuel;
                    return StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
                }
                let stop, ev = enter_tail_callee(inst, mod, exec, abs_fp, ins.imm, ins.r0);
                if stop { return ev; }
            },
            ReturnCallIndirect => {
                let stop, ev = exec_cold_call_indirect(inst, mod, exec, abs_fp, ins, true);
                if stop { return ev; }
            },
            CallRef => {
                let stop, ev = exec_cold_call_ref(inst, mod, exec, abs_fp, ins, false);
                if stop { return ev; }
            },
            ReturnCallRef => {
                let stop, ev = exec_cold_call_ref(inst, mod, exec, abs_fp, ins, true);
                if stop { return ev; }
            },
            RefAsNonNull => {
                guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                let fregs = inst.regs[abs_fp..f_end];
                guard fregs.len == MAX_FRAME_SLOTS else { return fail_exec(exec, TrapCode.ValueStackExhausted); }
                let v = fregs[ins.r1];
                guard v != REF_NULL_BITS else { return fail_exec(exec, TrapCode.NullReference); }
                fregs[ins.r0] = v;
            },
            Throw, ThrowRef => {
                let tr_e = exec_cold_throw(inst, mod, exec, abs_fp, ins, ins.op == IrOp.ThrowRef);
                if tr_e == TrapCode.OutOfFuel {
                    return StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
                }
                guard tr_e == TrapCode.None else { return fail_exec(exec, tr_e); }
            },
            CallExt => {
                if !charge_fuel(exec.fuel, ins.r1, exec.fuel_on) {
                    exec.pc -= 1;
                    inst.fuel_remaining = exec.fuel;
                    exec.last_inst_fuel = exec.fuel;
                    return StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
                }
                let ci: i64 = ins.imm;
                guard ci >= 0 && ci < mod.funcs.len else { return fail_exec(exec, TrapCode.InvalidFunctionIndex); }
                let tr = enter_cold_callee(inst, mod, exec, abs_fp, mod.funcs[ci], ins.r0);
                guard tr == TrapCode.None else { return fail_exec(exec, tr); }
            },
            LocalGetExt, LocalSetExt => {
                let tr = exec_cold_ext_local(inst, mod, abs_fp, ins, ins.op == IrOp.LocalSetExt);
                guard tr == TrapCode.None else { return fail_exec(exec, tr); }
            },
            MemoryGrow, MemoryGrowIdx => {
                guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                let fregs = inst.regs[abs_fp..f_end];
                guard fregs.len == MAX_FRAME_SLOTS else { return fail_exec(exec, TrapCode.ValueStackExhausted); }
                let delta = fregs[ins.r1] as! u32;
                let mem_idx: u32 = if ins.op == IrOp.MemoryGrowIdx { ins.imm } else { 0 };
                if exec.intercept_grow {
                    return StepEvent {
                        kind:          StepKind.MemoryGrow,
                        grow_delta:    delta,
                        grow_delta64:  delta,
                        grow_is_mem64: false,
                        grow_dst:      abs_fp + ins.r0,
                        grow_mem_idx:  mem_idx,
                        ..
                    };
                }
                fregs[ins.r0] = inst_memory_grow(inst, mem_idx, delta) as! u32;
            },
            MemoryGrow64 => {
                guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                let fregs = inst.regs[abs_fp..f_end];
                guard fregs.len == MAX_FRAME_SLOTS else { return fail_exec(exec, TrapCode.ValueStackExhausted); }
                let delta64 = fregs[ins.r1];
                if exec.intercept_grow {
                    return StepEvent {
                        kind:          StepKind.MemoryGrow,
                        grow_delta:    if delta64 <= 0xFFFFFFFF { delta64 as! u32 } else { 0xFFFFFFFF },
                        grow_delta64:  delta64,
                        grow_is_mem64: true,
                        grow_dst:      abs_fp + ins.r0,
                        grow_mem_idx:  ins.imm,
                        ..
                    };
                }
                if delta64 > 0xFFFFFFFF {
                    fregs[ins.r0] = 0xFFFFFFFFFFFFFFFF;
                } else {
                    let prev = inst_memory_grow(inst, ins.imm, delta64 as! u32);
                    fregs[ins.r0] = if prev < 0 { 0xFFFFFFFFFFFFFFFF } else { prev as! u64 };
                }
            },
            MemorySizeIdx => {
                guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                let fregs = inst.regs[abs_fp..f_end];
                guard fregs.len == MAX_FRAME_SLOTS else { return fail_exec(exec, TrapCode.ValueStackExhausted); }
                fregs[ins.r0] = inst_memory_size(inst, ins.imm);
            },
            MemLoadIdx, MemStoreIdx => {
                let tr_m = exec_cold_mem_idx(inst, abs_fp, ins);
                guard tr_m == TrapCode.None else { return fail_exec(exec, tr_m); }
            },
            MemLoad64, MemStore64 => {
                let tr_m = exec_cold_mem64(inst, mod, abs_fp, ins);
                guard tr_m == TrapCode.None else { return fail_exec(exec, tr_m); }
            },
            AtomicOp => {
                let tr_a = exec_cold_atomic(inst, mod, abs_fp, ins);
                guard tr_a == TrapCode.None else { return fail_exec(exec, tr_a); }
            },
            TableGet => {
                guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                let fregs = inst.regs[abs_fp..f_end];
                guard fregs.len == MAX_FRAME_SLOTS else { return fail_exec(exec, TrapCode.ValueStackExhausted); }
                let ti: i64 = ins.imm;
                if ti >= 0 && ti < mod.tables.len {
                    if mod.tables[ti].limits.is_mem64 {
                        guard fregs[ins.r1] <= 0xFFFFFFFF else { return fail_exec(exec, TrapCode.TableOutOfBounds); }
                    }
                }
                let raw_ref, t_g = inst_table_get_raw(inst, ins.imm, fregs[ins.r1] as! u32);
                guard t_g == TrapCode.None else { return fail_exec(exec, t_g); }
                fregs[ins.r0] = raw_ref;
            },
            TableSet => {
                guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                let fregs = inst.regs[abs_fp..f_end];
                guard fregs.len == MAX_FRAME_SLOTS else { return fail_exec(exec, TrapCode.ValueStackExhausted); }
                let ti: i64 = ins.imm;
                if ti >= 0 && ti < mod.tables.len {
                    if mod.tables[ti].limits.is_mem64 {
                        guard fregs[ins.r1] <= 0xFFFFFFFF else { return fail_exec(exec, TrapCode.TableOutOfBounds); }
                    }
                }
                let t_s = inst_table_set(inst, ins.imm, fregs[ins.r1] as! u32, fregs[ins.r2] as! u32);
                guard t_s == TrapCode.None else { return fail_exec(exec, t_s); }
            },
            F32Unary, F32MinMax, F64Unary, F64MinMax => {
                let tr_f = exec_cold_float(inst.regs[..], abs_fp, ins);
                guard tr_f == TrapCode.None else { return fail_exec(exec, tr_f); }
            },
            ConvCold => {
                let tr_c = exec_cold_conv(inst.regs[..], abs_fp, ins);
                guard tr_c == TrapCode.None else { return fail_exec(exec, tr_c); }
            },
            BulkOp => {
                let tr_b = exec_cold_bulk(inst, mod, exec, abs_fp, ins);
                if tr_b == TrapCode.OutOfFuel {
                    exec.pc -= 1;
                    inst.fuel_remaining = exec.fuel;
                    exec.last_inst_fuel = exec.fuel;
                    return StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
                }
                guard tr_b == TrapCode.None else { return fail_exec(exec, tr_b); }
            },
            WideArith => {
                let tr_w = exec_cold_wide_arith(inst.regs[..], abs_fp, ins);
                guard tr_w == TrapCode.None else { return fail_exec(exec, tr_w); }
            },
            V128Load, V128Store, V128Const, SimdMem, SimdOp, SimdShuffle, SimdBitselect, SimdTernary,
            SelectV128, GlobalGetV128, GlobalSetV128 => {
                let tr_s = exec_cold_simd(inst, mod, abs_fp, ins);
                guard tr_s == TrapCode.None else { return fail_exec(exec, tr_s); }
            },
            RetV128 => {
                if !charge_fuel(exec.fuel, ins.r2, exec.fuel_on) {
                    exec.pc -= 1;
                    inst.fuel_remaining = exec.fuel;
                    exec.last_inst_fuel = exec.fuel;
                    return StepEvent { kind: StepKind.OutOfFuel, trap: TrapCode.OutOfFuel, .. };
                }
                let cnt: i64 = ins.r0;
                let src_base = abs_fp + ins.r1;
                if exec.csp <= 0 {
                    guard copy_v128_regs(inst, exec.base_fp, src_base, cnt) else {
                        return fail_exec(exec, TrapCode.ValueStackExhausted);
                    }
                    inst.fuel_remaining = exec.fuel;
                    exec.last_inst_fuel = exec.fuel;
                    exec.active = false;
                    return StepEvent { kind: StepKind.Done, .. };
                }
                exec.csp -= 1;
                let fidx = exec.base_csp + exec.csp;
                guard fidx >= 0 && fidx < inst.fast_frames.len else {
                    return fail_exec(exec, TrapCode.CallStackExhausted);
                }
                let fr = inst.fast_frames[fidx];
                let dst_base = exec.base_fp + fr.prev_fp + fr.ret_slot;
                guard copy_v128_regs(inst, dst_base, src_base, cnt) else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                exec.fp = fr.prev_fp;
                exec.pc = fr.return_pc;
            },
            I32Popcnt, I64Popcnt => {
                guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
                    return fail_exec(exec, TrapCode.ValueStackExhausted);
                }
                let fregs = inst.regs[abs_fp..f_end];
                guard fregs.len == MAX_FRAME_SLOTS else { return fail_exec(exec, TrapCode.ValueStackExhausted); }
                fregs[ins.r0] = if ins.op == IrOp.I32Popcnt {
                    popcount(fregs[ins.r1] as! u32) as! u64
                } else {
                    popcount(fregs[ins.r1]) as! u64
                };
            },
            _ => { return fail_exec(exec, TrapCode.UnsupportedOpcode); },
        }
    }
    exec.active = false;
    return StepEvent { kind: StepKind.Done, .. };
}

fn copy_v128_regs(inst: Instance&, dst_base: i64, src_base: i64, cnt: i64) -> bool {
    guard cnt >= 0 && src_base >= 0 && dst_base >= 0 else { return false; }
    let src_end = src_base + cnt;
    let dst_end = dst_base + cnt;
    guard src_base <= src_end && src_end <= inst.regs.len && dst_base <= dst_end && dst_end <= inst.regs.len else {
        return false;
    }
    guard src_end <= inst.v128_hi.len && dst_end <= inst.v128_hi.len else { return false; }
    if cnt > 0 && dst_base != src_base {
        inst.regs[dst_base..dst_end].move_from(inst.regs[src_base..src_end]);
        guard src_base >= 0 && src_base <= src_end && src_end <= inst.v128_hi.len
            && dst_base >= 0 && dst_base <= dst_end && dst_end <= inst.v128_hi.len
        else {
            return false;
        }
        inst.v128_hi[dst_base..dst_end].move_from(inst.v128_hi[src_base..src_end]);
    }
    return true;
}

// Advances a Sans-IO execution cursor using the register-IR interpreter backend.
inline fn step(inst: Instance&, mod: const Module&, exec: ExecState&) -> StepEvent {
    let empty_pc: u32[..1] = [];
    let ev = step_exec(inst, mod, exec, 0, empty_pc[..]);
    if ev.kind == StepKind.Trap {
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
    }
    return ev;
}

// Default WASI Preview 1 driver built purely on top of Sans-IO `begin_call` / `step`.
fn execute_ir_entry(inst: Instance&, mod: const Module&, raw_func_idx: u32) -> TrapCode {
    var exec = ExecState { .. };
    let tr_b = begin_call(inst, mod, raw_func_idx, exec);
    guard tr_b == TrapCode.None else { return tr_b; }
    while true {
        let ev = step(inst, mod, exec);
        match ev.kind {
            Done => { return TrapCode.None; },
            Trap => { return ev.trap; },
            OutOfFuel => { return TrapCode.OutOfFuel; },
            HostCall => {
                let tr_i = dispatch_import_regs(inst, mod, ev.import_idx, ev.args_base);
                guard tr_i == TrapCode.None else { return tr_i; }
            },
            MemoryGrow => { complete_memory_grow_event(inst, ev); },
        }
    }
    return TrapCode.None;
}

// Stack-bridge entrypoint executing a function with arguments/results passed on `inst.vs`.
fn execute_function(inst: Instance&, mod: const Module&, raw_func_idx: u32) -> TrapCode {
    let type_idx: i64 = if raw_func_idx < mod.import_func_count {
        let ii: i64 = raw_func_idx;
        guard ii < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
        mod.import_funcs[ii].type_idx
    } else {
        let ii: i64 = raw_func_idx - mod.import_func_count;
        guard ii < mod.funcs.len else { return TrapCode.InvalidFunctionIndex; }
        mod.funcs[ii].type_idx
    };
    guard type_idx < mod.types.len else { return TrapCode.InvalidTypeIndex; }
    let ft = mod.types[type_idx];
    let p_cnt: i64 = ft.param_len;
    let r_cnt: i64 = ft.result_len;

    let tr_cap = ensure_reg_capacity(inst, mod, max(max(p_cnt, r_cnt), 16), 0);
    guard tr_cap == TrapCode.None else { return tr_cap; }

    for k in p_cnt {
        let p = p_cnt - 1 - k;
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        if p < inst.regs.len { inst.regs[p] = v.bits; }
        if mod.uses_v128 && p < inst.v128_hi.len { inst.v128_hi[p] = v.bits_hi; }
    }

    let tr = execute_ir_entry(inst, mod, raw_func_idx);
    guard tr == TrapCode.None else { return tr; }

    let rs_i: i64 = ft.result_start;
    let rs_e = rs_i + r_cnt;
    guard rs_i >= 0 && rs_i <= rs_e && rs_e <= mod.type_vals.len && r_cnt <= inst.regs.len else {
        return TrapCode.ValueStackExhausted;
    }
    for vt, i in mod.type_vals[rs_i..rs_e] {
        let hi = if vt == ValType.V128 && mod.uses_v128 && i < inst.v128_hi.len { inst.v128_hi[i] } else { 0 };
        let tp = push(inst.vs, Val { kind: vt, bits: inst.regs[i], bits_hi: hi });
        guard tp == TrapCode.None else { return tp; }
    }
    return TrapCode.None;
}
