// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly instance lifecycle, segment initialization, and export dispatch.
// Strictly adheres to W3C WebAssembly Core Specification Section 4.5.
namespace gosling;

import std;
import wasm.types;
import wasm.memory;
import wasm.table;
import wasm.stack;
import wasm.module;
import wasm.wasi;
import wasm.interp;

struct Instance {
    vm: VM = VM { .. },
    is_instantiated: bool = false,
}

fn instantiate(mod: Module) -> Instance, TrapCode {
    var inst = Instance {
        vm: new_vm(mod),
        is_instantiated: false,
    };

    // Initialize linear memory with data segments
    for i in inst.vm.mod.data_segments.len {
        let seg = inst.vm.mod.data_segments[i];
        if !seg.is_passive {
            let trap_d = memory_init(inst.vm.mem, seg.offset, seg.bytes);
            guard trap_d == TrapCode.None else { return inst, trap_d; }
        }
    }

    // Initialize function table with element segments
    for i in inst.vm.mod.elem_segments.len {
        let seg = inst.vm.mod.elem_segments[i];
        if !seg.is_passive {
            let trap_e = table_init(inst.vm.tbl, seg.offset, seg.func_indices[..]);
            guard trap_e == TrapCode.None else { return inst, trap_e; }
        }
    }

    // Execute start function if present
    if inst.vm.mod.start_func_idx >= 0 {
        let trap_s = execute_function(inst.vm, inst.vm.mod.start_func_idx as! u32);
        guard trap_s == TrapCode.None else { return inst, trap_s; }
    }

    inst.is_instantiated = true;
    return inst, TrapCode.None;
}

// Calls an exported function by name with arguments and returns up to 8 result values
fn call(inst: Instance&, export_name: const u8[:], args: const Val[:]) -> Val[..8], TrapCode {
    var results: Val[..8] = [];
    guard inst.is_instantiated else {
        return results, TrapCode.HostTrap;
    }

    let exp, ok = find_export(inst.vm.mod, export_name);
    guard ok else {
        return results, TrapCode.InvalidFunctionIndex;
    }
    guard exp.kind == ExternalKind.Function else {
        return results, TrapCode.InvalidFunctionIndex;
    }

    let initial_vs_top = inst.vm.vs.top;
    var succeeded = false;
    defer if !succeeded {
        reset(inst.vm.vs, initial_vs_top);
    }

    // Push arguments onto value stack
    for i in args.len {
        let t_push = push(inst.vm.vs, args[i]);
        guard t_push == TrapCode.None else { return results, t_push; }
    }

    let trap_exec = execute_function(inst.vm, exp.index);
    guard trap_exec == TrapCode.None else { return results, trap_exec; }

    // Collect results from value stack
    let return_arity = if exp.index < inst.vm.mod.import_func_count {
        0
    } else {
        let internal_idx = (exp.index - inst.vm.mod.import_func_count) as! i64;
        let fn_body = inst.vm.mod.funcs[internal_idx];
        inst.vm.mod.types[fn_body.type_idx].results.len
    };

    var r_idx = return_arity - 1;
    var temp_results: Val[8] = [Val { .. }; 8];
    while r_idx >= 0 {
        let val, t_pop = pop(inst.vm.vs);
        guard t_pop == TrapCode.None else { return results, t_pop; }
        temp_results[r_idx] = val;
        r_idx -= 1;
    }

    for i in return_arity {
        results.push(temp_results[i]);
    }

    succeeded = true;
    return results, TrapCode.None;
}

// Looks up an exported global's current runtime value
fn get_export_global(inst: const Instance&, export_name: const u8[:]) -> Val, bool {
    let exp, ok = find_export(inst.vm.mod, export_name);
    guard ok && exp.kind == ExternalKind.Global else {
        return Val { .. }, false;
    }
    guard exp.index < inst.vm.globals_count else {
        return Val { .. }, false;
    }
    return inst.vm.globals[exp.index as! i64], true;
}

// Inspects memory slice
fn get_memory_slice(inst: const Instance&, addr: u32, count: u32) -> const u8[:], bool {
    guard check_bounds(inst.vm.mem, addr, count) else {
        return "", false;
    }
    let start = addr as! i64;
    let end = (addr + count) as! i64;
    return inst.vm.mem.bytes[start..end], true;
}

// Accesses captured stdout from WASI fd_write
fn captured_stdout(inst: const Instance&) -> const u8[:] {
    return inst.vm.wasi_ctx.captured_stdout[..];
}

// Accesses captured stderr from WASI fd_write
fn captured_stderr(inst: const Instance&) -> const u8[:] {
    return inst.vm.wasi_ctx.captured_stderr[..];
}
