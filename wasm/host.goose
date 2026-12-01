// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Declarative Vulkan-style Sans-IO Host Linker (`HostRouter`, `HostBindingTable`)
// and typed guest-memory / register ABI helpers composable with `step()` and `jit_step()`.
// Holds zero global mutable state; all routing slabs are explicitly caller-owned.
namespace gosling;

import std;
import binary;
import .types;
import .memory;
import .module;
import .state;

const HOST_HANDLER_UNBOUND:    u32 = 0xFFFFFFFF;
const HOST_ROUTER_DEFAULT_MAX: i64 = 256;

struct HostRoute {
    module_name: u8[..64]      = [],
    field_name:  u8[..64]      = [],
    name_hash:   u32           = 0,
    handler_id:  u32           = HOST_HANDLER_UNBOUND,
    has_sig:     bool          = false,
    params:      ValType[..12] = [],
    results:     ValType[..4]  = [],
}

// Caller-owned declarative import router mapping `(module_name, field_name)` to a `u32` handler ID.
struct HostRouter {
    max_routes: i64            = HOST_ROUTER_DEFAULT_MAX,
    routes:     HostRoute[>..] = [],
}

// Per-module pre-resolved import dispatch table (`import_idx -> handler_id`) for O(1) lookup.
struct HostBindingTable {
    handler_ids: u32[>..] = [],
}

// FNV-1a 32-bit hash over `(module_name, 0x00, field_name)` for fast route matching.
checkfree inline fn hash_host_route(module_name: const u8[:], field_name: const u8[:]) -> u32 {
    var h: u32 = 0x811C9DC5;
    for b in module_name {
        h ^= b;
        h *= 0x01000193;
    }
    h ^= 0;
    h *= 0x01000193;
    for b in field_name {
        h ^= b;
        h *= 0x01000193;
    }
    return h;
}

// Clears all registered routes while retaining the backing data-stack capacity for reuse.
fn host_router_reset(router: HostRouter&) {
    if router.routes.len > 0 { router.routes.clear(); }
}

// Registers or updates a `(module_name, field_name) -> handler_id` route.
// Rejects `HOST_HANDLER_UNBOUND`, empty or >64-byte names, or capacity overflow beyond `max_routes`.
fn host_router_register(
    router:      HostRouter&,
    module_name: const u8[:],
    field_name:  const u8[:],
    handler_id:  u32,
) -> bool {
    guard handler_id != HOST_HANDLER_UNBOUND else { return false; }
    guard module_name.len > 0 && module_name.len <= 64 else { return false; }
    guard field_name.len > 0 && field_name.len <= 64 else { return false; }

    let h = hash_host_route(module_name, field_name);
    for &r in router.routes {
        if r.name_hash == h && r.module_name[..] == module_name && r.field_name[..] == field_name {
            r.handler_id = handler_id;
            r.has_sig = false;
            r.params.clear();
            r.results.clear();
            return true;
        }
    }

    guard router.routes.len < router.max_routes else { return false; }
    var route = HostRoute { name_hash: h, handler_id: handler_id, .. };
    route.module_name.append(module_name);
    route.field_name.append(field_name);
    router.routes.push(route);
    return true;
}

// Registers a route with an enforced Wasm function signature (`params -> results`).
// `bind_module_imports` rejects guest imports whose declared signature differs from the registered types.
fn host_router_register_typed(
    router:      HostRouter&,
    module_name: const u8[:],
    field_name:  const u8[:],
    handler_id:  u32,
    params:      const ValType[:],
    results:     const ValType[:],
) -> bool {
    guard handler_id != HOST_HANDLER_UNBOUND else { return false; }
    guard module_name.len > 0 && module_name.len <= 64 else { return false; }
    guard field_name.len > 0 && field_name.len <= 64 else { return false; }
    guard params.len <= 12 && results.len <= 4 else { return false; }

    let h = hash_host_route(module_name, field_name);
    for &r in router.routes {
        if r.name_hash == h && r.module_name[..] == module_name && r.field_name[..] == field_name {
            r.handler_id = handler_id;
            r.has_sig = true;
            r.params.clear();
            r.params.append(params);
            r.results.clear();
            r.results.append(results);
            return true;
        }
    }

    guard router.routes.len < router.max_routes else { return false; }
    var route = HostRoute { name_hash: h, handler_id: handler_id, has_sig: true, .. };
    route.module_name.append(module_name);
    route.field_name.append(field_name);
    route.params.append(params);
    route.results.append(results);
    router.routes.push(route);
    return true;
}

// Checks whether a module's imported function `import_idx` has exact signature `(exp_params) -> (exp_results)`.
checkfree fn host_check_import_sig(
    mod:         const Module&,
    import_idx:  u32,
    exp_params:  const ValType[:],
    exp_results: const ValType[:],
) -> bool {
    let ii: i64 = import_idx;
    guard ii >= 0 && ii < mod.import_funcs.len else { return false; }
    let ti: i64 = mod.import_funcs[ii].type_idx;
    guard ti >= 0 && ti < mod.types.len else { return false; }
    let ft = mod.types[ti];
    let p_len: i64 = ft.param_len;
    let r_len: i64 = ft.result_len;
    guard p_len == exp_params.len && r_len == exp_results.len else { return false; }
    let ps: i64 = ft.param_start;
    let pe = ps + p_len;
    let rs: i64 = ft.result_start;
    let re = rs + r_len;
    guard ps >= 0 && ps <= pe && pe <= mod.type_vals.len && pe <= mod.type_quals.len
        && rs >= 0 && rs <= re && re <= mod.type_vals.len && re <= mod.type_quals.len
    else {
        return false;
    }
    guard mod.type_vals[ps..pe] == exp_params && mod.type_vals[rs..re] == exp_results else { return false; }
    for q in mod.type_quals[ps..pe] {
        if q != 0 { return false; }
    }
    for q in mod.type_quals[rs..re] {
        if q != 0 { return false; }
    }
    return true;
}

// Resolves `(module_name, field_name)` to its registered `handler_id`.
fn host_router_resolve(
    router:      const HostRouter&,
    module_name: const u8[:],
    field_name:  const u8[:],
) -> u32, bool {
    let h = hash_host_route(module_name, field_name);
    for &r in router.routes {
        if r.name_hash == h && r.module_name[..] == module_name && r.field_name[..] == field_name {
            return r.handler_id, true;
        }
    }
    return HOST_HANDLER_UNBOUND, false;
}

// Resolves all function imports of `mod` against `router` into `table` once at link time.
// Returns `(bound_count, all_bound)` so callers can require strict linking or fall back to WASI.
fn bind_module_imports(
    router: const HostRouter&,
    mod:    const Module&,
    table:  HostBindingTable&,
) -> i64, bool {
    if table.handler_ids.len > 0 { table.handler_ids.clear(); }
    var bound: i64 = 0;
    var all_bound = true;
    for &imp, imp_i in mod.import_funcs {
        let h = hash_host_route(imp.module_name[..], imp.field_name[..]);
        var matched = false;
        var matched_id = HOST_HANDLER_UNBOUND;
        for &r in router.routes {
            if r.name_hash == h && r.module_name[..] == imp.module_name[..] && r.field_name[..] == imp.field_name[..] {
                if !r.has_sig || host_check_import_sig(mod, imp_i as! u32, r.params[..], r.results[..]) {
                    matched = true;
                    matched_id = r.handler_id;
                }
                break;
            }
        }
        if matched {
            table.handler_ids.push(matched_id);
            bound += 1;
        } else {
            table.handler_ids.push(HOST_HANDLER_UNBOUND);
            all_bound = false;
        }
    }
    return bound, all_bound;
}

// O(1) bounds-checked lookup of the pre-bound `handler_id` for `ev.import_idx`.
checkfree fn host_lookup_handler(table: const HostBindingTable&, import_idx: u32) -> u32, bool {
    let idx: i64 = import_idx;
    guard idx >= 0 && idx < table.handler_ids.len else { return HOST_HANDLER_UNBOUND, false; }
    let id = table.handler_ids[idx];
    return id, id != HOST_HANDLER_UNBOUND;
}

// ---- Typed Host Register ABI Helpers ---------------------------------------

checkfree fn host_arg_i32(inst: const Instance&, args_base: i64, idx: i64) -> i32, bool {
    guard args_base >= 0 && idx >= 0 && args_base <= inst.regs.len && idx < inst.regs.len - args_base else {
        return 0, false;
    }
    let slot = args_base + idx;
    guard slot >= 0 && slot < inst.regs.len else { return 0, false; }
    return (inst.regs[slot] as! u32) as! i32, true;
}

checkfree fn host_arg_i64(inst: const Instance&, args_base: i64, idx: i64) -> i64, bool {
    guard args_base >= 0 && idx >= 0 && args_base <= inst.regs.len && idx < inst.regs.len - args_base else {
        return 0, false;
    }
    let slot = args_base + idx;
    guard slot >= 0 && slot < inst.regs.len else { return 0, false; }
    return inst.regs[slot] as! i64, true;
}

checkfree fn host_arg_f32(inst: const Instance&, args_base: i64, idx: i64) -> f32, bool {
    guard args_base >= 0 && idx >= 0 && args_base <= inst.regs.len && idx < inst.regs.len - args_base else {
        return 0.0, false;
    }
    let slot = args_base + idx;
    guard slot >= 0 && slot < inst.regs.len else { return 0.0, false; }
    return binary::f32_of_bits(inst.regs[slot] as! u32), true;
}

checkfree fn host_arg_f64(inst: const Instance&, args_base: i64, idx: i64) -> f64, bool {
    guard args_base >= 0 && idx >= 0 && args_base <= inst.regs.len && idx < inst.regs.len - args_base else {
        return 0.0, false;
    }
    let slot = args_base + idx;
    guard slot >= 0 && slot < inst.regs.len else { return 0.0, false; }
    return binary::f64_of_bits(inst.regs[slot]), true;
}

checkfree inline fn host_ret_i32(inst: Instance&, args_base: i64, val: i32, ret_idx: i64 = 0) -> bool {
    guard args_base >= 0 && ret_idx >= 0 && args_base <= inst.regs.len && ret_idx < inst.regs.len - args_base else {
        return false;
    }
    let slot = args_base + ret_idx;
    guard slot >= 0 && slot < inst.regs.len else { return false; }
    inst.regs[slot] = val as! u32;
    return true;
}

checkfree inline fn host_ret_i64(inst: Instance&, args_base: i64, val: i64, ret_idx: i64 = 0) -> bool {
    guard args_base >= 0 && ret_idx >= 0 && args_base <= inst.regs.len && ret_idx < inst.regs.len - args_base else {
        return false;
    }
    let slot = args_base + ret_idx;
    guard slot >= 0 && slot < inst.regs.len else { return false; }
    inst.regs[slot] = val as! u64;
    return true;
}

checkfree inline fn host_ret_f32(inst: Instance&, args_base: i64, val: f32, ret_idx: i64 = 0) -> bool {
    guard args_base >= 0 && ret_idx >= 0 && args_base <= inst.regs.len && ret_idx < inst.regs.len - args_base else {
        return false;
    }
    let slot = args_base + ret_idx;
    guard slot >= 0 && slot < inst.regs.len else { return false; }
    inst.regs[slot] = binary::bits_of_f32(val);
    return true;
}

checkfree inline fn host_ret_f64(inst: Instance&, args_base: i64, val: f64, ret_idx: i64 = 0) -> bool {
    guard args_base >= 0 && ret_idx >= 0 && args_base <= inst.regs.len && ret_idx < inst.regs.len - args_base else {
        return false;
    }
    let slot = args_base + ret_idx;
    guard slot >= 0 && slot < inst.regs.len else { return false; }
    inst.regs[slot] = binary::bits_of_f64(val);
    return true;
}

// ---- Bounds-Checked Guest Linear Memory Helpers ----------------------------

// Returns a zero-copy read-only slice `[ptr .. ptr + len)` from guest linear memory.
checkfree fn guest_read_slice(inst: const Instance&, ptr: u32, len: u32) -> const u8[:], bool {
    let a = ptr as u64;
    let n = len as u64;
    guard check_bounds(inst.mem, a, n) else { return "", false; }
    let start = a as i64;
    let end = (a + n) as i64;
    guard start >= 0 && start <= end && end <= inst.mem.bytes.len else { return "", false; }
    return inst.mem.bytes[start..end], true;
}

// Copies `data` into guest linear memory at `ptr`. Fails closed with zero mutation if OOB.
checkfree fn guest_write_bytes(inst: Instance&, ptr: u32, data: const u8[:]) -> bool {
    guard data.len >= 0 else { return false; }
    let a = ptr as u64;
    let n = data.len as u64;
    guard check_bounds(inst.mem, a, n) else { return false; }
    let start = a as i64;
    let end = start + data.len;
    guard start >= 0 && start <= end && end <= inst.mem.bytes.len else { return false; }
    if data.len > 0 {
        inst.mem.bytes[start..end].move_from(data);
    }
    return true;
}

// Reads a NUL-terminated C string from guest linear memory scanning at most `max_len` bytes.
// Fails closed (`"", false`) if `ptr` is OOB or no NUL byte appears within `max_len` bytes.
//
// Example:
//   mem[64..70] = "hello\0", guest_read_cstr(inst, 64, 16) -> "hello", true
//   mem[64..70] = "hello\0", guest_read_cstr(inst, 64, 5)  -> "", false
checkfree fn guest_read_cstr(inst: const Instance&, ptr: u32, max_len: u32) -> const u8[:], bool {
    let start: i64 = ptr;
    let mem_len = inst.mem.bytes.len;
    guard start >= 0 && start <= mem_len else { return "", false; }
    let avail = mem_len - start;
    let scan_len = min(max_len as i64, avail);
    let end = start + scan_len;
    guard start <= end && end <= mem_len else { return "", false; }
    let window = inst.mem.bytes[start..end];
    for b, i in window {
        if b == 0 {
            return window[0..i], true;
        }
    }
    return "", false;
}
