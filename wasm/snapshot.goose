// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Deterministic WebAssembly instance snapshots, instant post-trap rollback, and pre-warmed fork.
// All arenas are caller-owned and reused in place so repeated snapshot/restore cycles run in O(1) memory.
namespace gosling;

import std;
import .types;
import .memory;
import .table;
import .wasi;
import .state;

// Reusable caller-owned snapshot of a sandboxed `Instance`.
// Captures all linear memories, all tables, globals, segment drop flags, fuel, WASI, and VFS state.
root struct InstanceSnapshot {
    limits:         SandboxLimits     = SandboxLimits { .. },
    mem:            Memory            = Memory { .. },
    mem1:           Memory            = Memory { .. },
    mem2:           Memory            = Memory { .. },
    mem3:           Memory            = Memory { .. },
    tbl:            Table             = Table { .. },
    tbl1:           Table             = Table { .. },
    tbl2:           Table             = Table { .. },
    tbl3:           Table             = Table { .. },
    ext_mems:       ExtMemDesc[>..]   = [],
    ext_mem_bytes:  u8[>..]           = [],
    ext_tbls:       ExtTableDesc[>..] = [],
    ext_tbl_elems:  u32[>..]          = [],
    exn_objs:       ExnObject[>..]    = [],
    exn_vals:       u64[>..]          = [],
    exn_vals_hi:    u64[>..]          = [],
    globals:        u64[>..]          = [],
    globals_hi:     u64[>..]          = [],
    data_dropped:   bool[>..]         = [],
    elem_dropped:   bool[>..]         = [],
    wasi:           WasiContext       = WasiContext { .. },
    vfs:            WasiVfs           = WasiVfs { .. },
    fuel_remaining: u64               = 0,
    fuel_enabled:   bool              = true,
    valid:          bool              = false,
}

fn copy_memory_state(dst: Memory&, src: const Memory&) {
    dst.pages = src.pages;
    dst.max_pages = src.max_pages;
    dst.has_max = src.has_max;
    dst.is_shared = src.is_shared;
    dst.hard_max_pages = src.hard_max_pages;
    dst.byte_length = src.byte_length;
    let n = src.bytes.len;
    if dst.bytes.len != n { dst.bytes.resize(n, 0); }
    if n > 0 && n <= dst.bytes.len && n <= src.bytes.len { dst.bytes[0..n].move_from(src.bytes[0..n]); }
}

fn copy_table_state(dst: Table&, src: const Table&) {
    dst.elem_type = src.elem_type;
    dst.size = src.size;
    dst.max_size = src.max_size;
    dst.has_max = src.has_max;
    dst.hard_max = src.hard_max;
    let n = src.elements.len;
    if dst.elements.len != n { dst.elements.resize(n, TABLE_UNINITIALIZED); }
    if n > 0 && n <= dst.elements.len && n <= src.elements.len { dst.elements[0..n].move_from(src.elements[0..n]); }
}

fn copy_u64_arena(dst: u64[>..]&, src: const u64[:]) {
    let n = src.len;
    if dst.len != n { dst.resize(n, 0); }
    if n > 0 && n <= dst.len && n <= src.len { dst[0..n].move_from(src[0..n]); }
}

fn copy_bool_arena(dst: bool[>..]&, src: const bool[:]) {
    let n = src.len;
    if dst.len != n { dst.resize(n, false); }
    if n > 0 && n <= dst.len && n <= src.len { dst[0..n].move_from(src[0..n]); }
}

fn copy_u8_arena(dst: u8[>..]&, src: const u8[:]) {
    let n = src.len;
    if dst.len != n { dst.resize(n, 0); }
    if n > 0 && n <= dst.len && n <= src.len { dst[0..n].move_from(src[0..n]); }
}

fn copy_u32_arena(dst: u32[>..]&, src: const u32[:]) {
    let n = src.len;
    if dst.len != n { dst.resize(n, 0); }
    if n > 0 && n <= dst.len && n <= src.len { dst[0..n].move_from(src[0..n]); }
}

fn copy_ext_mems(dst: ExtMemDesc[>..]&, src: const ExtMemDesc[:]) {
    let n = src.len;
    if dst.len != n { dst.resize(n, ExtMemDesc { .. }); }
    if n > 0 && n <= dst.len && n <= src.len { dst[0..n].move_from(src[0..n]); }
}

fn copy_ext_tbls(dst: ExtTableDesc[>..]&, src: const ExtTableDesc[:]) {
    let n = src.len;
    if dst.len != n { dst.resize(n, ExtTableDesc { .. }); }
    if n > 0 && n <= dst.len && n <= src.len { dst[0..n].move_from(src[0..n]); }
}

fn copy_exn_objs(dst: ExnObject[>..]&, src: const ExnObject[:]) {
    let n = src.len;
    if dst.len != n { dst.resize(n, ExnObject { .. }); }
    if n > 0 && n <= dst.len && n <= src.len { dst[0..n].move_from(src[0..n]); }
}

fn copy_vfs_state(dst: WasiVfs&, src: const WasiVfs&) {
    dst.max_bytes = src.max_bytes;
    dst.next_inode = src.next_inode;
    dst.next_fd = src.next_fd;
    dst.preopens = src.preopens;
    dst.files = src.files;
    dst.open_fds = src.open_fds;
    let n = src.data.len;
    if dst.data.len != n { dst.data.resize(n, 0); }
    if n > 0 && n <= dst.data.len && n <= src.data.len { dst.data[0..n].move_from(src.data[0..n]); }
}

// Captures a deterministic snapshot of `inst` into `snap`, reusing `snap`'s arenas in place.
// Returns `false` if `inst` has not been instantiated.
fn snapshot_instance(snap: InstanceSnapshot&, inst: const Instance&) -> bool {
    guard inst.is_instantiated else {
        snap.valid = false;
        return false;
    }
    snap.limits = inst.limits;
    copy_memory_state(snap.mem, inst.mem);
    copy_memory_state(snap.mem1, inst.mem1);
    copy_memory_state(snap.mem2, inst.mem2);
    copy_memory_state(snap.mem3, inst.mem3);
    copy_table_state(snap.tbl, inst.tbl);
    copy_table_state(snap.tbl1, inst.tbl1);
    copy_table_state(snap.tbl2, inst.tbl2);
    copy_table_state(snap.tbl3, inst.tbl3);
    copy_ext_mems(snap.ext_mems, inst.ext_mems[..]);
    copy_u8_arena(snap.ext_mem_bytes, inst.ext_mem_bytes[..]);
    copy_ext_tbls(snap.ext_tbls, inst.ext_tbls[..]);
    copy_u32_arena(snap.ext_tbl_elems, inst.ext_tbl_elems[..]);
    copy_exn_objs(snap.exn_objs, inst.exn_objs[..]);
    copy_u64_arena(snap.exn_vals, inst.exn_vals[..]);
    copy_u64_arena(snap.exn_vals_hi, inst.exn_vals_hi[..]);
    copy_u64_arena(snap.globals, inst.globals[..]);
    copy_u64_arena(snap.globals_hi, inst.globals_hi[..]);
    copy_bool_arena(snap.data_dropped, inst.data_dropped[..]);
    copy_bool_arena(snap.elem_dropped, inst.elem_dropped[..]);
    snap.wasi = inst.wasi;
    copy_vfs_state(snap.vfs, inst.vfs);
    snap.fuel_remaining = inst.fuel_remaining;
    snap.fuel_enabled = inst.fuel_enabled;
    snap.valid = true;
    return true;
}

// Rolls back `inst` to the exact deterministic state captured in `snap`.
// Safe to call immediately after a trap (`Unreachable`, `OutOfFuel`, `MemoryOutOfBounds`, etc.).
fn restore_instance(inst: Instance&, snap: const InstanceSnapshot&) -> bool {
    guard snap.valid else { return false; }
    inst.limits = snap.limits;
    copy_memory_state(inst.mem, snap.mem);
    copy_memory_state(inst.mem1, snap.mem1);
    copy_memory_state(inst.mem2, snap.mem2);
    copy_memory_state(inst.mem3, snap.mem3);
    copy_table_state(inst.tbl, snap.tbl);
    copy_table_state(inst.tbl1, snap.tbl1);
    copy_table_state(inst.tbl2, snap.tbl2);
    copy_table_state(inst.tbl3, snap.tbl3);
    copy_ext_mems(inst.ext_mems, snap.ext_mems[..]);
    copy_u8_arena(inst.ext_mem_bytes, snap.ext_mem_bytes[..]);
    copy_ext_tbls(inst.ext_tbls, snap.ext_tbls[..]);
    copy_u32_arena(inst.ext_tbl_elems, snap.ext_tbl_elems[..]);
    copy_exn_objs(inst.exn_objs, snap.exn_objs[..]);
    copy_u64_arena(inst.exn_vals, snap.exn_vals[..]);
    copy_u64_arena(inst.exn_vals_hi, snap.exn_vals_hi[..]);
    copy_u64_arena(inst.globals, snap.globals[..]);
    copy_u64_arena(inst.globals_hi, snap.globals_hi[..]);
    copy_bool_arena(inst.data_dropped, snap.data_dropped[..]);
    copy_bool_arena(inst.elem_dropped, snap.elem_dropped[..]);
    inst.wasi = snap.wasi;
    copy_vfs_state(inst.vfs, snap.vfs);
    inst.fuel_remaining = snap.fuel_remaining;
    inst.fuel_enabled = snap.fuel_enabled;
    inst.vs.top = 0;
    inst.vs.max_cap = max(snap.limits.max_value_stack, 1);
    inst.is_instantiated = true;
    return true;
}

fn clamp_table_limit(t: Table&, hard_max: u32) {
    t.hard_max = hard_max;
    t.max_size = if t.has_max { min(t.max_size, hard_max) } else { hard_max };
}

fn clamp_memory_limit(m: Memory&, cap_pages: u32) {
    m.hard_max_pages = cap_pages;
    m.max_pages = if m.has_max { min(m.max_pages, cap_pages) } else { cap_pages };
}

// Clones a live pre-initialized `Instance` directly into `dst` under `limits`.
// Fails closed if `src` is not instantiated or exceeds `limits.max_memory_pages` / `max_table_elements`.
fn fork_instance(
    dst:    Instance&,
    src:    const Instance&,
    limits: SandboxLimits = SandboxLimits { .. },
) -> bool {
    guard src.is_instantiated else { return false; }
    let cap_pages = min(limits.max_memory_pages, WASM_MAX_32BIT_PAGES);
    guard src.mem.pages <= cap_pages
        && src.mem1.pages <= cap_pages
        && src.mem2.pages <= cap_pages
        && src.mem3.pages <= cap_pages
    else {
        return false;
    }
    guard src.tbl.size <= limits.max_table_elements
        && src.tbl1.size <= limits.max_table_elements
        && src.tbl2.size <= limits.max_table_elements
        && src.tbl3.size <= limits.max_table_elements
    else {
        return false;
    }

    for &em in src.ext_mems {
        guard em.pages <= cap_pages else { return false; }
    }
    for &et in src.ext_tbls {
        guard et.size <= limits.max_table_elements else { return false; }
    }

    dst.limits = limits;
    copy_memory_state(dst.mem, src.mem);
    copy_memory_state(dst.mem1, src.mem1);
    copy_memory_state(dst.mem2, src.mem2);
    copy_memory_state(dst.mem3, src.mem3);
    clamp_memory_limit(dst.mem, cap_pages);
    clamp_memory_limit(dst.mem1, cap_pages);
    clamp_memory_limit(dst.mem2, cap_pages);
    clamp_memory_limit(dst.mem3, cap_pages);
    copy_ext_mems(dst.ext_mems, src.ext_mems[..]);
    copy_u8_arena(dst.ext_mem_bytes, src.ext_mem_bytes[..]);
    for &em in dst.ext_mems {
        em.hard_max_pages = cap_pages;
        em.max_pages = if em.has_max { min(em.max_pages, cap_pages) } else { cap_pages };
    }

    copy_table_state(dst.tbl, src.tbl);
    copy_table_state(dst.tbl1, src.tbl1);
    copy_table_state(dst.tbl2, src.tbl2);
    copy_table_state(dst.tbl3, src.tbl3);
    clamp_table_limit(dst.tbl, limits.max_table_elements);
    clamp_table_limit(dst.tbl1, limits.max_table_elements);
    clamp_table_limit(dst.tbl2, limits.max_table_elements);
    clamp_table_limit(dst.tbl3, limits.max_table_elements);
    copy_ext_tbls(dst.ext_tbls, src.ext_tbls[..]);
    copy_u32_arena(dst.ext_tbl_elems, src.ext_tbl_elems[..]);
    for &et in dst.ext_tbls {
        et.hard_max = limits.max_table_elements;
        et.max_size = if et.has_max { min(et.max_size, limits.max_table_elements) } else { limits.max_table_elements };
    }

    copy_u64_arena(dst.globals, src.globals[..]);
    copy_u64_arena(dst.globals_hi, src.globals_hi[..]);
    copy_exn_objs(dst.exn_objs, src.exn_objs[..]);
    copy_u64_arena(dst.exn_vals, src.exn_vals[..]);
    copy_u64_arena(dst.exn_vals_hi, src.exn_vals_hi[..]);
    copy_bool_arena(dst.data_dropped, src.data_dropped[..]);
    copy_bool_arena(dst.elem_dropped, src.elem_dropped[..]);
    dst.wasi = src.wasi;
    copy_vfs_state(dst.vfs, src.vfs);
    dst.fuel_enabled = limits.enable_fuel;
    dst.fuel_remaining = limits.initial_fuel;
    dst.vs.top = 0;
    dst.vs.max_cap = max(limits.max_value_stack, 1);
    dst.is_instantiated = true;
    return true;
}
