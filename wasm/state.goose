// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Mutable WebAssembly sandbox execution state and shared scalar helpers.
// Decoupled from immutable validated `Module` blueprints and interpreter loops.
namespace gosling;

import std;
import binary;
import core.math;
import .types;
import .opcodes;
import .ir;
import .memory;
import .table;
import .stack;
import .module;
import .wasi;

const RUN_DONE:            u8 = 0;
const RUN_TRAP:            u8 = 1;
const RUN_COLD:            u8 = 2;
const RUN_GROW_REGS:       u8 = 3;
const RUN_INIT_REF_LOCALS: u8 = 4;

// Sans-IO step result yielded back to the caller-controlled host loop.
enum StepKind {
    Done,
    Trap,
    HostCall,
    OutOfFuel,
    MemoryGrow,
}

struct StepEvent {
    kind:          StepKind = StepKind.Done,
    trap:          TrapCode = TrapCode.None,
    import_idx:    u32      = 0,
    args_base:     i64      = 0,
    grow_delta:    u32      = 0,
    grow_delta64:  u64      = 0,
    grow_is_mem64: bool     = false,
    grow_dst:      i64      = 0,
    grow_mem_idx:  u32      = 0,
}

// Resumable Sans-IO execution cursor. Isolates `base_fp` and `base_csp` for re-entrant calls.
struct ExecState {
    pc:              i64  = 0,
    fp:              i64  = 0,
    csp:             i64  = 0,
    base_fp:         i64  = 0,
    base_csp:        i64  = 0,
    fuel:            u64  = 0,
    last_inst_fuel:  u64  = 0,
    fuel_on:         bool = true,
    intercept_grow:  bool = false,
    pending_import:  bool = false,
    pending_imp_idx: u32  = 0,
    host_ret_src:    i64  = 0,
    host_ret_dst:    i64  = 0,
    host_ret_cnt:    i64  = 0,
    reentrant_floor: i64  = 0,
    active:          bool = false,
}

// Generational host-side handle table mapping opaque Wasm `externref` u32 handles to host tags.
// Packed handle format: `(gen << 16) | idx` with `gen in 1..0xFFFE`, never colliding with `0` or `REF_NULL_BITS`.
struct ExternRefEntry {
    host_tag: u64  = 0,
    gen:      u16  = 1,
    active:   bool = false,
}

root struct ExternRefTable {
    entries:   ExternRefEntry[>..] = [],
    free_list: u32[>..]            = [],
}

fn externref_alloc(t: ExternRefTable&, host_tag: u64) -> u32, bool {
    if t.free_list.len > 0 {
        let idx = t.free_list[t.free_list.len - 1];
        t.free_list.resize(t.free_list.len - 1, 0);
        let ei = idx as i64;
        guard ei >= 0 && ei < t.entries.len else { return REF_NULL_BITS as! u32, false; }
        let gen = t.entries[ei].gen;
        t.entries[ei] = ExternRefEntry { host_tag: host_tag, gen: gen, active: true };
        return ((gen as u32) << 16) | (idx & 0xFFFF), true;
    }
    guard t.entries.len < 0xFFFF else { return REF_NULL_BITS as! u32, false; }
    let idx = t.entries.len as! u32;
    t.entries.push(ExternRefEntry { host_tag: host_tag, gen: 1, active: true });
    return (1 << 16) | idx, true;
}

fn externref_get(t: const ExternRefTable&, handle: u32) -> u64, bool {
    guard handle != (REF_NULL_BITS as! u32) && handle != 0 else { return 0, false; }
    let idx = (handle & 0xFFFF) as i64;
    let gen = ((handle >> 16) & 0xFFFF) as! u16;
    guard idx >= 0 && idx < t.entries.len else { return 0, false; }
    let e = t.entries[idx];
    guard e.active && e.gen == gen else { return 0, false; }
    return e.host_tag, true;
}

fn externref_free(t: ExternRefTable&, handle: u32) -> bool {
    guard handle != (REF_NULL_BITS as! u32) && handle != 0 else { return false; }
    let idx = (handle & 0xFFFF) as i64;
    let gen = ((handle >> 16) & 0xFFFF) as! u16;
    guard idx >= 0 && idx < t.entries.len else { return false; }
    let e = t.entries[idx];
    guard e.active && e.gen == gen else { return false; }
    let next_gen: u16 = if e.gen >= 0xFFFE { 1 } else { e.gen + 1 };
    t.entries[idx] = ExternRefEntry { host_tag: 0, gen: next_gen, active: false };
    t.free_list.push(idx as! u32);
    return true;
}

// Descriptor for extended linear memories (indices >= 4) backed by `Instance.ext_mem_bytes`.
struct ExtMemDesc {
    pages:          u32  = 0,
    max_pages:      u32  = 256,
    has_max:        bool = false,
    is_shared:      bool = false,
    hard_max_pages: u32  = 256,
    byte_off:       i64  = 0,
    byte_length:    u64  = 0,
}

// Descriptor for extended tables (indices >= 4) backed by `Instance.ext_tbl_elems`.
struct ExtTableDesc {
    elem_type: ValType = ValType.FuncRef,
    size:      u32     = 0,
    max_size:  u32     = 4096,
    has_max:   bool    = false,
    hard_max:  u32     = 4096,
    elem_off:  i64     = 0,
}

// Runtime exception instance payload for Wasm 3.0 Exception Handling (`throw` / `throw_ref` / `exnref`).
struct ExnObject {
    tag_idx:   u32 = 0,
    val_start: u32 = 0,
    val_len:   u16 = 0,
}

// Mutable sandbox execution state, decoupled from the immutable validated `Module` blueprint.
root struct Instance {
    limits:          SandboxLimits      = SandboxLimits { .. },
    mem:             Memory             = Memory { .. },
    mem1:            Memory             = Memory { .. },
    mem2:            Memory             = Memory { .. },
    mem3:            Memory             = Memory { .. },
    tbl:             Table              = Table { .. },
    tbl1:            Table              = Table { .. },
    tbl2:            Table              = Table { .. },
    tbl3:            Table              = Table { .. },
    ext_mems:        ExtMemDesc[>..]    = [],
    ext_mem_bytes:   u8[>..]            = [],
    ext_tbls:        ExtTableDesc[>..]  = [],
    ext_tbl_elems:   u32[>..]           = [],
    exn_objs:        ExnObject[>..]     = [],
    exn_vals:        u64[>..]           = [],
    exn_vals_hi:     u64[>..]           = [],
    globals:         u64[>..]           = [],
    globals_hi:      u64[>..]           = [],
    regs:            u64[>..]           = [],
    v128_hi:         u64[>..]           = [],
    fast_frames:     FastCallFrame[>..] = [],
    data_dropped:    bool[>..]          = [],
    elem_dropped:    bool[>..]          = [],
    vs:              ValueStack         = ValueStack { .. },
    wasi:            WasiContext        = WasiContext { .. },
    vfs:             WasiVfs            = WasiVfs { .. },
    fuel_remaining:  u64                = 0,
    fuel_enabled:    bool               = true,
    is_instantiated: bool               = false,
}

fn inst_init_ext_table(
    inst:      Instance&,
    ei:        i64,
    elem_type: ValType,
    min_size:  u32,
    max_size:  u32,
    has_max:   bool,
    hard_max:  u32,
) -> bool {
    guard ei >= 0 && ei < 252 && min_size <= hard_max && (!has_max || min_size <= max_size) else { return false; }
    let eff_max = if has_max { min(max_size, hard_max) } else { hard_max };
    while inst.ext_tbls.len <= ei {
        inst.ext_tbls.push(ExtTableDesc { .. });
    }
    let off = inst.ext_tbl_elems.len;
    let cnt: i64 = min_size;
    if cnt > 0 {
        inst.ext_tbl_elems.resize(off + cnt, TABLE_UNINITIALIZED);
        let end = off + cnt;
        if off >= 0 && off <= end && end <= inst.ext_tbl_elems.len {
            for &slot in inst.ext_tbl_elems[off..end] { slot = TABLE_UNINITIALIZED; }
        }
    }
    guard ei < inst.ext_tbls.len else { return false; }
    inst.ext_tbls[ei] = ExtTableDesc {
        elem_type: elem_type,
        size:      min_size,
        max_size:  eff_max,
        has_max:   has_max,
        hard_max:  hard_max,
        elem_off:  off,
    };
    return true;
}

inline fn inst_init_table(
    inst:      Instance&,
    tbl_idx:   u32,
    elem_type: ValType,
    min_size:  u32,
    max_size:  u32,
    has_max:   bool,
    hard_max:  u32,
) -> bool {
    return match tbl_idx {
        0 => init_table(inst.tbl, elem_type, min_size, max_size, has_max, hard_max),
        1 => init_table(inst.tbl1, elem_type, min_size, max_size, has_max, hard_max),
        2 => init_table(inst.tbl2, elem_type, min_size, max_size, has_max, hard_max),
        3 => init_table(inst.tbl3, elem_type, min_size, max_size, has_max, hard_max),
        _ => inst_init_ext_table(inst, (tbl_idx as i64) - 4, elem_type, min_size, max_size, has_max, hard_max),
    };
}

fn inst_table_size(inst: const Instance&, tbl_idx: u32) -> u32 {
    if tbl_idx >= 4 {
        let ei = (tbl_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_tbls.len else { return 0; }
        return inst.ext_tbls[ei].size;
    }
    return match tbl_idx {
        0 => table_size(inst.tbl),
        1 => table_size(inst.tbl1),
        2 => table_size(inst.tbl2),
        _ => table_size(inst.tbl3),
    };
}

fn inst_table_get(inst: const Instance&, tbl_idx: u32, elem_idx: u32) -> u32, TrapCode {
    if tbl_idx >= 4 {
        let ei = (tbl_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_tbls.len else { return 0, TrapCode.TableOutOfBounds; }
        let desc = inst.ext_tbls[ei];
        guard elem_idx < desc.size else { return 0, TrapCode.TableOutOfBounds; }
        let idx = desc.elem_off + elem_idx;
        guard idx >= 0 && idx < inst.ext_tbl_elems.len else { return 0, TrapCode.TableOutOfBounds; }
        let ref_val = inst.ext_tbl_elems[idx];
        if ref_val == TABLE_UNINITIALIZED { return 0, TrapCode.UninitializedElement; }
        return ref_val, TrapCode.None;
    }
    match tbl_idx {
        0 => { return table_get(inst.tbl, elem_idx); },
        1 => { return table_get(inst.tbl1, elem_idx); },
        2 => { return table_get(inst.tbl2, elem_idx); },
        _ => { return table_get(inst.tbl3, elem_idx); },
    }
}

fn inst_table_get_raw(inst: const Instance&, tbl_idx: u32, elem_idx: u32) -> u32, TrapCode {
    if tbl_idx >= 4 {
        let ei = (tbl_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_tbls.len else { return TABLE_UNINITIALIZED, TrapCode.TableOutOfBounds; }
        let desc = inst.ext_tbls[ei];
        guard elem_idx < desc.size else { return TABLE_UNINITIALIZED, TrapCode.TableOutOfBounds; }
        let idx = desc.elem_off + elem_idx;
        guard idx >= 0 && idx < inst.ext_tbl_elems.len else { return TABLE_UNINITIALIZED, TrapCode.TableOutOfBounds; }
        return inst.ext_tbl_elems[idx], TrapCode.None;
    }
    match tbl_idx {
        0 => { return table_get_raw(inst.tbl, elem_idx); },
        1 => { return table_get_raw(inst.tbl1, elem_idx); },
        2 => { return table_get_raw(inst.tbl2, elem_idx); },
        _ => { return table_get_raw(inst.tbl3, elem_idx); },
    }
}

fn inst_table_set(inst: Instance&, tbl_idx: u32, elem_idx: u32, val: u32) -> TrapCode {
    if tbl_idx >= 4 {
        let ei = (tbl_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_tbls.len else { return TrapCode.TableOutOfBounds; }
        let desc = inst.ext_tbls[ei];
        guard elem_idx < desc.size else { return TrapCode.TableOutOfBounds; }
        let idx = desc.elem_off + elem_idx;
        guard idx >= 0 && idx < inst.ext_tbl_elems.len else { return TrapCode.TableOutOfBounds; }
        inst.ext_tbl_elems[idx] = val;
        return TrapCode.None;
    }
    return match tbl_idx {
        0 => table_set(inst.tbl, elem_idx, val),
        1 => table_set(inst.tbl1, elem_idx, val),
        2 => table_set(inst.tbl2, elem_idx, val),
        _ => table_set(inst.tbl3, elem_idx, val),
    };
}

fn inst_table_grow(inst: Instance&, tbl_idx: u32, delta: u32, init_val: u32) -> i32 {
    if tbl_idx >= 4 {
        let ei = (tbl_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_tbls.len else { return -1; }
        let desc = inst.ext_tbls[ei];
        if delta == 0 { return desc.size as! i32; }
        let prev_size = desc.size;
        let new_size_u64 = (prev_size as u64) + delta;
        guard new_size_u64 <= desc.hard_max && (!desc.has_max || new_size_u64 <= desc.max_size) else { return -1; }
        let old_off = desc.elem_off;
        let old_len: i64 = prev_size;
        let add_len: i64 = delta;
        let tail_start = old_off + old_len;
        let prev_total = inst.ext_tbl_elems.len;
        guard old_off >= 0 && tail_start >= old_off && tail_start <= prev_total && add_len > 0 else { return -1; }
        inst.ext_tbl_elems.resize(prev_total + add_len, init_val);
        let tail_len = prev_total - tail_start;
        if tail_len > 0 {
            let src_end = prev_total;
            let dst_start = tail_start + add_len;
            let dst_end = dst_start + tail_len;
            if dst_start >= 0 && dst_start <= dst_end && dst_end <= inst.ext_tbl_elems.len
                && tail_start <= src_end && src_end <= inst.ext_tbl_elems.len
            {
                inst.ext_tbl_elems[dst_start..dst_end].move_from(inst.ext_tbl_elems[tail_start..src_end]);
            }
        }
        for j in inst.ext_tbls.len {
            if j != ei && inst.ext_tbls[j].elem_off >= tail_start {
                inst.ext_tbls[j].elem_off += add_len;
            }
        }
        let f_e = tail_start + add_len;
        if tail_start >= 0 && tail_start <= f_e && f_e <= inst.ext_tbl_elems.len {
            for &slot in inst.ext_tbl_elems[tail_start..f_e] { slot = init_val; }
        }
        guard ei < inst.ext_tbls.len else { return -1; }
        inst.ext_tbls[ei].size = new_size_u64 as! u32;
        return prev_size as! i32;
    }
    return match tbl_idx {
        0 => table_grow(inst.tbl, delta, init_val),
        1 => table_grow(inst.tbl1, delta, init_val),
        2 => table_grow(inst.tbl2, delta, init_val),
        _ => table_grow(inst.tbl3, delta, init_val),
    };
}

fn inst_table_init(inst: Instance&, tbl_idx: u32, dst_offset: u32, funcs: const u32[:]) -> TrapCode {
    if tbl_idx >= 4 {
        let ei = (tbl_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_tbls.len else { return TrapCode.TableOutOfBounds; }
        let desc = inst.ext_tbls[ei];
        let cnt = funcs.len;
        let end_rel = dst_offset + cnt;
        guard end_rel >= 0 && end_rel <= desc.size else { return TrapCode.TableOutOfBounds; }
        guard cnt > 0 else { return TrapCode.None; }
        let base = desc.elem_off + dst_offset;
        let end = base + cnt;
        guard base >= 0 && base <= end && end <= inst.ext_tbl_elems.len else { return TrapCode.TableOutOfBounds; }
        inst.ext_tbl_elems[base..end].move_from(funcs);
        return TrapCode.None;
    }
    return match tbl_idx {
        0 => table_init(inst.tbl, dst_offset, funcs),
        1 => table_init(inst.tbl1, dst_offset, funcs),
        2 => table_init(inst.tbl2, dst_offset, funcs),
        _ => table_init(inst.tbl3, dst_offset, funcs),
    };
}

fn inst_table_fill(inst: Instance&, tbl_idx: u32, dst: u32, val: u32, cnt: u32) -> TrapCode {
    if tbl_idx >= 4 {
        let ei = (tbl_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_tbls.len else { return TrapCode.TableOutOfBounds; }
        let desc = inst.ext_tbls[ei];
        guard (dst as u64) + cnt <= desc.size else { return TrapCode.TableOutOfBounds; }
        guard cnt > 0 else { return TrapCode.None; }
        let base = desc.elem_off + dst;
        let end = base + cnt;
        guard base >= 0 && base <= end && end <= inst.ext_tbl_elems.len else { return TrapCode.TableOutOfBounds; }
        for &slot in inst.ext_tbl_elems[base..end] { slot = val; }
        return TrapCode.None;
    }
    return match tbl_idx {
        0 => table_fill(inst.tbl, dst, val, cnt),
        1 => table_fill(inst.tbl1, dst, val, cnt),
        2 => table_fill(inst.tbl2, dst, val, cnt),
        _ => table_fill(inst.tbl3, dst, val, cnt),
    };
}

fn inst_table_copy(inst: Instance&, dst_t: u32, src_t: u32, dst: u32, src: u32, cnt: u32) -> TrapCode {
    if dst_t == src_t {
        if dst_t >= 4 {
            let ei = (dst_t as i64) - 4;
            guard ei >= 0 && ei < inst.ext_tbls.len else { return TrapCode.TableOutOfBounds; }
            let desc = inst.ext_tbls[ei];
            guard (dst as u64) + cnt <= desc.size && (src as u64) + cnt <= desc.size else {
                return TrapCode.TableOutOfBounds;
            }
            guard cnt > 0 else { return TrapCode.None; }
            let d0 = desc.elem_off + dst;
            let d1 = d0 + cnt;
            let s0 = desc.elem_off + src;
            let s1 = s0 + cnt;
            guard d0 >= 0 && d0 <= d1 && d1 <= inst.ext_tbl_elems.len
                && s0 >= 0 && s0 <= s1 && s1 <= inst.ext_tbl_elems.len
            else {
                return TrapCode.TableOutOfBounds;
            }
            inst.ext_tbl_elems[d0..d1].move_from(inst.ext_tbl_elems[s0..s1]);
            return TrapCode.None;
        }
        return match dst_t {
            0 => table_copy(inst.tbl, dst, src, cnt),
            1 => table_copy(inst.tbl1, dst, src, cnt),
            2 => table_copy(inst.tbl2, dst, src, cnt),
            _ => table_copy(inst.tbl3, dst, src, cnt),
        };
    }
    let d_sz: u64 = inst_table_size(inst, dst_t);
    let s_sz: u64 = inst_table_size(inst, src_t);
    guard (dst as u64) + cnt <= d_sz && (src as u64) + cnt <= s_sz else {
        return TrapCode.TableOutOfBounds;
    }
    for i in cnt as i64 {
        let v, tr_g = inst_table_get_raw(inst, src_t, src + (i as! u32));
        guard tr_g == TrapCode.None else { return tr_g; }
        let tr_s = inst_table_set(inst, dst_t, dst + (i as! u32), v);
        guard tr_s == TrapCode.None else { return tr_s; }
    }
    return TrapCode.None;
}

fn inst_init_ext_memory(
    inst:           Instance&,
    ei:             i64,
    min_pages:      u32,
    max_pages:      u32,
    has_max:        bool,
    hard_max_pages: u32,
    is_shared:      bool = false,
) -> bool {
    let cap_pages = min(hard_max_pages, WASM_MAX_32BIT_PAGES);
    guard ei >= 0 && ei < 12 && min_pages <= cap_pages && (!has_max || min_pages <= max_pages) else {
        return false;
    }
    let eff_max = if has_max { min(max_pages, cap_pages) } else { cap_pages };
    let total_bytes = min_pages * WASM_PAGE_SIZE;
    while inst.ext_mems.len <= ei {
        inst.ext_mems.push(ExtMemDesc { .. });
    }
    let off = inst.ext_mem_bytes.len;
    let cnt = total_bytes as! i64;
    if cnt > 0 {
        inst.ext_mem_bytes.resize(off + cnt, 0);
        gosling_mem_fill(inst.ext_mem_bytes[..], off, 0, cnt);
    }
    guard ei < inst.ext_mems.len else { return false; }
    inst.ext_mems[ei] = ExtMemDesc {
        pages:          min_pages,
        max_pages:      eff_max,
        has_max:        has_max,
        is_shared:      is_shared,
        hard_max_pages: cap_pages,
        byte_off:       off,
        byte_length:    total_bytes,
    };
    return true;
}

inline fn inst_init_memory(
    inst:           Instance&,
    mem_idx:        u32,
    min_pages:      u32,
    max_pages:      u32,
    has_max:        bool,
    hard_max_pages: u32,
    is_shared:      bool = false,
) -> bool {
    return match mem_idx {
        0 => init_memory(inst.mem, min_pages, max_pages, has_max, hard_max_pages, is_shared),
        1 => init_memory(inst.mem1, min_pages, max_pages, has_max, hard_max_pages, is_shared),
        2 => init_memory(inst.mem2, min_pages, max_pages, has_max, hard_max_pages, is_shared),
        3 => init_memory(inst.mem3, min_pages, max_pages, has_max, hard_max_pages, is_shared),
        _ => inst_init_ext_memory(inst, (mem_idx as i64) - 4, min_pages, max_pages, has_max, hard_max_pages, is_shared),
    };
}

fn inst_memory_size(inst: const Instance&, mem_idx: u32) -> u32 {
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return 0; }
        return inst.ext_mems[ei].pages;
    }
    return match mem_idx {
        0 => memory_size(inst.mem),
        1 => memory_size(inst.mem1),
        2 => memory_size(inst.mem2),
        _ => memory_size(inst.mem3),
    };
}

fn inst_memory_grow(inst: Instance&, mem_idx: u32, delta: u32) -> i32 {
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return -1; }
        let desc = inst.ext_mems[ei];
        if delta == 0 { return desc.pages as! i32; }
        let prev_pages = desc.pages;
        let new_pages_u64 = (prev_pages as u64) + delta;
        guard new_pages_u64 <= desc.hard_max_pages && (!desc.has_max || new_pages_u64 <= desc.max_pages) else {
            return -1;
        }
        let old_off = desc.byte_off;
        let old_len = desc.byte_length as! i64;
        let new_bytes = new_pages_u64 * WASM_PAGE_SIZE;
        let new_len = new_bytes as! i64;
        let add_len = new_len - old_len;
        let tail_start = old_off + old_len;
        let prev_total = inst.ext_mem_bytes.len;
        guard old_off >= 0 && tail_start >= old_off && tail_start <= prev_total && add_len > 0 else { return -1; }
        inst.ext_mem_bytes.resize(prev_total + add_len, 0);
        let tail_len = prev_total - tail_start;
        if tail_len > 0 {
            gosling_mem_copy(inst.ext_mem_bytes[..], tail_start + add_len, tail_start, tail_len);
        }
        for j in inst.ext_mems.len {
            if j != ei && inst.ext_mems[j].byte_off >= tail_start {
                inst.ext_mems[j].byte_off += add_len;
            }
        }
        gosling_mem_fill(inst.ext_mem_bytes[..], tail_start, 0, add_len);
        guard ei < inst.ext_mems.len else { return -1; }
        inst.ext_mems[ei].pages = new_pages_u64 as! u32;
        inst.ext_mems[ei].byte_length = new_bytes;
        return prev_pages as! i32;
    }
    return match mem_idx {
        0 => memory_grow(inst.mem, delta),
        1 => memory_grow(inst.mem1, delta),
        2 => memory_grow(inst.mem2, delta),
        _ => memory_grow(inst.mem3, delta),
    };
}

// Applies a default-approved `StepKind.MemoryGrow` event for both memory32 and memory64.
fn complete_memory_grow_event(inst: Instance&, ev: StepEvent) {
    let gdst = ev.grow_dst;
    var res_val: u64 = 0;
    if ev.grow_is_mem64 {
        if ev.grow_delta64 > 0xFFFFFFFF {
            res_val = 0xFFFFFFFFFFFFFFFF;
        } else {
            let prev = inst_memory_grow(inst, ev.grow_mem_idx, ev.grow_delta64 as! u32);
            res_val = if prev < 0 { 0xFFFFFFFFFFFFFFFF } else { prev as! u64 };
        }
    } else {
        let prev = inst_memory_grow(inst, ev.grow_mem_idx, ev.grow_delta);
        res_val = prev as! u32;
    }
    guard gdst >= 0 && gdst < inst.regs.len else { return; }
    inst.regs[gdst] = res_val;
}

fn inst_memory_check_bounds(inst: const Instance&, mem_idx: u32, off: u64, size: u64) -> bool {
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return false; }
        let blen = inst.ext_mems[ei].byte_length;
        return off <= blen && size <= (blen - off);
    }
    return match mem_idx {
        0 => check_bounds(inst.mem, off, size),
        1 => check_bounds(inst.mem1, off, size),
        2 => check_bounds(inst.mem2, off, size),
        _ => check_bounds(inst.mem3, off, size),
    };
}

fn inst_memory_fill(inst: Instance&, mem_idx: u32, dst: u32, val: u8, cnt: u32) -> TrapCode {
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return TrapCode.InvalidMemoryIndex; }
        let desc = inst.ext_mems[ei];
        guard dst <= desc.byte_length && cnt <= desc.byte_length - dst else {
            return TrapCode.MemoryOutOfBounds;
        }
        guard cnt > 0 else { return TrapCode.None; }
        gosling_mem_fill(inst.ext_mem_bytes[..], desc.byte_off + dst, val, cnt);
        return TrapCode.None;
    }
    return match mem_idx {
        0 => memory_fill(inst.mem, dst, val, cnt),
        1 => memory_fill(inst.mem1, dst, val, cnt),
        2 => memory_fill(inst.mem2, dst, val, cnt),
        _ => memory_fill(inst.mem3, dst, val, cnt),
    };
}

fn inst_memory_init(inst: Instance&, mem_idx: u32, dst: u32, data_bytes: const u8[:]) -> TrapCode {
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return TrapCode.InvalidMemoryIndex; }
        let desc = inst.ext_mems[ei];
        let cnt = data_bytes.len as u64;
        guard dst <= desc.byte_length && cnt <= desc.byte_length - dst else {
            return TrapCode.MemoryOutOfBounds;
        }
        guard data_bytes.len > 0 else { return TrapCode.None; }
        gosling_mem_init(inst.ext_mem_bytes[..], desc.byte_off + dst, data_bytes, data_bytes.len);
        return TrapCode.None;
    }
    return match mem_idx {
        0 => memory_init(inst.mem, dst, data_bytes),
        1 => memory_init(inst.mem1, dst, data_bytes),
        2 => memory_init(inst.mem2, dst, data_bytes),
        _ => memory_init(inst.mem3, dst, data_bytes),
    };
}

fn inst_memory_slice(inst: const Instance&, mem_idx: u32, off: u32, cnt: u32) -> const u8[:], bool {
    let a = off as u64;
    let c = cnt as u64;
    guard inst_memory_check_bounds(inst, mem_idx, a, c) else { return "", false; }
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return "", false; }
        let base = inst.ext_mems[ei].byte_off;
        let s = base + (a as! i64);
        let e = s + (c as! i64);
        guard s >= 0 && s <= e && e <= inst.ext_mem_bytes.len else { return "", false; }
        return inst.ext_mem_bytes[s..e], true;
    }
    let s = a as i64;
    let e = (a + c) as i64;
    guard s >= 0 && s <= e else { return "", false; }
    match mem_idx {
        0 => { if e <= inst.mem.bytes.len { return inst.mem.bytes[s..e], true; } return "", false; },
        1 => { if e <= inst.mem1.bytes.len { return inst.mem1.bytes[s..e], true; } return "", false; },
        2 => { if e <= inst.mem2.bytes.len { return inst.mem2.bytes[s..e], true; } return "", false; },
        _ => { if e <= inst.mem3.bytes.len { return inst.mem3.bytes[s..e], true; } return "", false; },
    }
}

fn inst_memory_copy(inst: Instance&, dst_m: u32, src_m: u32, dst: u32, src: u32, cnt: u32) -> TrapCode {
    if dst_m >= 4 && src_m >= 4 {
        let dei = (dst_m as i64) - 4;
        let sei = (src_m as i64) - 4;
        guard dei >= 0 && dei < inst.ext_mems.len && sei >= 0 && sei < inst.ext_mems.len else {
            return TrapCode.InvalidMemoryIndex;
        }
        guard inst_memory_check_bounds(inst, dst_m, dst, cnt)
            && inst_memory_check_bounds(inst, src_m, src, cnt)
        else {
            return TrapCode.MemoryOutOfBounds;
        }
        guard cnt > 0 else { return TrapCode.None; }
        gosling_mem_copy(
            inst.ext_mem_bytes[..], inst.ext_mems[dei].byte_off + dst, inst.ext_mems[sei].byte_off + src, cnt,
        );
        return TrapCode.None;
    }
    if dst_m == src_m {
        return match dst_m {
            0 => memory_copy(inst.mem, dst, src, cnt),
            1 => memory_copy(inst.mem1, dst, src, cnt),
            2 => memory_copy(inst.mem2, dst, src, cnt),
            _ => memory_copy(inst.mem3, dst, src, cnt),
        };
    }
    guard inst_memory_check_bounds(inst, dst_m, dst, cnt)
        && inst_memory_check_bounds(inst, src_m, src, cnt)
    else {
        return TrapCode.MemoryOutOfBounds;
    }
    guard cnt > 0 else { return TrapCode.None; }
    if src_m >= 4 {
        let sei = (src_m as i64) - 4;
        guard sei >= 0 && sei < inst.ext_mems.len else { return TrapCode.InvalidMemoryIndex; }
        let s = inst.ext_mems[sei].byte_off + src;
        let e = s + cnt;
        guard s >= 0 && s <= e && e <= inst.ext_mem_bytes.len else { return TrapCode.MemoryOutOfBounds; }
        return inst_memory_init(inst, dst_m, dst, inst.ext_mem_bytes[s..e]);
    }
    let s = src as i64;
    let e = ((src as u64) + cnt) as i64;
    guard s >= 0 && s <= e else { return TrapCode.MemoryOutOfBounds; }
    return match src_m {
        0 => if e <= inst.mem.bytes.len { inst_memory_init(inst, dst_m, dst, inst.mem.bytes[s..e]) } else { TrapCode.MemoryOutOfBounds },
        1 => if e <= inst.mem1.bytes.len { inst_memory_init(inst, dst_m, dst, inst.mem1.bytes[s..e]) } else { TrapCode.MemoryOutOfBounds },
        2 => if e <= inst.mem2.bytes.len { inst_memory_init(inst, dst_m, dst, inst.mem2.bytes[s..e]) } else { TrapCode.MemoryOutOfBounds },
        _ => if e <= inst.mem3.bytes.len { inst_memory_init(inst, dst_m, dst, inst.mem3.bytes[s..e]) } else { TrapCode.MemoryOutOfBounds },
    };
}

fn ext_mem_load_by_kind(inst: const Instance&, ei: i64, kind: u8, addr: u64) -> u64, TrapCode {
    guard ei >= 0 && ei < inst.ext_mems.len else { return 0, TrapCode.InvalidMemoryIndex; }
    let desc = inst.ext_mems[ei];
    let width: u64 = match kind {
        0, 2, 12, 13 => 4,
        1, 3 => 8,
        4, 5, 8, 9 => 1,
        6, 7, 10, 11 => 2,
        _ => { return 0, TrapCode.UnsupportedOpcode; },
    };
    guard addr <= desc.byte_length && width <= desc.byte_length - addr else { return 0, TrapCode.MemoryOutOfBounds; }
    let off = desc.byte_off + (addr as! i64);
    let bytes = inst.ext_mem_bytes[..];
    match kind {
        0, 2, 13 => {
            guard off >= 0 && off <= bytes.len - 4 else { return 0, TrapCode.MemoryOutOfBounds; }
            return read_le_u32(bytes, off), TrapCode.None;
        },
        1, 3 => {
            guard off >= 0 && off <= bytes.len - 8 else { return 0, TrapCode.MemoryOutOfBounds; }
            return read_le_u64(bytes, off), TrapCode.None;
        },
        4 => {
            guard off >= 0 && off < bytes.len else { return 0, TrapCode.MemoryOutOfBounds; }
            return (bytes[off] as! i8) as! u32, TrapCode.None;
        },
        5, 9 => {
            guard off >= 0 && off < bytes.len else { return 0, TrapCode.MemoryOutOfBounds; }
            return bytes[off], TrapCode.None;
        },
        6 => {
            guard off >= 0 && off <= bytes.len - 2 else { return 0, TrapCode.MemoryOutOfBounds; }
            return (read_le_u16(bytes, off) as! i16) as! u32, TrapCode.None;
        },
        7, 11 => {
            guard off >= 0 && off <= bytes.len - 2 else { return 0, TrapCode.MemoryOutOfBounds; }
            return read_le_u16(bytes, off), TrapCode.None;
        },
        8 => {
            guard off >= 0 && off < bytes.len else { return 0, TrapCode.MemoryOutOfBounds; }
            return (bytes[off] as! i8) as! u64, TrapCode.None;
        },
        10 => {
            guard off >= 0 && off <= bytes.len - 2 else { return 0, TrapCode.MemoryOutOfBounds; }
            return (read_le_u16(bytes, off) as! i16) as! u64, TrapCode.None;
        },
        12 => {
            guard off >= 0 && off <= bytes.len - 4 else { return 0, TrapCode.MemoryOutOfBounds; }
            return (read_le_u32(bytes, off) as! i32) as! u64, TrapCode.None;
        },
        _ => { return 0, TrapCode.UnsupportedOpcode; },
    }
}

fn ext_mem_store_by_kind(inst: Instance&, ei: i64, kind: u8, addr: u64, val: u64) -> TrapCode {
    guard ei >= 0 && ei < inst.ext_mems.len else { return TrapCode.InvalidMemoryIndex; }
    let desc = inst.ext_mems[ei];
    let width: u64 = match kind {
        0, 2, 8 => 4,
        1, 3 => 8,
        4, 6 => 1,
        5, 7 => 2,
        _ => { return TrapCode.UnsupportedOpcode; },
    };
    guard addr <= desc.byte_length && width <= desc.byte_length - addr else { return TrapCode.MemoryOutOfBounds; }
    let off = desc.byte_off + (addr as! i64);
    match kind {
        0, 2, 8 => {
            guard off >= 0 && off <= inst.ext_mem_bytes.len - 4 else { return TrapCode.MemoryOutOfBounds; }
            write_le_u32_at(inst.ext_mem_bytes[..], off, val as! u32);
        },
        1, 3 => {
            guard off >= 0 && off <= inst.ext_mem_bytes.len - 8 else { return TrapCode.MemoryOutOfBounds; }
            write_le_u64_at(inst.ext_mem_bytes[..], off, val);
        },
        4, 6 => {
            guard off >= 0 && off < inst.ext_mem_bytes.len else { return TrapCode.MemoryOutOfBounds; }
            inst.ext_mem_bytes[off] = (val & 0xFF) as! u8;
        },
        5, 7 => {
            guard off >= 0 && off <= inst.ext_mem_bytes.len - 2 else { return TrapCode.MemoryOutOfBounds; }
            write_le_u16_at(inst.ext_mem_bytes[..], off, (val & 0xFFFF) as! u16);
        },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
    return TrapCode.None;
}

fn inst_memory_load(inst: const Instance&, mem_idx: u32, kind: u8, addr: u64) -> u64, TrapCode {
    if mem_idx >= 4 {
        return ext_mem_load_by_kind(inst, (mem_idx as i64) - 4, kind, addr);
    }
    match mem_idx {
        0 => { return mem_load_by_kind(inst.mem, kind, addr); },
        1 => { return mem_load_by_kind(inst.mem1, kind, addr); },
        2 => { return mem_load_by_kind(inst.mem2, kind, addr); },
        _ => { return mem_load_by_kind(inst.mem3, kind, addr); },
    }
}

fn inst_memory_store(inst: Instance&, mem_idx: u32, kind: u8, addr: u64, val: u64) -> TrapCode {
    if mem_idx >= 4 {
        return ext_mem_store_by_kind(inst, (mem_idx as i64) - 4, kind, addr, val);
    }
    return match mem_idx {
        0 => mem_store_by_kind(inst.mem, kind, addr, val),
        1 => mem_store_by_kind(inst.mem1, kind, addr, val),
        2 => mem_store_by_kind(inst.mem2, kind, addr, val),
        _ => mem_store_by_kind(inst.mem3, kind, addr, val),
    };
}

fn inst_memory_v128_load(inst: const Instance&, mem_idx: u32, addr: u64) -> u64, u64, TrapCode {
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return 0, 0, TrapCode.InvalidMemoryIndex; }
        let desc = inst.ext_mems[ei];
        guard addr <= desc.byte_length && 16 <= desc.byte_length - addr else {
            return 0, 0, TrapCode.MemoryOutOfBounds;
        }
        let off = desc.byte_off + (addr as! i64);
        let off8 = off + 8;
        guard off >= 0 && off <= inst.ext_mem_bytes.len - 16 && off8 >= 0 && off8 <= inst.ext_mem_bytes.len - 8 else {
            return 0, 0, TrapCode.MemoryOutOfBounds;
        }
        let lo = read_le_u64(inst.ext_mem_bytes[..], off);
        let hi = read_le_u64(inst.ext_mem_bytes[..], off8);
        return lo, hi, TrapCode.None;
    }
    match mem_idx {
        0 => { return load_v128(inst.mem, addr); },
        1 => { return load_v128(inst.mem1, addr); },
        2 => { return load_v128(inst.mem2, addr); },
        _ => { return load_v128(inst.mem3, addr); },
    }
}

fn inst_memory_v128_store(inst: Instance&, mem_idx: u32, addr: u64, lo: u64, hi: u64) -> TrapCode {
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return TrapCode.InvalidMemoryIndex; }
        let desc = inst.ext_mems[ei];
        guard addr <= desc.byte_length && 16 <= desc.byte_length - addr else { return TrapCode.MemoryOutOfBounds; }
        let off = desc.byte_off + (addr as! i64);
        let off8 = off + 8;
        guard off >= 0 && off <= inst.ext_mem_bytes.len - 16 && off8 >= 0 && off8 <= inst.ext_mem_bytes.len - 8 else {
            return TrapCode.MemoryOutOfBounds;
        }
        write_le_u64_at(inst.ext_mem_bytes[..], off, lo);
        write_le_u64_at(inst.ext_mem_bytes[..], off8, hi);
        return TrapCode.None;
    }
    return match mem_idx {
        0 => store_v128(inst.mem, addr, lo, hi),
        1 => store_v128(inst.mem1, addr, lo, hi),
        2 => store_v128(inst.mem2, addr, lo, hi),
        _ => store_v128(inst.mem3, addr, lo, hi),
    };
}

// Truncated-toward-zero signed 32-bit division and remainder (W3C Wasm Section 4.3.2).
// Computed via unsigned magnitudes because Goose `%` is Euclidean.
fn wasm_div_rem_i32_s(a: i32, b: i32) -> i32, i32 {
    let neg_a = a < 0;
    let neg_b = b < 0;
    let ua: u32 = if neg_a { 0 - (a as! u32) } else { a as! u32 };
    let ub: u32 = if neg_b { 0 - (b as! u32) } else { b as! u32 };
    let q = if neg_a != neg_b { (0 - (ua / ub)) as! i32 } else { (ua / ub) as! i32 };
    let r = if neg_a { (0 - (ua % ub)) as! i32 } else { (ua % ub) as! i32 };
    return q, r;
}

// Truncated-toward-zero signed 64-bit division and remainder (W3C Wasm Section 4.3.2).
fn wasm_div_rem_i64_s(a: i64, b: i64) -> i64, i64 {
    let neg_a = a < 0;
    let neg_b = b < 0;
    let ua: u64 = if neg_a { 0 - (a as! u64) } else { a as! u64 };
    let ub: u64 = if neg_b { 0 - (b as! u64) } else { b as! u64 };
    let q = if neg_a != neg_b { (0 - (ua / ub)) as! i64 } else { (ua / ub) as! i64 };
    let r = if neg_a { (0 - (ua % ub)) as! i64 } else { (ua % ub) as! i64 };
    return q, r;
}

fn trunc_status_to_trap(rc: i32) -> TrapCode {
    if rc == 1 { return TrapCode.InvalidConversionToInteger; }
    return TrapCode.IntegerOverflow;
}

fn eval_trunc_trap(op: u8, src: u64) -> u64, TrapCode {
    let f32v = binary::f32_of_bits(src as! u32);
    let f64v = binary::f64_of_bits(src);
    match op {
        OP_I32_TRUNC_F32_S => {
            var o: i32 = 0;
            let rc = native_trunc_f32_s(f32v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o as! u32, TrapCode.None;
        },
        OP_I32_TRUNC_F32_U => {
            var o: u32 = 0;
            let rc = native_trunc_f32_u(f32v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o, TrapCode.None;
        },
        OP_I32_TRUNC_F64_S => {
            var o: i32 = 0;
            let rc = native_trunc_f64_s(f64v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o as! u32, TrapCode.None;
        },
        OP_I32_TRUNC_F64_U => {
            var o: u32 = 0;
            let rc = native_trunc_f64_u(f64v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o, TrapCode.None;
        },
        OP_I64_TRUNC_F32_S => {
            var o: i64 = 0;
            let rc = native_trunc_f32_s64(f32v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o as! u64, TrapCode.None;
        },
        OP_I64_TRUNC_F32_U => {
            var o: u64 = 0;
            let rc = native_trunc_f32_u64(f32v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o, TrapCode.None;
        },
        OP_I64_TRUNC_F64_S => {
            var o: i64 = 0;
            let rc = native_trunc_f64_s64(f64v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o as! u64, TrapCode.None;
        },
        OP_I64_TRUNC_F64_U => {
            var o: u64 = 0;
            let rc = native_trunc_f64_u64(f64v, o);
            guard rc == 0 else { return 0, trunc_status_to_trap(rc); }
            return o, TrapCode.None;
        },
        _ => { return 0, TrapCode.UnsupportedOpcode; },
    }
}

inline fn charge_fuel(fuel: u64&, cost: u8, fuel_on: bool) -> bool {
    if !fuel_on { return true; }
    let c: u64 = cost;
    if fuel < c {
        return false;
    }
    fuel -= c;
    return true;
}

inline fn ensure_reg_capacity(inst: Instance&, mod: const Module&, logical_needed: i64, frame_base: i64) -> TrapCode {
    let max_regs = inst.limits.max_total_locals + inst.limits.max_value_stack;
    guard logical_needed <= max_regs else { return TrapCode.ValueStackExhausted; }
    let req_len = max(logical_needed, frame_base + MAX_FRAME_SLOTS + 8);
    if req_len > inst.regs.len {
        let next_cap = max(max(inst.regs.len * 2, req_len), 512);
        inst.regs.resize(next_cap, 0);
    }
    if mod.uses_v128 && inst.v128_hi.len < inst.regs.len {
        inst.v128_hi.resize(inst.regs.len, 0);
    }
    return TrapCode.None;
}
