// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Resizable function reference table storage and call_indirect validation for WebAssembly.
// Conforms strictly to W3C WebAssembly Core Specification Section 2.3.5 & 4.5.2.
namespace gosling;

import std;
import .types;

const TABLE_UNINITIALIZED: u32 = 0xFFFFFFFF;

struct Table {
    elem_type: ValType  = ValType.FuncRef,
    size:      u32      = 0,
    max_size:  u32      = 4096,
    has_max:   bool     = false,
    hard_max:  u32      = 4096,
    elements:  u32[>..] = [],
}

// Initializes table storage in place, failing closed if `min_size` exceeds `hard_max` or `max_size`.
fn init_table(
    t:            Table&,
    elem_type_in: ValType,
    min_size:     u32,
    max_size_in:  u32,
    has_max_in:   bool,
    hard_max_in:  u32 = 4096,
) -> bool {
    guard min_size <= hard_max_in else { return false; }
    guard !has_max_in || min_size <= max_size_in else { return false; }
    let eff_max = if has_max_in { min(max_size_in, hard_max_in) } else { hard_max_in };

    t.elem_type = elem_type_in;
    t.size = min_size;
    t.max_size = eff_max;
    t.has_max = has_max_in;
    t.hard_max = hard_max_in;
    if min_size == 0 && t.elements.len == 0 {
        return true;
    }
    t.elements.resize(min_size as i64, TABLE_UNINITIALIZED);
    for i in min_size as i64 {
        t.elements[i] = TABLE_UNINITIALIZED;
    }
    return true;
}

inline fn table_size(t: const Table&) -> u32 {
    return t.size;
}

fn table_get_raw(t: const Table&, idx: u32) -> u32, TrapCode {
    guard idx < t.size else {
        return TABLE_UNINITIALIZED, TrapCode.TableOutOfBounds;
    }
    return t.elements[idx as i64], TrapCode.None;
}

fn table_get(t: const Table&, idx: u32) -> u32, TrapCode {
    guard idx < t.size else {
        return 0, TrapCode.TableOutOfBounds;
    }
    let ref_val = t.elements[idx as i64];
    if ref_val == TABLE_UNINITIALIZED {
        return 0, TrapCode.UninitializedElement;
    }
    return ref_val, TrapCode.None;
}

fn table_set(t: Table&, idx: u32, func_idx: u32) -> TrapCode {
    guard idx < t.size else {
        return TrapCode.TableOutOfBounds;
    }
    t.elements[idx as i64] = func_idx;
    return TrapCode.None;
}

fn table_grow(t: Table&, delta: u32, init_val: u32) -> i32 {
    if delta == 0 {
        return t.size as! i32;
    }
    let prev_size = t.size;
    let new_size_u64 = (prev_size as u64) + delta;
    guard new_size_u64 <= t.hard_max else { return -1; }
    if t.has_max && new_size_u64 > t.max_size {
        return -1;
    }

    let prev_idx = prev_size as i64;
    let new_idx = new_size_u64 as i64;
    t.elements.resize(new_idx, init_val);
    for i in prev_idx..new_idx {
        t.elements[i] = init_val;
    }
    t.size = new_size_u64 as! u32;
    return prev_size as! i32;
}

fn table_init(t: Table&, dst_offset: u32, func_indices: const u32[:]) -> TrapCode {
    let end_idx = dst_offset + (func_indices.len as u64);
    guard end_idx <= t.size else {
        return TrapCode.TableOutOfBounds;
    }
    guard func_indices.len > 0 else { return TrapCode.None; }
    let base = dst_offset as i64;
    for i in func_indices.len {
        t.elements[base + i] = func_indices[i];
    }
    return TrapCode.None;
}

fn table_copy(t: Table&, dst: u32, src: u32, count: u32) -> TrapCode {
    let dst_end = (dst as u64) + count;
    let src_end = (src as u64) + count;
    guard dst_end <= t.size && src_end <= t.size else { return TrapCode.TableOutOfBounds; }
    guard count > 0 else { return TrapCode.None; }
    let d_base = dst as i64;
    let s_base = src as i64;
    let cnt = count as i64;
    guard d_base <= t.elements.len - cnt && s_base <= t.elements.len - cnt else {
        return TrapCode.TableOutOfBounds;
    }
    if dst <= src {
        for i in cnt {
            t.elements[d_base + i] = t.elements[s_base + i];
        }
    } else {
        for k in cnt {
            let i = cnt - 1 - k;
            t.elements[d_base + i] = t.elements[s_base + i];
        }
    }
    return TrapCode.None;
}

fn table_fill(t: Table&, dst: u32, val: u32, count: u32) -> TrapCode {
    let end_idx = (dst as u64) + count;
    guard end_idx <= t.size else {
        return TrapCode.TableOutOfBounds;
    }
    let d_base = dst as i64;
    for i in count as i64 {
        t.elements[d_base + i] = val;
    }
    return TrapCode.None;
}
