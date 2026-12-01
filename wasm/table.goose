// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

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
    for &slot in t.elements {
        slot = TABLE_UNINITIALIZED;
    }
    return true;
}

inline fn table_size(t: const Table&) -> u32 {
    return t.size;
}

checkfree fn table_get_raw(t: const Table&, idx: u32) -> u32, TrapCode {
    let i: i64 = idx;
    guard i < t.elements.len else {
        return TABLE_UNINITIALIZED, TrapCode.TableOutOfBounds;
    }
    return t.elements[i], TrapCode.None;
}

checkfree fn table_get(t: const Table&, idx: u32) -> u32, TrapCode {
    let i: i64 = idx;
    guard i < t.elements.len else {
        return 0, TrapCode.TableOutOfBounds;
    }
    let ref_val = t.elements[i];
    if ref_val == TABLE_UNINITIALIZED {
        return 0, TrapCode.UninitializedElement;
    }
    return ref_val, TrapCode.None;
}

checkfree fn table_set(t: Table&, idx: u32, func_idx: u32) -> TrapCode {
    let i: i64 = idx;
    guard i < t.elements.len else {
        return TrapCode.TableOutOfBounds;
    }
    t.elements[i] = func_idx;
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
    if prev_idx >= 0 && prev_idx <= t.elements.len {
        for &slot in t.elements[prev_idx..] {
            slot = init_val;
        }
    }
    t.size = new_size_u64 as! u32;
    return prev_size as! i32;
}

checkfree fn table_init(t: Table&, dst_offset: u32, func_indices: const u32[:]) -> TrapCode {
    let base: i64 = dst_offset;
    let cnt = func_indices.len;
    let end = base + cnt;
    guard base >= 0 && base <= end && end <= t.elements.len else {
        return TrapCode.TableOutOfBounds;
    }
    guard cnt > 0 else { return TrapCode.None; }
    t.elements[base..end].move_from(func_indices);
    return TrapCode.None;
}

checkfree fn table_copy(t: Table&, dst: u32, src: u32, count: u32) -> TrapCode {
    let d_base: i64 = dst;
    let s_base: i64 = src;
    let cnt:    i64 = count;
    let d_end = d_base + cnt;
    let s_end = s_base + cnt;
    guard d_base >= 0 && d_base <= d_end && d_end <= t.elements.len else {
        return TrapCode.TableOutOfBounds;
    }
    guard s_base >= 0 && s_base <= s_end && s_end <= t.elements.len else {
        return TrapCode.TableOutOfBounds;
    }
    guard cnt > 0 else { return TrapCode.None; }
    t.elements[d_base..d_end].move_from(t.elements[s_base..s_end]);
    return TrapCode.None;
}

checkfree fn table_fill(t: Table&, dst: u32, val: u32, count: u32) -> TrapCode {
    let d_base: i64 = dst;
    let d_end = d_base + count;
    guard d_base >= 0 && d_base <= d_end && d_end <= t.elements.len else {
        return TrapCode.TableOutOfBounds;
    }
    for &slot in t.elements[d_base..d_end] {
        slot = val;
    }
    return TrapCode.None;
}
