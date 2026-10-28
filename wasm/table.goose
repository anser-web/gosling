// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Function reference table storage and call_indirect validation for WebAssembly.
// Conforms strictly to W3C WebAssembly Core Specification Section 2.3.5 & 4.5.2.
namespace gosling;

import std;
import wasm.types;

const TABLE_UNINITIALIZED: u32 = 0xFFFFFFFF;
const MAX_TABLE_ELEMENTS: i64 = 1024;

struct Table {
    elem_type: ValType = ValType.FuncRef,
    size: u32 = 0,
    max_size: u32 = 1024,
    has_max: bool = false,
    elements: u32[1024] = [0xFFFFFFFF; 1024],
}

fn new_table(elem_type_in: ValType, min_size: u32, max_size_in: u32, has_max_in: bool) -> Table {
    let bounded_size = if min_size > (MAX_TABLE_ELEMENTS as u32) { MAX_TABLE_ELEMENTS as u32 } else { min_size };
    let bounded_max = if max_size_in > (MAX_TABLE_ELEMENTS as u32) { MAX_TABLE_ELEMENTS as u32 } else { max_size_in };
    var t = Table {
        elem_type: elem_type_in,
        size: bounded_size,
        max_size: bounded_max,
        has_max: has_max_in,
        elements: [0xFFFFFFFF; 1024],
    };
    return t;
}

inline fn table_size(t: const Table&) -> u32 {
    return t.size;
}

fn table_get(t: const Table&, idx: u32) -> u32, TrapCode {
    guard idx < t.size else {
        return 0, TrapCode.TableOutOfBounds;
    }
    let ref_val = t.elements[idx as! i64];
    if ref_val == TABLE_UNINITIALIZED {
        return 0, TrapCode.UninitializedElement;
    }
    return ref_val, TrapCode.None;
}

fn table_set(t: Table&, idx: u32, func_idx: u32) -> TrapCode {
    guard idx < t.size else {
        return TrapCode.TableOutOfBounds;
    }
    t.elements[idx as! i64] = func_idx;
    return TrapCode.None;
}

fn table_grow(t: Table&, delta: u32, init_val: u32) -> i32 {
    if delta == 0 {
        return t.size as! i32;
    }
    let prev_size = t.size;
    let new_size = prev_size + delta;
    if new_size < prev_size {
        return -1;
    }
    if t.has_max && new_size > t.max_size {
        return -1;
    }
    if new_size > (MAX_TABLE_ELEMENTS as u32) {
        return -1;
    }

    let prev_idx = prev_size as! i64;
    let new_idx = new_size as! i64;
    for i in prev_idx..new_idx {
        t.elements[i] = init_val;
    }
    t.size = new_size;
    return prev_size as! i32;
}

fn table_init(t: Table&, dst_offset: u32, func_indices: const u32[:]) -> TrapCode {
    let end_idx = dst_offset + (func_indices.len as u64);
    guard end_idx <= t.size else {
        return TrapCode.TableOutOfBounds;
    }
    guard func_indices.len > 0 else { return TrapCode.None; }
    let base = dst_offset as! i64;
    for i in func_indices.len {
        t.elements[base + i] = func_indices[i];
    }
    return TrapCode.None;
}

fn table_copy(t: Table&, dst: u32, src: u32, count: u32) -> TrapCode {
    let dst_end: u64 = dst + count;
    let src_end: u64 = src + count;
    guard dst_end <= t.size && src_end <= t.size else {
        return TrapCode.TableOutOfBounds;
    }
    guard count > 0 else { return TrapCode.None; }
    if dst <= src {
        for i in count {
            t.elements[dst + i] = t.elements[src + i];
        }
    } else {
        var i = (count as! i64) - 1;
        while i >= 0 {
            t.elements[dst + i] = t.elements[src + i];
            i -= 1;
        }
    }
    return TrapCode.None;
}
