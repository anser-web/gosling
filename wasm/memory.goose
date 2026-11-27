// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Resizable, page-bounded linear memory storage and overflow-free load/store primitives.
// Strictly adheres to W3C WebAssembly Core Specification Section 2.3.6 & 4.5.3.
namespace gosling;

import std;
import core;
import .types;

const WASM_PAGE_SIZE:       u64 = 65536;
const WASM_MAX_32BIT_PAGES: u32 = 65536;

struct Memory {
    pages:          u32     = 0,
    max_pages:      u32     = 256,
    has_max:        bool    = false,
    hard_max_pages: u32     = 256,
    byte_length:    u64     = 0,
    bytes:          u8[>..] = [],
}

// Native C runtime memory acceleration primitives
extern fn gosling_mem_copy(mem: u8[:], dst_offset: i64, src_offset: i64, count: i64) = "gosling_mem_copy";
extern fn gosling_mem_fill(mem: u8[:], dst_offset: i64, val: u8, count: i64) = "gosling_mem_fill";
extern fn gosling_mem_init(mem: u8[:], dst_offset: i64, data: const u8[:], count: i64) = "gosling_mem_init";

extern fn gosling_read_u16_le(mem: const u8[:], offset: i64) -> u16 = "gosling_read_u16_le";
extern fn gosling_read_u32_le(mem: const u8[:], offset: i64) -> u32 = "gosling_read_u32_le";
extern fn gosling_read_u64_le(mem: const u8[:], offset: i64) -> u64 = "gosling_read_u64_le";

extern fn gosling_write_u16_le(mem: u8[:], offset: i64, val: u16) = "gosling_write_u16_le";
extern fn gosling_write_u32_le(mem: u8[:], offset: i64, val: u32) = "gosling_write_u32_le";
extern fn gosling_write_u64_le(mem: u8[:], offset: i64, val: u64) = "gosling_write_u64_le";

// Initializes linear memory in place, failing closed if `min_pages` exceeds `hard_max_pages`
// or `max_pages` (never silently truncates requested minimum pages).
fn init_memory(
    mem:            Memory&,
    min_pages:      u32,
    max_pages_in:   u32,
    has_max_in:     bool,
    hard_max_pages: u32 = 256,
) -> bool {
    let cap_pages = min(hard_max_pages, WASM_MAX_32BIT_PAGES);
    guard min_pages <= cap_pages else { return false; }
    guard !has_max_in || min_pages <= max_pages_in else { return false; }
    let eff_max = if has_max_in { min(max_pages_in, cap_pages) } else { cap_pages };
    let total_bytes = min_pages * WASM_PAGE_SIZE;

    mem.pages = min_pages;
    mem.max_pages = eff_max;
    mem.has_max = has_max_in;
    mem.hard_max_pages = cap_pages;
    mem.byte_length = total_bytes;
    mem.bytes.resize(total_bytes as i64, 0);
    if total_bytes > 0 {
        gosling_mem_fill(mem.bytes[..], 0, 0, total_bytes as i64);
    }
    return true;
}

inline fn memory_size(mem: const Memory&) -> u32 {
    return mem.pages;
}

fn memory_grow(mem: Memory&, delta_pages: u32) -> i32 {
    if delta_pages == 0 {
        return mem.pages as! i32;
    }
    let prev_pages = mem.pages;
    let new_pages_u64 = (prev_pages as u64) + delta_pages;
    guard new_pages_u64 <= mem.hard_max_pages else { return -1; }
    if mem.has_max && new_pages_u64 > mem.max_pages {
        return -1;
    }

    let prev_bytes = mem.byte_length;
    let new_bytes = new_pages_u64 * WASM_PAGE_SIZE;
    mem.bytes.resize(new_bytes as i64, 0);
    gosling_mem_fill(mem.bytes[..], prev_bytes as i64, 0, (new_bytes - prev_bytes) as i64);

    mem.pages = new_pages_u64 as! u32;
    mem.byte_length = new_bytes;
    return prev_pages as! i32;
}

// Overflow-free 64-bit effective address bounds check (W3C Wasm Core Spec Section 4.4.7).
inline fn check_bounds(mem: const Memory&, offset: u64, size: u64) -> bool {
    return offset <= mem.byte_length && size <= (mem.byte_length - offset);
}

// Load primitives (effective address in u64 prevents 32-bit base + offset wraparound)
fn load_u8(mem: const Memory&, addr: u64) -> u8, TrapCode {
    guard check_bounds(mem, addr, 1) else { return 0, TrapCode.MemoryOutOfBounds; }
    return mem.bytes[addr as i64], TrapCode.None;
}

fn load_i8_s(mem: const Memory&, addr: u64) -> i32, TrapCode {
    let b, trap = load_u8(mem, addr);
    guard trap == TrapCode.None else { return 0, trap; }
    let s = (b as! i8) as i32;
    return s, TrapCode.None;
}

fn load_u16_le(mem: const Memory&, addr: u64) -> u16, TrapCode {
    guard check_bounds(mem, addr, 2) else { return 0, TrapCode.MemoryOutOfBounds; }
    let val = gosling_read_u16_le(mem.bytes[..], addr as i64);
    return val, TrapCode.None;
}

fn load_i16_s(mem: const Memory&, addr: u64) -> i32, TrapCode {
    let val, trap = load_u16_le(mem, addr);
    guard trap == TrapCode.None else { return 0, trap; }
    let s = (val as! i16) as i32;
    return s, TrapCode.None;
}

fn load_u32_le(mem: const Memory&, addr: u64) -> u32, TrapCode {
    guard check_bounds(mem, addr, 4) else { return 0, TrapCode.MemoryOutOfBounds; }
    let val = gosling_read_u32_le(mem.bytes[..], addr as i64);
    return val, TrapCode.None;
}

fn load_i32(mem: const Memory&, addr: u64) -> i32, TrapCode {
    let u, trap = load_u32_le(mem, addr);
    return u as! i32, trap;
}

fn load_u64_le(mem: const Memory&, addr: u64) -> u64, TrapCode {
    guard check_bounds(mem, addr, 8) else { return 0, TrapCode.MemoryOutOfBounds; }
    let val = gosling_read_u64_le(mem.bytes[..], addr as i64);
    return val, TrapCode.None;
}

fn load_i64(mem: const Memory&, addr: u64) -> i64, TrapCode {
    let u, trap = load_u64_le(mem, addr);
    return u as! i64, trap;
}

fn load_f32(mem: const Memory&, addr: u64) -> f32, TrapCode {
    let u, trap = load_u32_le(mem, addr);
    return native_f32_from_bits(u), trap;
}

fn load_f64(mem: const Memory&, addr: u64) -> f64, TrapCode {
    let u, trap = load_u64_le(mem, addr);
    return native_f64_from_bits(u), trap;
}

// Store primitives
fn store_u8(mem: Memory&, addr: u64, val: u8) -> TrapCode {
    guard check_bounds(mem, addr, 1) else { return TrapCode.MemoryOutOfBounds; }
    mem.bytes[addr as i64] = val;
    return TrapCode.None;
}

fn store_u16_le(mem: Memory&, addr: u64, val: u16) -> TrapCode {
    guard check_bounds(mem, addr, 2) else { return TrapCode.MemoryOutOfBounds; }
    gosling_write_u16_le(mem.bytes[..], addr as i64, val);
    return TrapCode.None;
}

fn store_u32_le(mem: Memory&, addr: u64, val: u32) -> TrapCode {
    guard check_bounds(mem, addr, 4) else { return TrapCode.MemoryOutOfBounds; }
    gosling_write_u32_le(mem.bytes[..], addr as i64, val);
    return TrapCode.None;
}

fn store_u64_le(mem: Memory&, addr: u64, val: u64) -> TrapCode {
    guard check_bounds(mem, addr, 8) else { return TrapCode.MemoryOutOfBounds; }
    gosling_write_u64_le(mem.bytes[..], addr as i64, val);
    return TrapCode.None;
}

fn store_f32(mem: Memory&, addr: u64, val: f32) -> TrapCode {
    let raw = native_f32_to_bits(val);
    return store_u32_le(mem, addr, raw);
}

fn store_f64(mem: Memory&, addr: u64, val: f64) -> TrapCode {
    let raw = native_f64_to_bits(val);
    return store_u64_le(mem, addr, raw);
}

// Bulk memory operations (W3C Bulk Memory Operations Proposal)
fn memory_copy(mem: Memory&, dst: u32, src: u32, count: u32) -> TrapCode {
    guard check_bounds(mem, dst, count) && check_bounds(mem, src, count) else {
        return TrapCode.MemoryOutOfBounds;
    }
    guard count > 0 else { return TrapCode.None; }
    gosling_mem_copy(mem.bytes[..], dst, src, count);
    return TrapCode.None;
}

fn memory_fill(mem: Memory&, dst: u32, val: u8, count: u32) -> TrapCode {
    guard check_bounds(mem, dst, count) else {
        return TrapCode.MemoryOutOfBounds;
    }
    guard count > 0 else { return TrapCode.None; }
    gosling_mem_fill(mem.bytes[..], dst, val, count);
    return TrapCode.None;
}

fn memory_init(mem: Memory&, dst: u32, data_bytes: const u8[:]) -> TrapCode {
    guard check_bounds(mem, dst, data_bytes.len as u64) else {
        return TrapCode.MemoryOutOfBounds;
    }
    guard data_bytes.len > 0 else { return TrapCode.None; }
    gosling_mem_init(mem.bytes[..], dst, data_bytes, data_bytes.len);
    return TrapCode.None;
}
