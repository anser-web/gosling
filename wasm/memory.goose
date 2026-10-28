// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Linear memory storage and bounds-checked load/store primitives for WebAssembly.
// Strictly adheres to W3C WebAssembly Core Specification Section 2.3.6 & 4.5.3.
namespace gosling;

import std;
import core from "..";
import wasm.types;

const WASM_PAGE_SIZE: u32 = 65536;
const MAX_MEMORY_PAGES: u32 = 16; // 1 MB default bounded capacity (16 * 64KB)
const MAX_MEMORY_BYTES: i64 = 1048576;

struct Memory {
    pages: u32 = 0,
    max_pages: u32 = 16,
    has_max: bool = false,
    byte_length: u32 = 0,
    bytes: u8[1048576] = [0; 1048576],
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

fn new_memory(min_pages: u32, max_pages_in: u32, has_max_in: bool) -> Memory {
    let p = if min_pages > MAX_MEMORY_PAGES { MAX_MEMORY_PAGES } else { min_pages };
    var m = Memory {
        pages: p,
        max_pages: if max_pages_in > MAX_MEMORY_PAGES { MAX_MEMORY_PAGES } else { max_pages_in },
        has_max: has_max_in,
        byte_length: p * WASM_PAGE_SIZE,
        bytes: [0; 1048576],
    };
    return m;
}

inline fn memory_size(mem: const Memory&) -> u32 {
    return mem.pages;
}

fn memory_grow(mem: Memory&, delta_pages: u32) -> i32 {
    if delta_pages == 0 {
        return mem.pages as! i32;
    }
    let prev_pages = mem.pages;
    let new_pages = prev_pages + delta_pages;
    if new_pages < prev_pages { // overflow check
        return -1;
    }
    if mem.has_max && new_pages > mem.max_pages {
        return -1;
    }
    if new_pages > MAX_MEMORY_PAGES {
        return -1;
    }

    let prev_bytes = (prev_pages as! i64) * 65536;
    let delta_bytes = (delta_pages as! i64) * 65536;
    gosling_mem_fill(mem.bytes[..], prev_bytes, 0, delta_bytes);

    mem.pages = new_pages;
    mem.byte_length = new_pages * WASM_PAGE_SIZE;
    return prev_pages as! i32;
}

// Memory boundary check with precomputed byte_length comparison
inline fn check_bounds(mem: const Memory&, offset: u32, size: u32) -> bool {
    let effective_end = (offset as u64) + size;
    return effective_end <= mem.byte_length;
}

// Load primitives
fn load_u8(mem: const Memory&, addr: u32) -> u8, TrapCode {
    guard check_bounds(mem, addr, 1) else { return 0, TrapCode.MemoryOutOfBounds; }
    return mem.bytes[addr], TrapCode.None;
}

fn load_i8_s(mem: const Memory&, addr: u32) -> i32, TrapCode {
    let b, trap = load_u8(mem, addr);
    guard trap == TrapCode.None else { return 0, trap; }
    let s = (b as i8) as i32;
    return s, TrapCode.None;
}

fn load_u16_le(mem: const Memory&, addr: u32) -> u16, TrapCode {
    guard check_bounds(mem, addr, 2) else { return 0, TrapCode.MemoryOutOfBounds; }
    let val = gosling_read_u16_le(mem.bytes[..], addr);
    return val, TrapCode.None;
}

fn load_i16_s(mem: const Memory&, addr: u32) -> i32, TrapCode {
    let val, trap = load_u16_le(mem, addr);
    guard trap == TrapCode.None else { return 0, trap; }
    let s = (val as i16) as i32;
    return s, TrapCode.None;
}

fn load_u32_le(mem: const Memory&, addr: u32) -> u32, TrapCode {
    guard check_bounds(mem, addr, 4) else { return 0, TrapCode.MemoryOutOfBounds; }
    let val = gosling_read_u32_le(mem.bytes[..], addr);
    return val, TrapCode.None;
}

fn load_i32(mem: const Memory&, addr: u32) -> i32, TrapCode {
    let u, trap = load_u32_le(mem, addr);
    return u as! i32, trap;
}

fn load_u64_le(mem: const Memory&, addr: u32) -> u64, TrapCode {
    guard check_bounds(mem, addr, 8) else { return 0, TrapCode.MemoryOutOfBounds; }
    let val = gosling_read_u64_le(mem.bytes[..], addr);
    return val, TrapCode.None;
}

fn load_i64(mem: const Memory&, addr: u32) -> i64, TrapCode {
    let u, trap = load_u64_le(mem, addr);
    return u as! i64, trap;
}

fn load_f32(mem: const Memory&, addr: u32) -> f32, TrapCode {
    let u, trap = load_u32_le(mem, addr);
    return native_f32_from_bits(u), trap;
}

fn load_f64(mem: const Memory&, addr: u32) -> f64, TrapCode {
    let u, trap = load_u64_le(mem, addr);
    return native_f64_from_bits(u), trap;
}

// Store primitives
fn store_u8(mem: Memory&, addr: u32, val: u8) -> TrapCode {
    guard check_bounds(mem, addr, 1) else { return TrapCode.MemoryOutOfBounds; }
    mem.bytes[addr] = val;
    return TrapCode.None;
}

fn store_u16_le(mem: Memory&, addr: u32, val: u16) -> TrapCode {
    guard check_bounds(mem, addr, 2) else { return TrapCode.MemoryOutOfBounds; }
    gosling_write_u16_le(mem.bytes[..], addr, val);
    return TrapCode.None;
}

fn store_u32_le(mem: Memory&, addr: u32, val: u32) -> TrapCode {
    guard check_bounds(mem, addr, 4) else { return TrapCode.MemoryOutOfBounds; }
    gosling_write_u32_le(mem.bytes[..], addr, val);
    return TrapCode.None;
}

fn store_u64_le(mem: Memory&, addr: u32, val: u64) -> TrapCode {
    guard check_bounds(mem, addr, 8) else { return TrapCode.MemoryOutOfBounds; }
    gosling_write_u64_le(mem.bytes[..], addr, val);
    return TrapCode.None;
}

fn store_f32(mem: Memory&, addr: u32, val: f32) -> TrapCode {
    let raw = native_f32_to_bits(val);
    return store_u32_le(mem, addr, raw);
}

fn store_f64(mem: Memory&, addr: u32, val: f64) -> TrapCode {
    let raw = native_f64_to_bits(val);
    return store_u64_le(mem, addr, raw);
}

// Bulk memory operations (RFC / W3C Bulk Memory Operations Proposal)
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
    guard check_bounds(mem, dst, data_bytes.len as! u32) else {
        return TrapCode.MemoryOutOfBounds;
    }
    guard data_bytes.len > 0 else { return TrapCode.None; }
    gosling_mem_init(mem.bytes[..], dst, data_bytes, data_bytes.len);
    return TrapCode.None;
}
