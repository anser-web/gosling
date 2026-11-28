// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Mutable WebAssembly sandbox execution state and shared scalar helpers.
// Decoupled from immutable validated `Module` blueprints and interpreter loops.
namespace gosling;

import std;
import binary;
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
    kind:         StepKind = StepKind.Done,
    trap:         TrapCode = TrapCode.None,
    import_idx:   u32      = 0,
    args_base:    i64      = 0,
    grow_delta:   u32      = 0,
    grow_dst:     i64      = 0,
    grow_mem_idx: u32      = 0,
}

// Resumable Sans-IO execution cursor. Isolates `base_fp` and `base_csp` for re-entrant calls.
struct ExecState {
    pc:              i64  = 0,
    fp:              i64  = 0,
    csp:             i64  = 0,
    base_fp:         i64  = 0,
    base_csp:        i64  = 0,
    fuel:            u64  = 0,
    fuel_on:         bool = true,
    intercept_grow:  bool = false,
    pending_import:  bool = false,
    pending_imp_idx: u32  = 0,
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
        _ => false,
    };
}

fn inst_table_size(inst: const Instance&, tbl_idx: u32) -> u32 {
    return match tbl_idx {
        0 => table_size(inst.tbl),
        1 => table_size(inst.tbl1),
        2 => table_size(inst.tbl2),
        3 => table_size(inst.tbl3),
        _ => 0,
    };
}

fn inst_table_get(inst: const Instance&, tbl_idx: u32, elem_idx: u32) -> u32, TrapCode {
    match tbl_idx {
        0 => { return table_get(inst.tbl, elem_idx); },
        1 => { return table_get(inst.tbl1, elem_idx); },
        2 => { return table_get(inst.tbl2, elem_idx); },
        3 => { return table_get(inst.tbl3, elem_idx); },
        _ => { return 0, TrapCode.TableOutOfBounds; },
    }
}

fn inst_table_get_raw(inst: const Instance&, tbl_idx: u32, elem_idx: u32) -> u32, TrapCode {
    match tbl_idx {
        0 => { return table_get_raw(inst.tbl, elem_idx); },
        1 => { return table_get_raw(inst.tbl1, elem_idx); },
        2 => { return table_get_raw(inst.tbl2, elem_idx); },
        3 => { return table_get_raw(inst.tbl3, elem_idx); },
        _ => { return TABLE_UNINITIALIZED, TrapCode.TableOutOfBounds; },
    }
}

fn inst_table_set(inst: Instance&, tbl_idx: u32, elem_idx: u32, val: u32) -> TrapCode {
    return match tbl_idx {
        0 => table_set(inst.tbl, elem_idx, val),
        1 => table_set(inst.tbl1, elem_idx, val),
        2 => table_set(inst.tbl2, elem_idx, val),
        3 => table_set(inst.tbl3, elem_idx, val),
        _ => TrapCode.TableOutOfBounds,
    };
}

fn inst_table_grow(inst: Instance&, tbl_idx: u32, delta: u32, init_val: u32) -> i32 {
    return match tbl_idx {
        0 => table_grow(inst.tbl, delta, init_val),
        1 => table_grow(inst.tbl1, delta, init_val),
        2 => table_grow(inst.tbl2, delta, init_val),
        3 => table_grow(inst.tbl3, delta, init_val),
        _ => -1,
    };
}

fn inst_table_init(inst: Instance&, tbl_idx: u32, dst_offset: u32, funcs: const u32[:]) -> TrapCode {
    return match tbl_idx {
        0 => table_init(inst.tbl, dst_offset, funcs),
        1 => table_init(inst.tbl1, dst_offset, funcs),
        2 => table_init(inst.tbl2, dst_offset, funcs),
        3 => table_init(inst.tbl3, dst_offset, funcs),
        _ => TrapCode.TableOutOfBounds,
    };
}

fn inst_table_fill(inst: Instance&, tbl_idx: u32, dst: u32, val: u32, cnt: u32) -> TrapCode {
    return match tbl_idx {
        0 => table_fill(inst.tbl, dst, val, cnt),
        1 => table_fill(inst.tbl1, dst, val, cnt),
        2 => table_fill(inst.tbl2, dst, val, cnt),
        3 => table_fill(inst.tbl3, dst, val, cnt),
        _ => TrapCode.TableOutOfBounds,
    };
}

fn inst_table_copy(inst: Instance&, dst_t: u32, src_t: u32, dst: u32, src: u32, cnt: u32) -> TrapCode {
    if dst_t == src_t {
        return match dst_t {
            0 => table_copy(inst.tbl, dst, src, cnt),
            1 => table_copy(inst.tbl1, dst, src, cnt),
            2 => table_copy(inst.tbl2, dst, src, cnt),
            3 => table_copy(inst.tbl3, dst, src, cnt),
            _ => TrapCode.TableOutOfBounds,
        };
    }
    guard dst_t < 4 && src_t < 4 else { return TrapCode.TableOutOfBounds; }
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

inline fn inst_init_memory(
    inst:           Instance&,
    mem_idx:        u32,
    min_pages:      u32,
    max_pages:      u32,
    has_max:        bool,
    hard_max_pages: u32,
) -> bool {
    return match mem_idx {
        0 => init_memory(inst.mem, min_pages, max_pages, has_max, hard_max_pages),
        1 => init_memory(inst.mem1, min_pages, max_pages, has_max, hard_max_pages),
        2 => init_memory(inst.mem2, min_pages, max_pages, has_max, hard_max_pages),
        3 => init_memory(inst.mem3, min_pages, max_pages, has_max, hard_max_pages),
        _ => false,
    };
}

fn inst_memory_size(inst: const Instance&, mem_idx: u32) -> u32 {
    return match mem_idx {
        0 => memory_size(inst.mem),
        1 => memory_size(inst.mem1),
        2 => memory_size(inst.mem2),
        3 => memory_size(inst.mem3),
        _ => 0,
    };
}

fn inst_memory_grow(inst: Instance&, mem_idx: u32, delta: u32) -> i32 {
    return match mem_idx {
        0 => memory_grow(inst.mem, delta),
        1 => memory_grow(inst.mem1, delta),
        2 => memory_grow(inst.mem2, delta),
        3 => memory_grow(inst.mem3, delta),
        _ => -1,
    };
}

fn inst_memory_check_bounds(inst: const Instance&, mem_idx: u32, off: u64, size: u64) -> bool {
    return match mem_idx {
        0 => check_bounds(inst.mem, off, size),
        1 => check_bounds(inst.mem1, off, size),
        2 => check_bounds(inst.mem2, off, size),
        3 => check_bounds(inst.mem3, off, size),
        _ => false,
    };
}

fn inst_memory_fill(inst: Instance&, mem_idx: u32, dst: u32, val: u8, cnt: u32) -> TrapCode {
    return match mem_idx {
        0 => memory_fill(inst.mem, dst, val, cnt),
        1 => memory_fill(inst.mem1, dst, val, cnt),
        2 => memory_fill(inst.mem2, dst, val, cnt),
        3 => memory_fill(inst.mem3, dst, val, cnt),
        _ => TrapCode.InvalidMemoryIndex,
    };
}

fn inst_memory_init(inst: Instance&, mem_idx: u32, dst: u32, data_bytes: const u8[:]) -> TrapCode {
    return match mem_idx {
        0 => memory_init(inst.mem, dst, data_bytes),
        1 => memory_init(inst.mem1, dst, data_bytes),
        2 => memory_init(inst.mem2, dst, data_bytes),
        3 => memory_init(inst.mem3, dst, data_bytes),
        _ => TrapCode.InvalidMemoryIndex,
    };
}

fn inst_memory_slice(inst: const Instance&, mem_idx: u32, off: u32, cnt: u32) -> const u8[:], bool {
    let a = off as u64;
    let c = cnt as u64;
    guard inst_memory_check_bounds(inst, mem_idx, a, c) else { return "", false; }
    let s = a as i64;
    let e = (a + c) as i64;
    guard s >= 0 && s <= e else { return "", false; }
    match mem_idx {
        0 => { if e <= inst.mem.bytes.len { return inst.mem.bytes[s..e], true; } return "", false; },
        1 => { if e <= inst.mem1.bytes.len { return inst.mem1.bytes[s..e], true; } return "", false; },
        2 => { if e <= inst.mem2.bytes.len { return inst.mem2.bytes[s..e], true; } return "", false; },
        3 => { if e <= inst.mem3.bytes.len { return inst.mem3.bytes[s..e], true; } return "", false; },
        _ => { return "", false; },
    }
}

fn inst_memory_copy(inst: Instance&, dst_m: u32, src_m: u32, dst: u32, src: u32, cnt: u32) -> TrapCode {
    if dst_m == src_m {
        return match dst_m {
            0 => memory_copy(inst.mem, dst, src, cnt),
            1 => memory_copy(inst.mem1, dst, src, cnt),
            2 => memory_copy(inst.mem2, dst, src, cnt),
            3 => memory_copy(inst.mem3, dst, src, cnt),
            _ => TrapCode.InvalidMemoryIndex,
        };
    }
    guard inst_memory_check_bounds(inst, dst_m, dst, cnt)
        && inst_memory_check_bounds(inst, src_m, src, cnt)
    else {
        return TrapCode.MemoryOutOfBounds;
    }
    guard cnt > 0 else { return TrapCode.None; }
    let s = src as i64;
    let e = ((src as u64) + cnt) as i64;
    guard s >= 0 && s <= e else { return TrapCode.MemoryOutOfBounds; }
    return match src_m {
        0 => if e <= inst.mem.bytes.len { inst_memory_init(inst, dst_m, dst, inst.mem.bytes[s..e]) } else { TrapCode.MemoryOutOfBounds },
        1 => if e <= inst.mem1.bytes.len { inst_memory_init(inst, dst_m, dst, inst.mem1.bytes[s..e]) } else { TrapCode.MemoryOutOfBounds },
        2 => if e <= inst.mem2.bytes.len { inst_memory_init(inst, dst_m, dst, inst.mem2.bytes[s..e]) } else { TrapCode.MemoryOutOfBounds },
        3 => if e <= inst.mem3.bytes.len { inst_memory_init(inst, dst_m, dst, inst.mem3.bytes[s..e]) } else { TrapCode.MemoryOutOfBounds },
        _ => TrapCode.InvalidMemoryIndex,
    };
}

fn inst_memory_load(inst: const Instance&, mem_idx: u32, kind: u8, addr: u64) -> u64, TrapCode {
    match mem_idx {
        0 => { return mem_load_by_kind(inst.mem, kind, addr); },
        1 => { return mem_load_by_kind(inst.mem1, kind, addr); },
        2 => { return mem_load_by_kind(inst.mem2, kind, addr); },
        3 => { return mem_load_by_kind(inst.mem3, kind, addr); },
        _ => { return 0, TrapCode.InvalidMemoryIndex; },
    }
}

fn inst_memory_store(inst: Instance&, mem_idx: u32, kind: u8, addr: u64, val: u64) -> TrapCode {
    return match mem_idx {
        0 => mem_store_by_kind(inst.mem, kind, addr, val),
        1 => mem_store_by_kind(inst.mem1, kind, addr, val),
        2 => mem_store_by_kind(inst.mem2, kind, addr, val),
        3 => mem_store_by_kind(inst.mem3, kind, addr, val),
        _ => TrapCode.InvalidMemoryIndex,
    };
}

fn inst_memory_v128_load(inst: const Instance&, mem_idx: u32, addr: u64) -> u64, u64, TrapCode {
    match mem_idx {
        0 => { return load_v128(inst.mem, addr); },
        1 => { return load_v128(inst.mem1, addr); },
        2 => { return load_v128(inst.mem2, addr); },
        3 => { return load_v128(inst.mem3, addr); },
        _ => { return 0, 0, TrapCode.InvalidMemoryIndex; },
    }
}

fn inst_memory_v128_store(inst: Instance&, mem_idx: u32, addr: u64, lo: u64, hi: u64) -> TrapCode {
    return match mem_idx {
        0 => store_v128(inst.mem, addr, lo, hi),
        1 => store_v128(inst.mem1, addr, lo, hi),
        2 => store_v128(inst.mem2, addr, lo, hi),
        3 => store_v128(inst.mem3, addr, lo, hi),
        _ => TrapCode.InvalidMemoryIndex,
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
        fuel = 0;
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
        if mod.uses_v128 {
            inst.v128_hi.resize(next_cap, 0);
        }
    }
    return TrapCode.None;
}
