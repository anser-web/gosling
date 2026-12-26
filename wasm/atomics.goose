// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Cold-path runtime dispatcher for WebAssembly Threads & Atomics (`IrOp.AtomicOp`).
// Uses C11 seq_cst atomics in `shim/simd.c`; wait/notify operates in deterministic single-agent mode.
namespace gosling;

import std;
import .types;
import .opcodes;
import .ir;
import .memory;
import .module;
import .state;
import .compile_atomics;

extern fn native_atomic_fence() = "gosling_atomic_fence";
extern fn native_atomic_rmw(
    mem:      u8[:],
    byte_off: i64,
    byte_len: i64,
    ea:       u64,
    sub_op:   u32,
    val1:     u64,
    val2:     u64,
    out_trap: i32&,
) -> u64 = "gosling_atomic_rmw";

checkfree inline fn atomic_access_width(sub_op: u32) -> u64 {
    if sub_op == OP_FE_MEMORY_ATOMIC_NOTIFY || sub_op == OP_FE_MEMORY_ATOMIC_WAIT32 { return 4; }
    if sub_op == OP_FE_MEMORY_ATOMIC_WAIT64 { return 8; }
    let k = (sub_op - OP_FE_I32_ATOMIC_LOAD) % 7;
    return match k {
        0 => 4,
        1 => 8,
        2 => 1,
        3 => 2,
        4 => 1,
        5 => 2,
        _ => 4,
    };
}

fn atomic_mem_meta(inst: const Instance&, mem_idx: u32) -> i64, i64, bool, bool {
    if mem_idx >= 4 {
        let ei = (mem_idx as i64) - 4;
        guard ei >= 0 && ei < inst.ext_mems.len else { return 0, 0, false, false; }
        let desc = inst.ext_mems[ei];
        return desc.byte_off, desc.byte_length as! i64, desc.is_shared, true;
    }
    match mem_idx {
        0 => { return 0, inst.mem.byte_length as! i64, inst.mem.is_shared, true; },
        1 => { return 0, inst.mem1.byte_length as! i64, inst.mem1.is_shared, true; },
        2 => { return 0, inst.mem2.byte_length as! i64, inst.mem2.is_shared, true; },
        _ => { return 0, inst.mem3.byte_length as! i64, inst.mem3.is_shared, true; },
    }
}

fn atomic_exec_on_slice(
    mem:       u8[:],
    byte_off:  i64,
    byte_len:  i64,
    is_shared: bool,
    ea:        u64,
    sub_op:    u32,
    val1:      u64,
    val2:      u64,
) -> u64, TrapCode {
    let width = atomic_access_width(sub_op);
    let blen_u64 = byte_len as! u64;
    guard byte_len >= 0 && ea <= blen_u64 && width <= (blen_u64 - ea) else {
        return 0, TrapCode.MemoryOutOfBounds;
    }
    guard (ea & (width - 1)) == 0 else { return 0, TrapCode.UnalignedAtomic; }

    if sub_op == OP_FE_MEMORY_ATOMIC_WAIT32 || sub_op == OP_FE_MEMORY_ATOMIC_WAIT64 {
        guard is_shared else { return 0, TrapCode.ExpectedSharedMemory; }
        let load_op = if sub_op == OP_FE_MEMORY_ATOMIC_WAIT64 {
            OP_FE_I64_ATOMIC_LOAD
        } else {
            OP_FE_I32_ATOMIC_LOAD
        };
        var trap_i: i32 = 0;
        let actual = native_atomic_rmw(mem, byte_off, byte_len, ea, load_op, 0, 0, trap_i);
        if trap_i == 1 { return 0, TrapCode.MemoryOutOfBounds; }
        if trap_i == 2 { return 0, TrapCode.UnalignedAtomic; }
        let exp = if sub_op == OP_FE_MEMORY_ATOMIC_WAIT64 { val1 } else { val1 & 0xFFFFFFFF };
        if actual != exp { return 1, TrapCode.None; }
        // Single-agent deterministic mode: no other thread exists inside one Instance to notify.
        return 2, TrapCode.None;
    }

    if sub_op == OP_FE_MEMORY_ATOMIC_NOTIFY {
        return 0, TrapCode.None;
    }

    var trap_i: i32 = 0;
    let res = native_atomic_rmw(mem, byte_off, byte_len, ea, sub_op, val1, val2, trap_i);
    if trap_i == 1 { return 0, TrapCode.MemoryOutOfBounds; }
    if trap_i == 2 { return 0, TrapCode.UnalignedAtomic; }
    if trap_i != 0 { return 0, TrapCode.UnsupportedOpcode; }
    return res, TrapCode.None;
}

fn exec_cold_atomic(inst: Instance&, mod: const Module&, abs_fp: i64, ins: IrInstr) -> TrapCode {
    let sub_op = ins.imm >> 24;
    if sub_op == OP_FE_ATOMIC_FENCE {
        native_atomic_fence();
        return TrapCode.None;
    }
    let f_end = abs_fp + MAX_FRAME_SLOTS;
    guard abs_fp >= 0 && abs_fp <= f_end && f_end <= inst.regs.len else {
        return TrapCode.ValueStackExhausted;
    }
    let fregs = inst.regs[abs_fp..f_end];
    guard fregs.len == MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }

    let mem_idx = (ins.imm >> 20) & 0xF;
    let cidx = (ins.imm & ATOMIC_OFF_MASK) as i64;
    guard cidx >= 0 && cidx < mod.const64.len else { return TrapCode.InvalidCodeBody; }
    let offset64 = mod.const64[cidx];
    let mi_i: i64 = mem_idx;
    let is_m64 = mi_i >= 0 && mi_i < mod.memories.len && mod.memories[mi_i].limits.is_mem64;

    let raw_addr = if is_m64 { fregs[ins.r1] } else { fregs[ins.r1] & 0xFFFFFFFF };
    guard raw_addr <= (0xFFFFFFFFFFFFFFFF - offset64) else { return TrapCode.MemoryOutOfBounds; }
    let ea = raw_addr + offset64;

    let is_tri = sub_op == OP_FE_MEMORY_ATOMIC_WAIT32
        || sub_op == OP_FE_MEMORY_ATOMIC_WAIT64
        || (sub_op >= OP_FE_I32_ATOMIC_RMW_CMPXCHG && sub_op <= OP_FE_I64_ATOMIC_RMW32_CMPXCHG_U);
    var val1: u64 = 0;
    var val2: u64 = 0;
    if is_tri {
        let base_r = ins.r1 as i64;
        guard base_r >= 0 && base_r + 2 < MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
        val1 = fregs[(base_r + 1) as! u8];
        val2 = fregs[(base_r + 2) as! u8];
    } else {
        val1 = fregs[ins.r2];
    }

    let byte_off, byte_len, is_shared, ok_m = atomic_mem_meta(inst, mem_idx);
    guard ok_m else { return TrapCode.InvalidMemoryIndex; }

    var res: u64 = 0;
    var tr = TrapCode.None;
    match mem_idx {
        0 => { res, tr = atomic_exec_on_slice(inst.mem.bytes[..], 0, byte_len, is_shared, ea, sub_op, val1, val2); },
        1 => { res, tr = atomic_exec_on_slice(inst.mem1.bytes[..], 0, byte_len, is_shared, ea, sub_op, val1, val2); },
        2 => { res, tr = atomic_exec_on_slice(inst.mem2.bytes[..], 0, byte_len, is_shared, ea, sub_op, val1, val2); },
        3 => { res, tr = atomic_exec_on_slice(inst.mem3.bytes[..], 0, byte_len, is_shared, ea, sub_op, val1, val2); },
        _ => {
            res, tr = atomic_exec_on_slice(
                inst.ext_mem_bytes[..], byte_off, byte_len, is_shared, ea, sub_op, val1, val2,
            );
        },
    }
    guard tr == TrapCode.None else { return tr; }

    let is_store = sub_op >= OP_FE_I32_ATOMIC_STORE && sub_op <= OP_FE_I64_ATOMIC_STORE32;
    if !is_store {
        fregs[ins.r0] = res;
    }
    return TrapCode.None;
}
