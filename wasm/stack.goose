// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Resizable, limit-bounded Value, Call, Control Frame, and Local storage stacks.
// Conforms strictly to W3C WebAssembly Core Specification Section 4.4 & 4.5.
namespace gosling;

import std;
import .types;

// Value Stack
struct ValueStack {
    max_cap: i64      = 16384,
    top:     i64      = 0,
    data:    Val[>..] = [],
}

fn init_value_stack(vs: ValueStack&, max_cap: i64 = 16384) {
    vs.max_cap = max(max_cap, 1);
    vs.top = 0;
}

inline fn is_empty(vs: const ValueStack&) -> bool {
    return vs.top <= 0;
}

inline fn len(vs: const ValueStack&) -> i64 {
    return vs.top;
}

inline fn push(vs: ValueStack&, v: Val) -> TrapCode {
    guard vs.top < vs.max_cap else {
        return TrapCode.ValueStackExhausted;
    }
    if vs.top == vs.data.len {
        vs.data.push(v);
    } else {
        vs.data[vs.top] = v;
    }
    vs.top += 1;
    return TrapCode.None;
}

inline fn pop(vs: ValueStack&) -> Val, TrapCode {
    guard vs.top > 0 else {
        return Val { .. }, TrapCode.ValueStackUnderflow;
    }
    vs.top -= 1;
    return vs.data[vs.top], TrapCode.None;
}

inline fn peek(vs: const ValueStack&) -> Val, TrapCode {
    guard vs.top > 0 else {
        return Val { .. }, TrapCode.ValueStackUnderflow;
    }
    return vs.data[vs.top - 1], TrapCode.None;
}

inline fn reset(vs: ValueStack&, height: i64 = 0) {
    vs.top = max(0, min(height, vs.data.len));
}

// Control-flow Block / Loop / If Frame
struct ControlFrame {
    is_loop:            bool = false,
    start_ip:           i64  = 0,
    end_ip:             i64  = 0,
    else_ip:            i64  = -1,
    value_stack_height: i64  = 0,
    params_arity:       u32  = 0,
    arity:              u32  = 0,
}

struct ControlStack {
    max_cap: i64               = 1024,
    top:     i64               = 0,
    frames:  ControlFrame[>..] = [],
}

fn init_control_stack(cs: ControlStack&, max_cap: i64 = 1024) {
    cs.max_cap = max(max_cap, 1);
    cs.top = 0;
}

inline fn is_empty(cs: const ControlStack&) -> bool {
    return cs.top <= 0;
}

inline fn len(cs: const ControlStack&) -> i64 {
    return cs.top;
}

inline fn push(cs: ControlStack&, frame: ControlFrame) -> TrapCode {
    guard cs.top < cs.max_cap else {
        return TrapCode.CallStackExhausted;
    }
    if cs.top == cs.frames.len {
        cs.frames.push(frame);
    } else {
        cs.frames[cs.top] = frame;
    }
    cs.top += 1;
    return TrapCode.None;
}

inline fn pop(cs: ControlStack&) -> ControlFrame, TrapCode {
    guard cs.top > 0 else {
        return ControlFrame { .. }, TrapCode.CallStackExhausted;
    }
    cs.top -= 1;
    return cs.frames[cs.top], TrapCode.None;
}

inline fn peek(cs: const ControlStack&, depth: i64 = 0) -> ControlFrame, TrapCode {
    let idx = cs.top - 1 - depth;
    guard idx >= 0 && idx < cs.top else {
        return ControlFrame { .. }, TrapCode.CallStackExhausted;
    }
    return cs.frames[idx], TrapCode.None;
}

inline fn unwind_to(cs: ControlStack&, target_top: i64) {
    cs.top = max(0, min(target_top, cs.top));
}

// Function Call Activation Frame
struct CallFrame {
    func_idx:           u32 = 0,
    ip:                 i64 = 0,
    return_ip:          i64 = 0,
    local_base:         i64 = 0,
    local_count:        i64 = 0,
    value_stack_base:   i64 = 0,
    control_stack_base: i64 = 0,
    result_count:       u32 = 0,
}

struct CallStack {
    max_cap: i64            = 1024,
    top:     i64            = 0,
    frames:  CallFrame[>..] = [],
}

fn init_call_stack(cs: CallStack&, max_cap: i64 = 1024) {
    cs.max_cap = max(max_cap, 1);
    cs.top = 0;
}

inline fn is_empty(cs: const CallStack&) -> bool {
    return cs.top <= 0;
}

inline fn len(cs: const CallStack&) -> i64 {
    return cs.top;
}

inline fn push(cs: CallStack&, frame: CallFrame) -> TrapCode {
    guard cs.top < cs.max_cap else {
        return TrapCode.CallStackExhausted;
    }
    if cs.top == cs.frames.len {
        cs.frames.push(frame);
    } else {
        cs.frames[cs.top] = frame;
    }
    cs.top += 1;
    return TrapCode.None;
}

inline fn pop(cs: CallStack&) -> CallFrame, TrapCode {
    guard cs.top > 0 else {
        return CallFrame { .. }, TrapCode.CallStackExhausted;
    }
    cs.top -= 1;
    return cs.frames[cs.top], TrapCode.None;
}

inline fn peek(cs: const CallStack&) -> CallFrame, TrapCode {
    guard cs.top > 0 else {
        return CallFrame { .. }, TrapCode.CallStackExhausted;
    }
    return cs.frames[cs.top - 1], TrapCode.None;
}

inline fn unwind_to(cs: CallStack&, target_top: i64) {
    cs.top = max(0, min(target_top, cs.top));
}

// Local variable storage pool
struct LocalStorage {
    max_cap: i64      = 32768,
    top:     i64      = 0,
    locals:  Val[>..] = [],
}

fn init_local_storage(storage: LocalStorage&, max_cap: i64 = 32768) {
    storage.max_cap = max(max_cap, 1);
    storage.top = 0;
}

fn reserve_locals(storage: LocalStorage&, new_top: i64) -> TrapCode {
    guard new_top >= 0 && new_top <= storage.max_cap else {
        return TrapCode.CallStackExhausted;
    }
    if new_top > storage.locals.len {
        storage.locals.resize(new_top, Val { .. });
    }
    return TrapCode.None;
}

inline fn get_local(storage: const LocalStorage&, base: i64, local_idx: u32, max_count: i64) -> Val, TrapCode {
    let idx = local_idx as i64;
    let offset = base + idx;
    guard idx < max_count && offset >= 0 && offset < storage.top else {
        return Val { .. }, TrapCode.InvalidLocalIndex;
    }
    return storage.locals[offset], TrapCode.None;
}

inline fn set_local(storage: LocalStorage&, base: i64, local_idx: u32, max_count: i64, val: Val) -> TrapCode {
    let idx = local_idx as i64;
    let offset = base + idx;
    guard idx < max_count && offset >= 0 && offset < storage.top else {
        return TrapCode.InvalidLocalIndex;
    }
    storage.locals[offset] = val;
    return TrapCode.None;
}
