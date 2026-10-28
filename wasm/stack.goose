// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Bounded Value, Call, and Control Frame Stacks for zero-allocation execution.
// Conforms strictly to W3C WebAssembly Core Specification Section 4.4 & 4.5.
namespace gosling;

import std;
import wasm.types;

const MAX_VALUE_STACK: i64 = 2048;
const MAX_CALL_FRAMES: i64 = 256;
const MAX_CONTROL_FRAMES: i64 = 256;
const MAX_LOCALS: i64 = 512;

// Value Stack
struct ValueStack {
    data: Val[2048] = [Val { .. }; 2048],
    top: i64 = 0,
}

fn new_value_stack() -> ValueStack {
    return ValueStack {
        data: [Val { .. }; 2048],
        top: 0,
    };
}

inline fn is_empty(vs: const ValueStack&) -> bool {
    return vs.top <= 0;
}

inline fn len(vs: const ValueStack&) -> i64 {
    return vs.top;
}

inline fn push(vs: ValueStack&, v: Val) -> TrapCode {
    guard vs.top < MAX_VALUE_STACK else {
        return TrapCode.ValueStackExhausted;
    }
    vs.data[vs.top] = v;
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
    vs.top = if height < 0 { 0 } else if height > MAX_VALUE_STACK { MAX_VALUE_STACK } else { height };
}

// Control-flow Block / Loop / If Frame
struct ControlFrame {
    is_loop: bool = false,
    start_ip: i64 = 0,
    end_ip: i64 = 0,
    else_ip: i64 = -1,
    value_stack_height: i64 = 0,
    result_type: ValType = ValType.EmptyBlock,
    arity: u32 = 0,
}

struct ControlStack {
    frames: ControlFrame[256] = [ControlFrame { .. }; 256],
    top: i64 = 0,
}

fn new_control_stack() -> ControlStack {
    return ControlStack {
        frames: [ControlFrame { .. }; 256],
        top: 0,
    };
}

inline fn is_empty(cs: const ControlStack&) -> bool {
    return cs.top <= 0;
}

inline fn len(cs: const ControlStack&) -> i64 {
    return cs.top;
}

inline fn push(cs: ControlStack&, frame: ControlFrame) -> TrapCode {
    guard cs.top < MAX_CONTROL_FRAMES else {
        return TrapCode.CallStackExhausted;
    }
    cs.frames[cs.top] = frame;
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
    cs.top = if target_top < 0 { 0 } else if target_top > cs.top { cs.top } else { target_top };
}

// Function Call Activation Frame
struct CallFrame {
    func_idx: u32 = 0,
    ip: i64 = 0,
    return_ip: i64 = 0,
    local_base: i64 = 0,
    local_count: i64 = 0,
    value_stack_base: i64 = 0,
    control_stack_base: i64 = 0,
    result_count: u32 = 0,
}

struct CallStack {
    frames: CallFrame[256] = [CallFrame { .. }; 256],
    top: i64 = 0,
}

fn new_call_stack() -> CallStack {
    return CallStack {
        frames: [CallFrame { .. }; 256],
        top: 0,
    };
}

inline fn is_empty(cs: const CallStack&) -> bool {
    return cs.top <= 0;
}

inline fn len(cs: const CallStack&) -> i64 {
    return cs.top;
}

inline fn push(cs: CallStack&, frame: CallFrame) -> TrapCode {
    guard cs.top < MAX_CALL_FRAMES else {
        return TrapCode.CallStackExhausted;
    }
    cs.frames[cs.top] = frame;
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
    cs.top = if target_top < 0 { 0 } else if target_top > cs.top { cs.top } else { target_top };
}

// Local variable storage pool
struct LocalStorage {
    locals: Val[512] = [Val { .. }; 512],
    top: i64 = 0,
}

fn new_local_storage() -> LocalStorage {
    return LocalStorage {
        locals: [Val { .. }; 512],
        top: 0,
    };
}

inline fn get_local(storage: const LocalStorage&, base: i64, local_idx: u32, max_count: i64) -> Val, TrapCode {
    let offset = base + local_idx;
    guard local_idx < max_count && offset < storage.top && offset >= 0 else {
        return Val { .. }, TrapCode.InvalidLocalIndex;
    }
    return storage.locals[offset], TrapCode.None;
}

inline fn set_local(storage: LocalStorage&, base: i64, local_idx: u32, max_count: i64, v: Val) -> TrapCode {
    let offset = base + local_idx;
    guard local_idx < max_count && offset < storage.top && offset >= 0 else {
        return TrapCode.InvalidLocalIndex;
    }
    storage.locals[offset] = v;
    return TrapCode.None;
}

inline fn unwind_to(storage: LocalStorage&, target_top: i64) {
    storage.top = if target_top < 0 { 0 } else if target_top > storage.top { storage.top } else { target_top };
}
