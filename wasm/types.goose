// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly type definitions, value representations, traps, and errors.
// Conforms strictly to W3C WebAssembly Core Specification 1.0 & 2.0.
namespace gosling;

import std;

enum ValType {
    I32,
    I64,
    F32,
    F64,
    V128,
    FuncRef,
    ExternRef,
    EmptyBlock,
}

fn val_type_name(vt: ValType) -> const u8[:] {
    return match vt {
        I32 => "i32",
        I64 => "i64",
        F32 => "f32",
        F64 => "f64",
        V128 => "v128",
        FuncRef => "funcref",
        ExternRef => "externref",
        EmptyBlock => "empty",
    };
}

fn val_type_to_byte(vt: ValType) -> u8 {
    return match vt {
        I32 => 0x7F,
        I64 => 0x7E,
        F32 => 0x7D,
        F64 => 0x7C,
        V128 => 0x7B,
        FuncRef => 0x70,
        ExternRef => 0x6F,
        EmptyBlock => 0x40,
    };
}

fn parse_val_type(byte_val: u8) -> ValType, bool {
    if byte_val == 0x7F { return ValType.I32, true; }
    if byte_val == 0x7E { return ValType.I64, true; }
    if byte_val == 0x7D { return ValType.F32, true; }
    if byte_val == 0x7C { return ValType.F64, true; }
    if byte_val == 0x7B { return ValType.V128, true; }
    if byte_val == 0x70 { return ValType.FuncRef, true; }
    if byte_val == 0x6F { return ValType.ExternRef, true; }
    if byte_val == 0x40 { return ValType.EmptyBlock, true; }
    return ValType.EmptyBlock, false;
}

struct Limits {
    min: u32 = 0,
    max: u32 = 0,
    has_max: bool = false,
}

struct MemoryType {
    limits: Limits = Limits { .. },
}

struct TableType {
    elem_type: ValType = ValType.FuncRef,
    limits: Limits = Limits { .. },
}

struct GlobalType {
    val_type: ValType = ValType.I32,
    is_mut: bool = false,
}

struct FuncType {
    params: ValType[..16] = [],
    results: ValType[..8] = [],
}

fn func_type_equals(a: const FuncType&, b: const FuncType&) -> bool {
    guard a.params.len == b.params.len && a.results.len == b.results.len else { return false; }
    for i in a.params.len {
        if a.params[i] != b.params[i] { return false; }
    }
    for i in a.results.len {
        if a.results[i] != b.results[i] { return false; }
    }
    return true;
}

// Bounded runtime value representation.
// Stores up to 64-bit scalar payload inside `bits`, or 128-bit vector payload across `bits` (lo) and `bits_hi` (hi).
struct Val {
    kind: ValType = ValType.I32,
    bits: u64 = 0,
    bits_hi: u64 = 0,
}

inline fn val_v128(lo: u64, hi: u64) -> Val {
    return Val { kind: ValType.V128, bits: lo, bits_hi: hi };
}

inline fn as_v128(v: const Val&) -> u64, u64 {
    return v.bits, v.bits_hi;
}

inline fn val_i32(v: i32) -> Val {
    return Val { kind: ValType.I32, bits: (v as! u32) };
}

inline fn val_u32(v: u32) -> Val {
    return Val { kind: ValType.I32, bits: v };
}

inline fn val_i64(v: i64) -> Val {
    return Val { kind: ValType.I64, bits: v as! u64 };
}

inline fn val_u64(v: u64) -> Val {
    return Val { kind: ValType.I64, bits: v };
}

extern fn native_f32_to_bits(f: f32) -> u32 = "gosling_f32_to_bits";
extern fn native_f32_from_bits(u: u32) -> f32 = "gosling_f32_from_bits";
extern fn native_f64_to_bits(d: f64) -> u64 = "gosling_f64_to_bits";
extern fn native_f64_from_bits(u: u64) -> f64 = "gosling_f64_from_bits";

extern fn native_trunc_sat_f32_s(val: f32) -> i32 = "gosling_trunc_sat_f32_s";
extern fn native_trunc_sat_f32_u(val: f32) -> u32 = "gosling_trunc_sat_f32_u";
extern fn native_trunc_sat_f64_s(val: f64) -> i32 = "gosling_trunc_sat_f64_s";
extern fn native_trunc_sat_f64_u(val: f64) -> u32 = "gosling_trunc_sat_f64_u";
extern fn native_trunc_sat_f32_s64(val: f32) -> i64 = "gosling_trunc_sat_f32_s64";
extern fn native_trunc_sat_f32_u64(val: f32) -> u64 = "gosling_trunc_sat_f32_u64";
extern fn native_trunc_sat_f64_s64(val: f64) -> i64 = "gosling_trunc_sat_f64_s64";
extern fn native_trunc_sat_f64_u64(val: f64) -> u64 = "gosling_trunc_sat_f64_u64";

inline fn val_f32(v: f32) -> Val {
    return Val { kind: ValType.F32, bits: native_f32_to_bits(v) };
}

inline fn val_f64(v: f64) -> Val {
    return Val { kind: ValType.F64, bits: native_f64_to_bits(v) };
}

inline fn val_funcref(func_idx: u32) -> Val {
    return Val { kind: ValType.FuncRef, bits: func_idx };
}

inline fn val_externref(ref_idx: u32) -> Val {
    return Val { kind: ValType.ExternRef, bits: ref_idx };
}

inline fn as_i32(v: const Val&) -> i32 {
    return (v.bits as u32) as! i32;
}

inline fn as_u32(v: const Val&) -> u32 {
    return v.bits as u32;
}

inline fn as_i64(v: const Val&) -> i64 {
    return v.bits as! i64;
}

inline fn as_u64(v: const Val&) -> u64 {
    return v.bits;
}

inline fn as_f32(v: const Val&) -> f32 {
    return native_f32_from_bits(v.bits as u32);
}

inline fn as_f64(v: const Val&) -> f64 {
    return native_f64_from_bits(v.bits);
}

enum TrapCode {
    None,
    Unreachable,
    IntegerOverflow,
    IntegerDivideByZero,
    InvalidConversionToInteger,
    MemoryOutOfBounds,
    TableOutOfBounds,
    IndirectCallTypeMismatch,
    UninitializedElement,
    CallStackExhausted,
    ValueStackExhausted,
    ValueStackUnderflow,
    InvalidLocalIndex,
    InvalidGlobalIndex,
    InvalidFunctionIndex,
    InvalidTypeIndex,
    InvalidTableIndex,
    InvalidMemoryIndex,
    ImmutableGlobal,
    TypeMismatch,
    InvalidCodeBody,
    WasiExit,
    HostTrap,
}

fn trap_code_name(t: TrapCode) -> const u8[:] {
    return match t {
        None => "none",
        Unreachable => "unreachable instruction executed",
        IntegerOverflow => "integer overflow",
        IntegerDivideByZero => "integer divide by zero",
        InvalidConversionToInteger => "invalid conversion to integer",
        MemoryOutOfBounds => "out of bounds memory access",
        TableOutOfBounds => "out of bounds table access",
        IndirectCallTypeMismatch => "indirect call type mismatch",
        UninitializedElement => "uninitialized element",
        CallStackExhausted => "call stack exhausted",
        ValueStackExhausted => "value stack exhausted",
        ValueStackUnderflow => "value stack underflow",
        InvalidLocalIndex => "invalid local variable index",
        InvalidGlobalIndex => "invalid global variable index",
        InvalidFunctionIndex => "invalid function index",
        InvalidTypeIndex => "invalid type index",
        InvalidTableIndex => "invalid table index",
        InvalidMemoryIndex => "invalid memory index",
        ImmutableGlobal => "cannot mutate immutable global",
        TypeMismatch => "type mismatch",
        InvalidCodeBody => "invalid bytecode instruction stream",
        WasiExit => "wasi proc_exit called",
        HostTrap => "host trap",
    };
}

enum WasmError {
    Ok,
    InvalidMagic,
    InvalidVersion,
    MalformedSectionId,
    UnexpectedEof,
    SectionSizeMismatch,
    InvalidLeb128,
    InvalidValType,
    InvalidUtf8,
    TooManyTypes,
    TooManyFunctions,
    TooManyTables,
    TooManyMemories,
    TooManyGlobals,
    TooManyExports,
    TooManyImports,
    TooManyDataSegments,
    TooManyElementSegments,
    InvalidCodeBody,
    TypeValidationFailed,
    ExportNotFound,
    ImportNotLinked,
}

fn wasm_error_name(err: WasmError) -> const u8[:] {
    return match err {
        Ok => "ok",
        InvalidMagic => "invalid magic number (expected \\0asm)",
        InvalidVersion => "unsupported wasm binary version",
        MalformedSectionId => "malformed section id",
        UnexpectedEof => "unexpected end of wasm bytecode",
        SectionSizeMismatch => "section size mismatch",
        InvalidLeb128 => "invalid leb128 integer encoding",
        InvalidValType => "unrecognized value type",
        InvalidUtf8 => "invalid utf8 name",
        TooManyTypes => "module exceeds maximum type capacity",
        TooManyFunctions => "module exceeds maximum function capacity",
        TooManyTables => "module exceeds maximum table capacity",
        TooManyMemories => "module exceeds maximum memory capacity",
        TooManyGlobals => "module exceeds maximum global capacity",
        TooManyExports => "module exceeds maximum export capacity",
        TooManyImports => "module exceeds maximum import capacity",
        TooManyDataSegments => "module exceeds maximum data segment capacity",
        TooManyElementSegments => "module exceeds maximum element segment capacity",
        InvalidCodeBody => "malformed function code body",
        TypeValidationFailed => "type validation failed",
        ExportNotFound => "requested export symbol was not found",
        ImportNotLinked => "unresolved required import symbol",
    };
}
