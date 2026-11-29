// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly type definitions, sandbox limits, value representations, traps, and errors.
// Conforms strictly to W3C WebAssembly Core Specification 1.0 & 2.0.
namespace gosling;

import std;
import binary;

const REF_NULL_BITS: u64 = 0xFFFFFFFF;

// Packed Wasm 3.0 reference-type qualifier (parallel to `ValType`; 0 = abstract nullable default).
//   bit 31: non-nullable (`(ref ht)`)
//   bit 30: concrete type index in bits 0..29 (`(ref [null] $t)`)
const REFQ_NON_NULL: u32 = 0x80000000;
const REFQ_CONCRETE: u32 = 0x40000000;
const REFQ_IDX_MASK: u32 = 0x3FFFFFFF;

enum ValType {
    I32,
    I64,
    F32,
    F64,
    V128,
    FuncRef,
    ExternRef,
    ExnRef,
    EmptyBlock,
}

checkfree inline fn is_ref_type(vt: ValType) -> bool {
    return vt == ValType.FuncRef || vt == ValType.ExternRef || vt == ValType.ExnRef;
}

fn parse_val_type(byte_val: u8) -> ValType, bool {
    match byte_val {
        0x7F => { return ValType.I32, true; },
        0x7E => { return ValType.I64, true; },
        0x7D => { return ValType.F32, true; },
        0x7C => { return ValType.F64, true; },
        0x7B => { return ValType.V128, true; },
        0x70 => { return ValType.FuncRef, true; },
        0x6F => { return ValType.ExternRef, true; },
        0x69 => { return ValType.ExnRef, true; },
        0x40 => { return ValType.EmptyBlock, true; },
        _ => { return ValType.EmptyBlock, false; },
    }
}

// Configurable resource ceilings enforced at module parse and sandbox execution time.
struct SandboxLimits {
    max_memory_pages:     u32  = 256,    // 16 MiB default (up to 65536 = 4 GiB)
    max_table_elements:   u32  = 4096,
    max_types:            u32  = 4096,
    max_functions:        u32  = 16384,
    max_imports:          u32  = 512,
    max_exports:          u32  = 4096,
    max_globals:          u32  = 4096,
    max_data_segments:    u32  = 4096,
    max_elem_segments:    u32  = 1024,
    max_locals_per_fn:    u32  = 4096,
    max_br_table_targets: u32  = 65536,
    max_call_depth:       i64  = 1024,
    max_value_stack:      i64  = 16384,
    max_control_depth:    i64  = 1024,
    max_total_locals:     i64  = 32768,
    initial_fuel:         u64  = 10000000, // 10M instructions default
    enable_fuel:          bool = true,
}

struct Limits {
    min:      u32  = 0,
    max:      u32  = 0,
    min64:    u64  = 0,
    max64:    u64  = 0,
    has_max:  bool = false,
    is_mem64: bool = false,
}

struct MemoryType {
    limits: Limits = Limits { .. },
}

struct TableType {
    elem_type: ValType = ValType.FuncRef,
    ref_qual:  u32     = 0,
    limits:    Limits  = Limits { .. },
}

struct GlobalType {
    val_type: ValType = ValType.I32,
    ref_qual: u32     = 0,
    is_mut:   bool    = false,
}

// Compact function signature referencing spans inside `Module.type_vals` / `Module.type_quals`.
struct FuncType {
    param_start:  u32 = 0,
    param_len:    u16 = 0,
    result_start: u32 = 0,
    result_len:   u16 = 0,
    rec_size:     u16 = 1,
    rec_pos:      u16 = 0,
}

checkfree fn func_type_equals(type_vals: const ValType[:], a: const FuncType&, b: const FuncType&) -> bool {
    guard a.param_len == b.param_len && a.result_len == b.result_len
        && a.rec_size == b.rec_size && a.rec_pos == b.rec_pos
    else {
        return false;
    }
    let ap_s:  i64 = a.param_start;
    let bp_s:  i64 = b.param_start;
    let p_len: i64 = a.param_len;
    let ap_e = ap_s + p_len;
    let bp_e = bp_s + p_len;
    guard ap_s >= 0 && ap_s <= ap_e && ap_e <= type_vals.len else { return false; }
    guard bp_s >= 0 && bp_s <= bp_e && bp_e <= type_vals.len else { return false; }
    guard type_vals[ap_s..ap_e] == type_vals[bp_s..bp_e] else { return false; }

    let ar_s:  i64 = a.result_start;
    let br_s:  i64 = b.result_start;
    let r_len: i64 = a.result_len;
    let ar_e = ar_s + r_len;
    let br_e = br_s + r_len;
    guard ar_s >= 0 && ar_s <= ar_e && ar_e <= type_vals.len else { return false; }
    guard br_s >= 0 && br_s <= br_e && br_e <= type_vals.len else { return false; }
    return type_vals[ar_s..ar_e] == type_vals[br_s..br_e];
}

checkfree fn func_type_equals_full(
    type_vals:  const ValType[:],
    type_quals: const u32[:],
    a:          const FuncType&,
    b:          const FuncType&,
) -> bool {
    guard func_type_equals(type_vals, a, b) else { return false; }
    let ap_s:  i64 = a.param_start;
    let bp_s:  i64 = b.param_start;
    let p_len: i64 = a.param_len;
    let ap_e = ap_s + p_len;
    let bp_e = bp_s + p_len;
    guard ap_s >= 0 && ap_s <= ap_e && ap_e <= type_quals.len else { return false; }
    guard bp_s >= 0 && bp_s <= bp_e && bp_e <= type_quals.len else { return false; }
    guard type_quals[ap_s..ap_e] == type_quals[bp_s..bp_e] else { return false; }

    let ar_s:  i64 = a.result_start;
    let br_s:  i64 = b.result_start;
    let r_len: i64 = a.result_len;
    let ar_e = ar_s + r_len;
    let br_e = br_s + r_len;
    guard ar_s >= 0 && ar_s <= ar_e && ar_e <= type_quals.len else { return false; }
    guard br_s >= 0 && br_s <= br_e && br_e <= type_quals.len else { return false; }
    return type_quals[ar_s..ar_e] == type_quals[br_s..br_e];
}

// Bounded runtime value representation.
// Stores up to 64-bit scalar payload in `bits`, or 128-bit vector payload across `bits` and `bits_hi`.
struct Val {
    kind:    ValType = ValType.I32,
    bits:    u64     = 0,
    bits_hi: u64     = 0,
}

inline fn val_i32(v: i32) -> Val {
    return Val { kind: ValType.I32, bits: v as! u32 };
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

extern fn native_trunc_sat_f32_s(val: f32) -> i32 = "gosling_trunc_sat_f32_s";
extern fn native_trunc_sat_f32_u(val: f32) -> u32 = "gosling_trunc_sat_f32_u";
extern fn native_trunc_sat_f64_s(val: f64) -> i32 = "gosling_trunc_sat_f64_s";
extern fn native_trunc_sat_f64_u(val: f64) -> u32 = "gosling_trunc_sat_f64_u";
extern fn native_trunc_sat_f32_s64(val: f32) -> i64 = "gosling_trunc_sat_f32_s64";
extern fn native_trunc_sat_f32_u64(val: f32) -> u64 = "gosling_trunc_sat_f32_u64";
extern fn native_trunc_sat_f64_s64(val: f64) -> i64 = "gosling_trunc_sat_f64_s64";
extern fn native_trunc_sat_f64_u64(val: f64) -> u64 = "gosling_trunc_sat_f64_u64";

extern fn native_trunc_f32_s(val: f32, out: i32&) -> i32 = "gosling_trunc_f32_s";
extern fn native_trunc_f32_u(val: f32, out: u32&) -> i32 = "gosling_trunc_f32_u";
extern fn native_trunc_f64_s(val: f64, out: i32&) -> i32 = "gosling_trunc_f64_s";
extern fn native_trunc_f64_u(val: f64, out: u32&) -> i32 = "gosling_trunc_f64_u";
extern fn native_trunc_f32_s64(val: f32, out: i64&) -> i32 = "gosling_trunc_f32_s64";
extern fn native_trunc_f32_u64(val: f32, out: u64&) -> i32 = "gosling_trunc_f32_u64";
extern fn native_trunc_f64_s64(val: f64, out: i64&) -> i32 = "gosling_trunc_f64_s64";
extern fn native_trunc_f64_u64(val: f64, out: u64&) -> i32 = "gosling_trunc_f64_u64";

extern fn native_f32_abs(x: f32) -> f32 = "gosling_f32_abs";
extern fn native_f32_neg(x: f32) -> f32 = "gosling_f32_neg";
extern fn native_f32_ceil(x: f32) -> f32 = "gosling_f32_ceil";
extern fn native_f32_floor(x: f32) -> f32 = "gosling_f32_floor";
extern fn native_f32_trunc(x: f32) -> f32 = "gosling_f32_trunc";
extern fn native_f32_nearest(x: f32) -> f32 = "gosling_f32_nearest";
extern fn native_f32_sqrt(x: f32) -> f32 = "gosling_f32_sqrt";
extern fn native_f32_min(a: f32, b: f32) -> f32 = "gosling_f32_min";
extern fn native_f32_max(a: f32, b: f32) -> f32 = "gosling_f32_max";
extern fn native_f32_copysign(x: f32, y: f32) -> f32 = "gosling_f32_copysign";

extern fn native_f64_abs(x: f64) -> f64 = "gosling_f64_abs";
extern fn native_f64_neg(x: f64) -> f64 = "gosling_f64_neg";
extern fn native_f64_ceil(x: f64) -> f64 = "gosling_f64_ceil";
extern fn native_f64_floor(x: f64) -> f64 = "gosling_f64_floor";
extern fn native_f64_trunc(x: f64) -> f64 = "gosling_f64_trunc";
extern fn native_f64_nearest(x: f64) -> f64 = "gosling_f64_nearest";
extern fn native_f64_sqrt(x: f64) -> f64 = "gosling_f64_sqrt";
extern fn native_f64_min(a: f64, b: f64) -> f64 = "gosling_f64_min";
extern fn native_f64_max(a: f64, b: f64) -> f64 = "gosling_f64_max";
extern fn native_f64_copysign(x: f64, y: f64) -> f64 = "gosling_f64_copysign";

extern fn native_os_random(dst: u8[:]) -> i32 = "gosling_os_random";

inline fn val_f32(v: f32) -> Val {
    return Val { kind: ValType.F32, bits: binary::bits_of_f32(v) };
}

inline fn val_f64(v: f64) -> Val {
    return Val { kind: ValType.F64, bits: binary::bits_of_f64(v) };
}

inline fn val_funcref(func_idx: u32) -> Val {
    return Val { kind: ValType.FuncRef, bits: func_idx };
}

inline fn val_externref(ref_idx: u32) -> Val {
    return Val { kind: ValType.ExternRef, bits: ref_idx };
}

inline fn val_null_ref(vt: ValType) -> Val {
    return Val { kind: vt, bits: REF_NULL_BITS };
}

inline fn as_i32(v: const Val&) -> i32 {
    return (v.bits as! u32) as! i32;
}

inline fn as_u32(v: const Val&) -> u32 {
    return v.bits as! u32;
}

inline fn as_i64(v: const Val&) -> i64 {
    return v.bits as! i64;
}

inline fn as_u64(v: const Val&) -> u64 {
    return v.bits;
}

inline fn as_f32(v: const Val&) -> f32 {
    return binary::f32_of_bits(v.bits as! u32);
}

inline fn as_f64(v: const Val&) -> f64 {
    return binary::f64_of_bits(v.bits);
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
    OutOfFuel,
    UnsupportedOpcode,
    WasiExit,
    HostTrap,
    UnknownImport,
    IncompatibleImportType,
    UncaughtException,
    NullReference,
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
        OutOfFuel => "execution fuel exhausted",
        UnsupportedOpcode => "unsupported opcode",
        WasiExit => "wasi proc_exit called",
        HostTrap => "host trap",
        UnknownImport => "unknown import",
        IncompatibleImportType => "incompatible import type",
        UncaughtException => "uncaught exception",
        NullReference => "null reference",
    };
}

enum WasmError {
    Ok,
    InvalidMagic,
    InvalidVersion,
    MalformedSectionId,
    InvalidSectionOrder,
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
    MemoryLimitExceeded,
    TableLimitExceeded,
    DuplicateExport,
    InvalidCodeBody,
    TypeValidationFailed,
    ValidationFailed,
    ExportNotFound,
    ImportNotLinked,
}

fn wasm_error_name(err: WasmError) -> const u8[:] {
    return match err {
        Ok => "ok",
        InvalidMagic => "invalid magic number (expected \\0asm)",
        InvalidVersion => "unsupported wasm binary version",
        MalformedSectionId => "malformed section id",
        InvalidSectionOrder => "out-of-order or duplicate wasm section",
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
        MemoryLimitExceeded => "memory pages exceed sandbox limit",
        TableLimitExceeded => "table size exceeds sandbox limit",
        DuplicateExport => "duplicate export symbol name",
        InvalidCodeBody => "malformed function code body",
        TypeValidationFailed => "type validation failed",
        ValidationFailed => "bytecode validation failed",
        ExportNotFound => "requested export symbol was not found",
        ImportNotLinked => "unresolved required import symbol",
    };
}
