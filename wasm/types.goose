// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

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
const REFQ_POLY_REF: u32 = 0x20000000;
const REFQ_IDX_MASK: u32 = 0x1FFFFFFF;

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
    max_tags:             u32  = 4096,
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
    min:       u32  = 0,
    max:       u32  = 0,
    min64:     u64  = 0,
    max64:     u64  = 0,
    has_max:   bool = false,
    is_mem64:  bool = false,
    is_shared: bool = false,
}

struct MemoryType {
    limits: Limits = Limits { .. },
}

struct TableType {
    elem_type:       ValType = ValType.FuncRef,
    ref_qual:        u32     = 0,
    limits:          Limits  = Limits { .. },
    has_init:        bool    = false,
    init_val:        u32     = 0xFFFFFFFF,
    init_global_idx: i32     = -1,
    init_is_func:    bool    = false,
}

struct GlobalType {
    val_type: ValType = ValType.I32,
    ref_qual: u32     = 0,
    is_mut:   bool    = false,
}

// Compact function signature referencing spans inside `Module.type_vals` / `Module.type_quals`.
struct FuncType {
    param_start:  u32  = 0,
    param_len:    u16  = 0,
    result_start: u32  = 0,
    result_len:   u16  = 0,
    rec_size:     u16  = 1,
    rec_pos:      u16  = 0,
    super_idx:    i32  = -1,
    is_final:     bool = true,
}

checkfree fn func_type_equals(type_vals: const ValType[:], a: const FuncType&, b: const FuncType&) -> bool {
    guard a.param_len == b.param_len && a.result_len == b.result_len
        && a.rec_size == b.rec_size && a.rec_pos == b.rec_pos
        && a.is_final == b.is_final && (a.super_idx < 0) == (b.super_idx < 0)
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

// Compares two concrete type indices referenced inside rec-groups `(a_rec..a_rec+rsize)` and `(b_rec..b_rec+rsize)`
// per W3C Wasm 3.0 iso-recursive type equivalence (normalizing intra-group back/forward indices).
checkfree recursive fn rec_ref_idx_equal(
    a_types:  const FuncType[:],
    a_vals:   const ValType[:],
    a_quals:  const u32[:],
    a_rec:    i64,
    ta:       i64,
    b_types:  const FuncType[:],
    b_vals:   const ValType[:],
    b_quals:  const u32[:],
    b_rec:    i64,
    tb:       i64,
    rsize:    i64,
    same_mod: bool,
    depth:    i64,
) -> bool {
    let a_in = ta >= a_rec && ta < a_rec + rsize;
    let b_in = tb >= b_rec && tb < b_rec + rsize;
    if a_in || b_in {
        return a_in && b_in && (ta - a_rec) == (tb - b_rec);
    }
    return types_iso_equal(a_types, a_vals, a_quals, ta, b_types, b_vals, b_quals, tb, same_mod, depth + 1);
}

// Compares two qualifier slices inside rec-group siblings for W3C Wasm 3.0 iso-recursive equivalence.
checkfree recursive fn rec_quals_equal(
    a_types:  const FuncType[:],
    a_vals:   const ValType[:],
    a_quals:  const u32[:],
    a_rec:    i64,
    a_start:  i64,
    b_types:  const FuncType[:],
    b_vals:   const ValType[:],
    b_quals:  const u32[:],
    b_rec:    i64,
    b_start:  i64,
    cnt:      i64,
    rsize:    i64,
    same_mod: bool,
    depth:    i64,
) -> bool {
    let a_end = a_start + cnt;
    let b_end = b_start + cnt;
    guard a_start >= 0 && a_start <= a_end && a_end <= a_vals.len && a_end <= a_quals.len else { return false; }
    guard b_start >= 0 && b_start <= b_end && b_end <= b_vals.len && b_end <= b_quals.len else { return false; }
    guard a_vals[a_start..a_end] == b_vals[b_start..b_end] else { return false; }
    let aqs = a_quals[a_start..a_end];
    let bqs = b_quals[b_start..b_end];
    guard aqs.len == cnt && bqs.len == cnt else { return false; }
    for k in cnt {
        let aq = aqs[k];
        let bq = bqs[k];
        guard (aq & REFQ_NON_NULL) == (bq & REFQ_NON_NULL)
            && (aq & REFQ_CONCRETE) == (bq & REFQ_CONCRETE)
        else {
            return false;
        }
        if (aq & REFQ_CONCRETE) != 0 {
            let ta: i64 = aq & REFQ_IDX_MASK;
            let tb: i64 = bq & REFQ_IDX_MASK;
            guard rec_ref_idx_equal(
                a_types, a_vals, a_quals, a_rec, ta,
                b_types, b_vals, b_quals, b_rec, tb,
                rsize, same_mod, depth,
            ) else {
                return false;
            }
        }
    }
    return true;
}

// W3C Wasm 3.0 iso-recursive equivalence between `a_types[ai]` and `b_types[bi]` (intra-module or cross-module).
// Compares rec-group size, position, finality, supertypes, and every sibling member in both rec groups.
checkfree recursive fn types_iso_equal(
    a_types:  const FuncType[:],
    a_vals:   const ValType[:],
    a_quals:  const u32[:],
    ai:       i64,
    b_types:  const FuncType[:],
    b_vals:   const ValType[:],
    b_quals:  const u32[:],
    bi:       i64,
    same_mod: bool,
    depth:    i64 = 0,
) -> bool {
    guard depth < 64 && ai >= 0 && ai < a_types.len && bi >= 0 && bi < b_types.len else { return false; }
    if same_mod && ai == bi { return true; }
    let at = a_types[ai];
    let bt = b_types[bi];
    guard at.rec_size == bt.rec_size && at.rec_pos == bt.rec_pos else { return false; }
    let rsize: i64 = at.rec_size;
    let a_rec = ai - at.rec_pos;
    let b_rec = bi - bt.rec_pos;
    let a_end = a_rec + rsize;
    let b_end = b_rec + rsize;
    guard rsize >= 1 && a_rec >= 0 && a_rec <= a_end && a_end <= a_types.len
        && b_rec >= 0 && b_rec <= b_end && b_end <= b_types.len
    else {
        return false;
    }
    let a_grp = a_types[a_rec..a_end];
    let b_grp = b_types[b_rec..b_end];
    guard a_grp.len == rsize && b_grp.len == rsize else { return false; }
    for s in rsize {
        let sa = a_grp[s];
        let sb = b_grp[s];
        guard sa.is_final == sb.is_final
            && sa.param_len == sb.param_len
            && sa.result_len == sb.result_len
            && (sa.super_idx < 0) == (sb.super_idx < 0)
        else {
            return false;
        }
        if sa.super_idx >= 0 {
            guard rec_ref_idx_equal(
                a_types, a_vals, a_quals, a_rec, sa.super_idx,
                b_types, b_vals, b_quals, b_rec, sb.super_idx,
                rsize, same_mod, depth,
            ) else {
                return false;
            }
        }
        guard rec_quals_equal(
            a_types, a_vals, a_quals, a_rec, sa.param_start,
            b_types, b_vals, b_quals, b_rec, sb.param_start,
            sa.param_len, rsize, same_mod, depth,
        ) else {
            return false;
        }
        guard rec_quals_equal(
            a_types, a_vals, a_quals, a_rec, sa.result_start,
            b_types, b_vals, b_quals, b_rec, sb.result_start,
            sa.result_len, rsize, same_mod, depth,
        ) else {
            return false;
        }
    }
    return true;
}

// Checks Wasm 3.0 nominal subtyping `a_types[ai] <: b_types[bi]` by walking `super_idx` up to iso-recursive equality.
checkfree fn type_is_subtype_cross(
    a_types:  const FuncType[:],
    a_vals:   const ValType[:],
    a_quals:  const u32[:],
    ai:       i64,
    b_types:  const FuncType[:],
    b_vals:   const ValType[:],
    b_quals:  const u32[:],
    bi:       i64,
    same_mod: bool,
) -> bool {
    var cur = ai;
    for _ in 64 {
        guard cur >= 0 && cur < a_types.len else { return false; }
        if types_iso_equal(a_types, a_vals, a_quals, cur, b_types, b_vals, b_quals, bi, same_mod, 0) {
            return true;
        }
        let sup: i64 = a_types[cur].super_idx;
        if sup < 0 { return false; }
        cur = sup;
    }
    return false;
}

checkfree inline fn type_is_subtype(
    types:      const FuncType[:],
    type_vals:  const ValType[:],
    type_quals: const u32[:],
    ai:         i64,
    ei:         i64,
) -> bool {
    return type_is_subtype_cross(types, type_vals, type_quals, ai, types, type_vals, type_quals, ei, true);
}

// Intra-module value-type subtyping on plain type slices (used by decoder, validator, and subtype verification).
checkfree fn val_type_matches_slices(
    types:      const FuncType[:],
    type_vals:  const ValType[:],
    type_quals: const u32[:],
    act_vt:     ValType,
    act_rq:     u32,
    exp_vt:     ValType,
    exp_rq:     u32,
) -> bool {
    guard act_vt == exp_vt else { return false; }
    if !is_ref_type(act_vt) { return true; }
    if (exp_rq & REFQ_NON_NULL) != 0 && (act_rq & REFQ_NON_NULL) == 0 { return false; }
    if (exp_rq & REFQ_CONCRETE) != 0 {
        guard (act_rq & REFQ_CONCRETE) != 0 else { return false; }
        let ai: i64 = act_rq & REFQ_IDX_MASK;
        let ei: i64 = exp_rq & REFQ_IDX_MASK;
        return type_is_subtype(types, type_vals, type_quals, ai, ei);
    }
    return true;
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
    UnalignedAtomic,
    ExpectedSharedMemory,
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
        UnalignedAtomic => "unaligned atomic",
        ExpectedSharedMemory => "expected shared memory",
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
