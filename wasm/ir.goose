// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Compact 8-byte register-machine intermediate representation (IR) for gosling.
// Uses 8-bit register indices (0..255) paired with a 256-slot frame slice so Goose BCE
// elides 100% of register bounds checks at compile time.
namespace gosling;

import std;

const MAX_FRAME_SLOTS: i64 = 256;

// Sub-opcode tags stored in `IrInstr.imm` for cold unary/cmp/conversion/SIMD dispatch.
const FOP_ABS:     u32 = 0;
const FOP_NEG:     u32 = 1;
const FOP_CEIL:    u32 = 2;
const FOP_FLOOR:   u32 = 3;
const FOP_TRUNC:   u32 = 4;
const FOP_NEAREST: u32 = 5;
const FOP_SQRT:    u32 = 6;

const FMM_MIN:      u32 = 0;
const FMM_MAX:      u32 = 1;
const FMM_COPYSIGN: u32 = 2;

const FCMP_EQ: u32 = 0;
const FCMP_NE: u32 = 1;
const FCMP_LT: u32 = 2;
const FCMP_GT: u32 = 3;
const FCMP_LE: u32 = 4;
const FCMP_GE: u32 = 5;

// Dense unit enum (1-byte tag in Goose -> single C `switch` jump table).
enum IrOp {
    Nop,
    TrapUnreach,

    // Control flow & fused compare-and-branch (imm = target_pc)
    Br,
    BrIf,
    BrIfZero,
    BrIfI32Eq,
    BrIfI32Ne,
    BrIfI32LtS,
    BrIfI32LtU,
    BrIfI32GtS,
    BrIfI32GtU,
    BrIfI32LeS,
    BrIfI32LeU,
    BrIfI32GeS,
    BrIfI32GeU,
    BrIfI32EqImm,
    BrIfI32NeImm,
    BrIfI32LtSImm,
    BrIfI32LtUImm,
    BrIfI32GtSImm,
    BrIfI32GtUImm,
    BrIfI32LeSImm,
    BrIfI32LeUImm,
    BrIfI32GeSImm,
    BrIfI32GeUImm,
    BrIfF64Lt,
    BrIfF64Gt,
    BrIfF64Le,
    BrIfF64Ge,
    BrIfNotF64Lt,
    BrIfNotF64Gt,
    BrIfNotF64Le,
    BrIfNotF64Ge,
    BrIfF64LtConst,
    BrIfF64GtConst,
    BrIfF64LeConst,
    BrIfF64GeConst,
    BrIfNotF64LtConst,
    BrIfNotF64GtConst,
    BrIfNotF64LeConst,
    BrIfNotF64GeConst,

    // Loop counter & branch superinstructions (add/inc/dec + compare + branch in 1 dispatch)
    I32AddBrIfLeS,
    I32AddBrIfLtS,
    I32AddBrIfLeU,
    I32AddBrIfLtU,
    I32AddBrIfNe,
    I32IncBrIfLtS,
    I32IncBrIfLeS,
    I32IncBrIfLtU,
    I32IncBrIfLeU,
    I32IncBrIfNe,
    I32AddImmBrIfNe,
    I32DecBrIf,
    F64AddBrIfGtConst,
    BrTable,

    // Calls & returns
    CallInternal,
    CallImport,
    CallIndirect,
    Ret0,
    Ret1,
    RetI32Add,
    RetN,

    // Moves, constants, globals, references, select
    Mov,
    MovV128,
    ConstU32,
    Const64,
    Select,
    GlobalGet,
    GlobalSet,
    RefNull,
    RefIsNull,
    RefFunc,

    // Linear memory loads & stores (imm = offset; *Add variants wrap base+imm in u32)
    I32Load,
    I32LoadAdd,
    I64Load,
    F32Load,
    F64Load,
    I32Load8S,
    I32Load8U,
    I32Load8UAdd,
    I32Load16S,
    I32Load16U,
    I64Load8S,
    I64Load8U,
    I64Load16S,
    I64Load16U,
    I64Load32S,
    I64Load32U,
    I32Store,
    I32StoreAdd,
    I64Store,
    I32Store8,
    I32Store8Imm,
    I32Store8ImmAdd,
    I32Store16,
    I64Store8,
    I64Store16,
    I64Store32,
    MemorySize,
    MemoryGrow,

    // i32 register-register & immediate ALU
    I32Add,
    I32Sub,
    I32Mul,
    I32DivS,
    I32DivU,
    I32RemS,
    I32RemU,
    I32And,
    I32Or,
    I32Xor,
    I32Shl,
    I32ShrS,
    I32ShrU,
    I32Rotl,
    I32Rotr,
    I32AddImm,
    I32SubImm,
    I32MulImm,
    I32AndImm,
    I32OrImm,
    I32XorImm,
    I32ShlImm,
    I32ShrSImm,
    I32ShrUImm,
    I32RotlImm,
    I32RotrImm,
    I32XorRotlImm,
    I32AddRotlImm,
    I32XorShrUImm,

    // i32 unary & comparisons
    I32Eqz,
    I32Clz,
    I32Ctz,
    I32Popcnt,
    I32Eq,
    I32Ne,
    I32LtS,
    I32LtU,
    I32GtS,
    I32GtU,
    I32LeS,
    I32LeU,
    I32GeS,
    I32GeU,
    I32EqImm,
    I32NeImm,
    I32LtSImm,
    I32LtUImm,
    I32GtSImm,
    I32GtUImm,
    I32LeSImm,
    I32LeUImm,
    I32GeSImm,
    I32GeUImm,

    // i64 ALU, unary & comparisons
    I64Add,
    I64Sub,
    I64Mul,
    I64MulConst,
    I64XorMulConst,
    I64DivS,
    I64DivU,
    I64RemS,
    I64RemU,
    I64And,
    I64Or,
    I64Xor,
    I64Shl,
    I64ShrS,
    I64ShrU,
    I64ShrUImm,
    I64Rotl,
    I64Rotr,
    I64Eqz,
    I64Clz,
    I64Ctz,
    I64Popcnt,
    I64Eq,
    I64Ne,
    I64LtS,
    I64LtU,
    I64GtS,
    I64GtU,
    I64LeS,
    I64LeU,
    I64GeS,
    I64GeU,

    // f32 & f64 arithmetic, unary, min/max & comparisons
    F32Add,
    F32Sub,
    F32Mul,
    F32Div,
    F32Unary,
    F32MinMax,
    F32Cmp,
    F64Add,
    F64Sub,
    F64Mul,
    F64Div,
    F64AddConst,
    F64SubConst,
    F64MulConst,
    F64MulAdd,
    F64SubAdd,
    F64Unary,
    F64MinMax,
    F64Cmp,
    F64CmpConst,

    // Conversions (fast inline + cold dispatcher)
    I32WrapI64,
    I64ExtendI32S,
    I64ExtendI32U,
    F64ConvertI32S,
    F64ConvertI32U,
    F32ConvertI32S,
    F32ConvertI32U,
    F64PromoteF32,
    F32DemoteF64,
    I32Extend8S,
    I32Extend16S,
    I64Extend8S,
    I64Extend16S,
    I64Extend32S,
    ConvCold,

    // Cold table, 0xFC bulk memory/table, 0xFD 128-bit SIMD, tail calls, multi-memory, and extended-frame ops
    TableGet,
    TableSet,
    BulkOp,
    WideArith,
    V128Load,
    V128Store,
    V128Const,
    SimdMem,
    SimdOp,
    SimdShuffle,
    SimdBitselect,
    SimdTernary,
    SelectV128,
    GlobalGetV128,
    GlobalSetV128,
    RetV128,
    ReturnCall,
    ReturnCallIndirect,
    CallRef,
    ReturnCallRef,
    RefAsNonNull,
    Throw,
    ThrowRef,
    MemLoadIdx,
    MemStoreIdx,
    MemLoad64,
    MemStore64,
    MemorySizeIdx,
    MemoryGrowIdx,
    MemoryGrow64,
    LocalGetExt,
    LocalSetExt,
    CallExt,
    AtomicOp,
}

// 8-byte fixed-width register-machine instruction (single 64-bit load, 8 ops per cache line).
struct IrInstr {
    imm: u32  = 0,
    op:  IrOp = IrOp.Nop,
    r0:  u8   = 0,
    r1:  u8   = 0,
    r2:  u8   = 0,
}

// Compact 12-byte activation record for the flat register-machine call stack.
// Explicit 3-byte padding matches C `gosling_jit_frame` (`sizeof == 12`) and JIT `rbp * 12` stride.
struct FastCallFrame {
    return_pc: u32 = 0,
    prev_fp:   u32 = 0,
    ret_slot:  u8  = 0,
    pad0:      u8  = 0,
    pad1:      u8  = 0,
    pad2:      u8  = 0,
}

// Jump table descriptor for `br_table` referencing a contiguous span in `Module.br_targets`.
struct BrTableDesc {
    start:      u32 = 0,
    count:      u32 = 0,
    default_pc: u32 = 0,
}
