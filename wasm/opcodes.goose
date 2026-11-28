// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly instruction opcode definitions and mnemonic identifiers.
// Conforms strictly to W3C WebAssembly Core Specification Section 5.4.
namespace gosling;

import std;

// Control flow instructions
const OP_UNREACHABLE:          u8 = 0x00;
const OP_NOP:                  u8 = 0x01;
const OP_BLOCK:                u8 = 0x02;
const OP_LOOP:                 u8 = 0x03;
const OP_IF:                   u8 = 0x04;
const OP_ELSE:                 u8 = 0x05;
const OP_END:                  u8 = 0x0B;
const OP_BR:                   u8 = 0x0C;
const OP_BR_IF:                u8 = 0x0D;
const OP_BR_TABLE:             u8 = 0x0E;
const OP_RETURN:               u8 = 0x0F;
const OP_CALL:                 u8 = 0x10;
const OP_CALL_INDIRECT:        u8 = 0x11;
const OP_RETURN_CALL:          u8 = 0x12;
const OP_RETURN_CALL_INDIRECT: u8 = 0x13;

// Parametric instructions
const OP_DROP:         u8 = 0x1A;
const OP_SELECT:       u8 = 0x1B;
const OP_SELECT_TYPED: u8 = 0x1C;

// Variable instructions
const OP_LOCAL_GET:  u8 = 0x20;
const OP_LOCAL_SET:  u8 = 0x21;
const OP_LOCAL_TEE:  u8 = 0x22;
const OP_GLOBAL_GET: u8 = 0x23;
const OP_GLOBAL_SET: u8 = 0x24;

// Table instructions
const OP_TABLE_GET: u8 = 0x25;
const OP_TABLE_SET: u8 = 0x26;

// Memory load instructions
const OP_I32_LOAD:     u8 = 0x28;
const OP_I64_LOAD:     u8 = 0x29;
const OP_F32_LOAD:     u8 = 0x2A;
const OP_F64_LOAD:     u8 = 0x2B;
const OP_I32_LOAD8_S:  u8 = 0x2C;
const OP_I32_LOAD8_U:  u8 = 0x2D;
const OP_I32_LOAD16_S: u8 = 0x2E;
const OP_I32_LOAD16_U: u8 = 0x2F;
const OP_I64_LOAD8_S:  u8 = 0x30;
const OP_I64_LOAD8_U:  u8 = 0x31;
const OP_I64_LOAD16_S: u8 = 0x32;
const OP_I64_LOAD16_U: u8 = 0x33;
const OP_I64_LOAD32_S: u8 = 0x34;
const OP_I64_LOAD32_U: u8 = 0x35;

// Memory store instructions
const OP_I32_STORE:   u8 = 0x36;
const OP_I64_STORE:   u8 = 0x37;
const OP_F32_STORE:   u8 = 0x38;
const OP_F64_STORE:   u8 = 0x39;
const OP_I32_STORE8:  u8 = 0x3A;
const OP_I32_STORE16: u8 = 0x3B;
const OP_I64_STORE8:  u8 = 0x3C;
const OP_I64_STORE16: u8 = 0x3D;
const OP_I64_STORE32: u8 = 0x3E;
const OP_MEMORY_SIZE: u8 = 0x3F;
const OP_MEMORY_GROW: u8 = 0x40;

// Constants
const OP_I32_CONST: u8 = 0x41;
const OP_I64_CONST: u8 = 0x42;
const OP_F32_CONST: u8 = 0x43;
const OP_F64_CONST: u8 = 0x44;

// i32 comparison
const OP_I32_EQZ:  u8 = 0x45;
const OP_I32_EQ:   u8 = 0x46;
const OP_I32_NE:   u8 = 0x47;
const OP_I32_LT_S: u8 = 0x48;
const OP_I32_LT_U: u8 = 0x49;
const OP_I32_GT_S: u8 = 0x4A;
const OP_I32_GT_U: u8 = 0x4B;
const OP_I32_LE_S: u8 = 0x4C;
const OP_I32_LE_U: u8 = 0x4D;
const OP_I32_GE_S: u8 = 0x4E;
const OP_I32_GE_U: u8 = 0x4F;

// i64 comparison
const OP_I64_EQZ:  u8 = 0x50;
const OP_I64_EQ:   u8 = 0x51;
const OP_I64_NE:   u8 = 0x52;
const OP_I64_LT_S: u8 = 0x53;
const OP_I64_LT_U: u8 = 0x54;
const OP_I64_GT_S: u8 = 0x55;
const OP_I64_GT_U: u8 = 0x56;
const OP_I64_LE_S: u8 = 0x57;
const OP_I64_LE_U: u8 = 0x58;
const OP_I64_GE_S: u8 = 0x59;
const OP_I64_GE_U: u8 = 0x5A;

// f32 comparison
const OP_F32_EQ: u8 = 0x5B;
const OP_F32_NE: u8 = 0x5C;
const OP_F32_LT: u8 = 0x5D;
const OP_F32_GT: u8 = 0x5E;
const OP_F32_LE: u8 = 0x5F;
const OP_F32_GE: u8 = 0x60;

// f64 comparison
const OP_F64_EQ: u8 = 0x61;
const OP_F64_NE: u8 = 0x62;
const OP_F64_LT: u8 = 0x63;
const OP_F64_GT: u8 = 0x64;
const OP_F64_LE: u8 = 0x65;
const OP_F64_GE: u8 = 0x66;

// i32 numeric
const OP_I32_CLZ:    u8 = 0x67;
const OP_I32_CTZ:    u8 = 0x68;
const OP_I32_POPCNT: u8 = 0x69;
const OP_I32_ADD:    u8 = 0x6A;
const OP_I32_SUB:    u8 = 0x6B;
const OP_I32_MUL:    u8 = 0x6C;
const OP_I32_DIV_S:  u8 = 0x6D;
const OP_I32_DIV_U:  u8 = 0x6E;
const OP_I32_REM_S:  u8 = 0x6F;
const OP_I32_REM_U:  u8 = 0x70;
const OP_I32_AND:    u8 = 0x71;
const OP_I32_OR:     u8 = 0x72;
const OP_I32_XOR:    u8 = 0x73;
const OP_I32_SHL:    u8 = 0x74;
const OP_I32_SHR_S:  u8 = 0x75;
const OP_I32_SHR_U:  u8 = 0x76;
const OP_I32_ROTL:   u8 = 0x77;
const OP_I32_ROTR:   u8 = 0x78;

// i64 numeric
const OP_I64_CLZ:    u8 = 0x79;
const OP_I64_CTZ:    u8 = 0x7A;
const OP_I64_POPCNT: u8 = 0x7B;
const OP_I64_ADD:    u8 = 0x7C;
const OP_I64_SUB:    u8 = 0x7D;
const OP_I64_MUL:    u8 = 0x7E;
const OP_I64_DIV_S:  u8 = 0x7F;
const OP_I64_DIV_U:  u8 = 0x80;
const OP_I64_REM_S:  u8 = 0x81;
const OP_I64_REM_U:  u8 = 0x82;
const OP_I64_AND:    u8 = 0x83;
const OP_I64_OR:     u8 = 0x84;
const OP_I64_XOR:    u8 = 0x85;
const OP_I64_SHL:    u8 = 0x86;
const OP_I64_SHR_S:  u8 = 0x87;
const OP_I64_SHR_U:  u8 = 0x88;
const OP_I64_ROTL:   u8 = 0x89;
const OP_I64_ROTR:   u8 = 0x8A;

// f32 numeric
const OP_F32_ABS:      u8 = 0x8B;
const OP_F32_NEG:      u8 = 0x8C;
const OP_F32_CEIL:     u8 = 0x8D;
const OP_F32_FLOOR:    u8 = 0x8E;
const OP_F32_TRUNC:    u8 = 0x8F;
const OP_F32_NEAREST:  u8 = 0x90;
const OP_F32_SQRT:     u8 = 0x91;
const OP_F32_ADD:      u8 = 0x92;
const OP_F32_SUB:      u8 = 0x93;
const OP_F32_MUL:      u8 = 0x94;
const OP_F32_DIV:      u8 = 0x95;
const OP_F32_MIN:      u8 = 0x96;
const OP_F32_MAX:      u8 = 0x97;
const OP_F32_COPYSIGN: u8 = 0x98;

// f64 numeric
const OP_F64_ABS:      u8 = 0x99;
const OP_F64_NEG:      u8 = 0x9A;
const OP_F64_CEIL:     u8 = 0x9B;
const OP_F64_FLOOR:    u8 = 0x9C;
const OP_F64_TRUNC:    u8 = 0x9D;
const OP_F64_NEAREST:  u8 = 0x9E;
const OP_F64_SQRT:     u8 = 0x9F;
const OP_F64_ADD:      u8 = 0xA0;
const OP_F64_SUB:      u8 = 0xA1;
const OP_F64_MUL:      u8 = 0xA2;
const OP_F64_DIV:      u8 = 0xA3;
const OP_F64_MIN:      u8 = 0xA4;
const OP_F64_MAX:      u8 = 0xA5;
const OP_F64_COPYSIGN: u8 = 0xA6;

// Conversions
const OP_I32_WRAP_I64:        u8 = 0xA7;
const OP_I32_TRUNC_F32_S:     u8 = 0xA8;
const OP_I32_TRUNC_F32_U:     u8 = 0xA9;
const OP_I32_TRUNC_F64_S:     u8 = 0xAA;
const OP_I32_TRUNC_F64_U:     u8 = 0xAB;
const OP_I64_EXTEND_I32_S:    u8 = 0xAC;
const OP_I64_EXTEND_I32_U:    u8 = 0xAD;
const OP_I64_TRUNC_F32_S:     u8 = 0xAE;
const OP_I64_TRUNC_F32_U:     u8 = 0xAF;
const OP_I64_TRUNC_F64_S:     u8 = 0xB0;
const OP_I64_TRUNC_F64_U:     u8 = 0xB1;
const OP_F32_CONVERT_I32_S:   u8 = 0xB2;
const OP_F32_CONVERT_I32_U:   u8 = 0xB3;
const OP_F32_CONVERT_I64_S:   u8 = 0xB4;
const OP_F32_CONVERT_I64_U:   u8 = 0xB5;
const OP_F32_DEMOTE_F64:      u8 = 0xB6;
const OP_F64_CONVERT_I32_S:   u8 = 0xB7;
const OP_F64_CONVERT_I32_U:   u8 = 0xB8;
const OP_F64_CONVERT_I64_S:   u8 = 0xB9;
const OP_F64_CONVERT_I64_U:   u8 = 0xBA;
const OP_F64_PROMOTE_F32:     u8 = 0xBB;
const OP_I32_REINTERPRET_F32: u8 = 0xBC;
const OP_I64_REINTERPRET_F64: u8 = 0xBD;
const OP_F32_REINTERPRET_I32: u8 = 0xBE;
const OP_F64_REINTERPRET_I64: u8 = 0xBF;

// Sign-extension
const OP_I32_EXTEND8_S:  u8 = 0xC0;
const OP_I32_EXTEND16_S: u8 = 0xC1;
const OP_I64_EXTEND8_S:  u8 = 0xC2;
const OP_I64_EXTEND16_S: u8 = 0xC3;
const OP_I64_EXTEND32_S: u8 = 0xC4;

// Reference instructions (Wasm 2.0)
const OP_REF_NULL:    u8 = 0xD0;
const OP_REF_IS_NULL: u8 = 0xD1;
const OP_REF_FUNC:    u8 = 0xD2;

// Prefix 0xFC (Non-trapping float-to-int & Bulk memory)
const OP_PREFIX_FC:              u8  = 0xFC;
const OP_FC_I32_TRUNC_SAT_F32_S: u32 = 0;
const OP_FC_I32_TRUNC_SAT_F32_U: u32 = 1;
const OP_FC_I32_TRUNC_SAT_F64_S: u32 = 2;
const OP_FC_I32_TRUNC_SAT_F64_U: u32 = 3;
const OP_FC_I64_TRUNC_SAT_F32_S: u32 = 4;
const OP_FC_I64_TRUNC_SAT_F32_U: u32 = 5;
const OP_FC_I64_TRUNC_SAT_F64_S: u32 = 6;
const OP_FC_I64_TRUNC_SAT_F64_U: u32 = 7;
const OP_FC_MEMORY_INIT:         u32 = 8;
const OP_FC_DATA_DROP:           u32 = 9;
const OP_FC_MEMORY_COPY:         u32 = 10;
const OP_FC_MEMORY_FILL:         u32 = 11;
const OP_FC_TABLE_INIT:          u32 = 12;
const OP_FC_ELEM_DROP:           u32 = 13;
const OP_FC_TABLE_COPY:          u32 = 14;
const OP_FC_TABLE_GROW:          u32 = 15;
const OP_FC_TABLE_SIZE:          u32 = 16;
const OP_FC_TABLE_FILL:          u32 = 17;
// Wasm 3.0 Wide Arithmetic (0xFC 0x13..0x16)
const OP_FC_I64_ADD128:     u32 = 19;
const OP_FC_I64_SUB128:     u32 = 20;
const OP_FC_I64_MUL_WIDE_S: u32 = 21;
const OP_FC_I64_MUL_WIDE_U: u32 = 22;

// Prefix 0xFD (W3C WebAssembly 2.0 128-bit Fixed-Width SIMD)
const OP_PREFIX_FD:                u8  = 0xFD;
const OP_SIMD_V128_LOAD:           u32 = 0x00;
const OP_SIMD_V128_STORE:          u32 = 0x0B;
const OP_SIMD_V128_CONST:          u32 = 0x0C;
const OP_SIMD_I8X16_SHUFFLE:       u32 = 0x0D;
const OP_SIMD_I8X16_SWIZZLE:       u32 = 0x0E;
const OP_SIMD_I8X16_SPLAT:         u32 = 0x0F;
const OP_SIMD_I16X8_SPLAT:         u32 = 0x10;
const OP_SIMD_I32X4_SPLAT:         u32 = 0x11;
const OP_SIMD_I64X2_SPLAT:         u32 = 0x12;
const OP_SIMD_F32X4_SPLAT:         u32 = 0x13;
const OP_SIMD_F64X2_SPLAT:         u32 = 0x14;
const OP_SIMD_I8X16_EXTRACT_S:     u32 = 0x15;
const OP_SIMD_I8X16_EXTRACT_U:     u32 = 0x16;
const OP_SIMD_I8X16_REPLACE:       u32 = 0x17;
const OP_SIMD_I16X8_EXTRACT_S:     u32 = 0x18;
const OP_SIMD_I16X8_EXTRACT_U:     u32 = 0x19;
const OP_SIMD_I16X8_REPLACE:       u32 = 0x1A;
const OP_SIMD_I32X4_EXTRACT:       u32 = 0x1B;
const OP_SIMD_I32X4_REPLACE:       u32 = 0x1C;
const OP_SIMD_I64X2_EXTRACT:       u32 = 0x1D;
const OP_SIMD_I64X2_REPLACE:       u32 = 0x1E;
const OP_SIMD_F32X4_EXTRACT:       u32 = 0x1F;
const OP_SIMD_F32X4_REPLACE:       u32 = 0x20;
const OP_SIMD_F64X2_EXTRACT:       u32 = 0x21;
const OP_SIMD_F64X2_REPLACE:       u32 = 0x22;
const OP_SIMD_I8X16_EQ:            u32 = 0x23;
const OP_SIMD_I8X16_NE:            u32 = 0x24;
const OP_SIMD_I32X4_EQ:            u32 = 0x37;
const OP_SIMD_I32X4_NE:            u32 = 0x38;
const OP_SIMD_I32X4_LT_S:          u32 = 0x39;
const OP_SIMD_I32X4_LT_U:          u32 = 0x3A;
const OP_SIMD_I32X4_GT_S:          u32 = 0x3B;
const OP_SIMD_I32X4_GT_U:          u32 = 0x3C;
const OP_SIMD_I32X4_LE_S:          u32 = 0x3D;
const OP_SIMD_I32X4_LE_U:          u32 = 0x3E;
const OP_SIMD_I32X4_GE_S:          u32 = 0x3F;
const OP_SIMD_I32X4_GE_U:          u32 = 0x40;
const OP_SIMD_F32X4_EQ:            u32 = 0x41;
const OP_SIMD_F32X4_NE:            u32 = 0x42;
const OP_SIMD_F32X4_LT:            u32 = 0x43;
const OP_SIMD_F32X4_GT:            u32 = 0x44;
const OP_SIMD_F32X4_LE:            u32 = 0x45;
const OP_SIMD_F32X4_GE:            u32 = 0x46;
const OP_SIMD_F64X2_EQ:            u32 = 0x47;
const OP_SIMD_F64X2_NE:            u32 = 0x48;
const OP_SIMD_F64X2_LT:            u32 = 0x49;
const OP_SIMD_F64X2_GT:            u32 = 0x4A;
const OP_SIMD_F64X2_LE:            u32 = 0x4B;
const OP_SIMD_F64X2_GE:            u32 = 0x4C;
const OP_SIMD_V128_NOT:            u32 = 0x4D;
const OP_SIMD_V128_AND:            u32 = 0x4E;
const OP_SIMD_V128_ANDNOT:         u32 = 0x4F;
const OP_SIMD_V128_OR:             u32 = 0x50;
const OP_SIMD_V128_XOR:            u32 = 0x51;
const OP_SIMD_V128_BITSELECT:      u32 = 0x52;
const OP_SIMD_V128_ANY_TRUE:       u32 = 0x53;
const OP_SIMD_I8X16_ALL_TRUE:      u32 = 0x63;
const OP_SIMD_I8X16_BITMASK:       u32 = 0x64;
const OP_SIMD_I8X16_ADD:           u32 = 0x6E;
const OP_SIMD_I8X16_SUB:           u32 = 0x71;
const OP_SIMD_I16X8_ADD:           u32 = 0x8E;
const OP_SIMD_I16X8_SUB:           u32 = 0x91;
const OP_SIMD_I16X8_MUL:           u32 = 0x95;
const OP_SIMD_I32X4_ABS:           u32 = 0xA0;
const OP_SIMD_I32X4_NEG:           u32 = 0xA1;
const OP_SIMD_I32X4_ALL_TRUE:      u32 = 0xA3;
const OP_SIMD_I32X4_BITMASK:       u32 = 0xA4;
const OP_SIMD_I32X4_SHL:           u32 = 0xAB;
const OP_SIMD_I32X4_SHR_S:         u32 = 0xAC;
const OP_SIMD_I32X4_SHR_U:         u32 = 0xAD;
const OP_SIMD_I32X4_ADD:           u32 = 0xAE;
const OP_SIMD_I32X4_SUB:           u32 = 0xB1;
const OP_SIMD_I32X4_MUL:           u32 = 0xB5;
const OP_SIMD_I32X4_MIN_S:         u32 = 0xB6;
const OP_SIMD_I32X4_MIN_U:         u32 = 0xB7;
const OP_SIMD_I32X4_MAX_S:         u32 = 0xB8;
const OP_SIMD_I32X4_MAX_U:         u32 = 0xB9;
const OP_SIMD_I64X2_ADD:           u32 = 0xCE;
const OP_SIMD_I64X2_SUB:           u32 = 0xD1;
const OP_SIMD_F32X4_ABS:           u32 = 0xE0;
const OP_SIMD_F32X4_NEG:           u32 = 0xE1;
const OP_SIMD_F32X4_SQRT:          u32 = 0xE3;
const OP_SIMD_F32X4_ADD:           u32 = 0xE4;
const OP_SIMD_F32X4_SUB:           u32 = 0xE5;
const OP_SIMD_F32X4_MUL:           u32 = 0xE6;
const OP_SIMD_F32X4_DIV:           u32 = 0xE7;
const OP_SIMD_F32X4_MIN:           u32 = 0xE8;
const OP_SIMD_F32X4_MAX:           u32 = 0xE9;
const OP_SIMD_F64X2_ABS:           u32 = 0xEC;
const OP_SIMD_F64X2_NEG:           u32 = 0xED;
const OP_SIMD_F64X2_SQRT:          u32 = 0xEF;
const OP_SIMD_F64X2_ADD:           u32 = 0xF0;
const OP_SIMD_F64X2_SUB:           u32 = 0xF1;
const OP_SIMD_F64X2_MUL:           u32 = 0xF2;
const OP_SIMD_F64X2_DIV:           u32 = 0xF3;
const OP_SIMD_F64X2_MIN:           u32 = 0xF4;
const OP_SIMD_F64X2_MAX:           u32 = 0xF5;
const OP_SIMD_I32X4_TRUNC_SAT_F_S: u32 = 0xF8;
const OP_SIMD_I32X4_TRUNC_SAT_F_U: u32 = 0xF9;
const OP_SIMD_F32X4_CONVERT_I_S:   u32 = 0xFA;
const OP_SIMD_F32X4_CONVERT_I_U:   u32 = 0xFB;
