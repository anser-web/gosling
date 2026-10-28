// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Abstract Syntax Tree (AST) and type system for Goose-to-WebAssembly compiler.
// Conforms to Goose Language Specification v4 Section 3, 6, 7 & 8.
namespace gosling;

import std;
import wasm.types;
import compiler.tokens;

enum GooseType {
    Void,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
    Bool,
    SliceU8,
    IntLiteral,
    FloatLiteral,
    StructType,
    V128,
}

inline fn is_signed_int_type(t: GooseType) -> bool {
    return t == GooseType.I8 || t == GooseType.I16 || t == GooseType.I32 || t == GooseType.I64;
}

inline fn is_unsigned_int_type(t: GooseType) -> bool {
    return t == GooseType.U8 || t == GooseType.U16 || t == GooseType.U32 || t == GooseType.U64;
}

inline fn is_integer_type(t: GooseType) -> bool {
    return is_signed_int_type(t) || is_unsigned_int_type(t) || t == GooseType.IntLiteral;
}

inline fn is_float_type(t: GooseType) -> bool {
    return t == GooseType.F32 || t == GooseType.F64 || t == GooseType.FloatLiteral;
}

fn type_to_wasm_val_type(t: GooseType) -> ValType {
    return match t {
        Void => ValType.EmptyBlock,
        I8, I16, I32, U8, U16, U32, Bool => ValType.I32,
        I64, U64, IntLiteral => ValType.I64,
        F32 => ValType.F32,
        F64, FloatLiteral => ValType.F64,
        V128 => ValType.V128,
        _ => ValType.I32,
    };
}

fn goose_type_name(t: GooseType) -> const u8[:] {
    return match t {
        Void => "void",
        I8 => "i8",
        I16 => "i16",
        I32 => "i32",
        I64 => "i64",
        U8 => "u8",
        U16 => "u16",
        U32 => "u32",
        U64 => "u64",
        F32 => "f32",
        F64 => "f64",
        Bool => "bool",
        SliceU8 => "u8[:]",
        IntLiteral => "int_lit",
        FloatLiteral => "float_lit",
        StructType => "struct",
        V128 => "v128",
    };
}

fn int_type_rank(t: GooseType) -> i32 {
    return match t {
        I8, U8 => 1,
        I16, U16 => 2,
        I32, U32 => 3,
        I64, U64 => 4,
        _ => 0,
    };
}

// Strictly adheres to Goose Spec Section 3.1 & 6.3:
// Rules for type unification and implicit widening
fn unify_goose_types(a: GooseType, b: GooseType) -> GooseType, bool {
    if a == b { return a, true; }

    // 1. Literal adaptation
    if a == GooseType.IntLiteral {
        if is_integer_type(b) || is_float_type(b) { return b, true; }
    }
    if b == GooseType.IntLiteral {
        if is_integer_type(a) || is_float_type(a) { return a, true; }
    }
    if a == GooseType.FloatLiteral && is_float_type(b) { return b, true; }
    if b == GooseType.FloatLiteral && is_float_type(a) { return a, true; }

    // 2. Integer widening (same signedness)
    if is_signed_int_type(a) && is_signed_int_type(b) {
        return (if int_type_rank(a) >= int_type_rank(b) { a } else { b }), true;
    }
    if is_unsigned_int_type(a) && is_unsigned_int_type(b) {
        return (if int_type_rank(a) >= int_type_rank(b) { a } else { b }), true;
    }

    // 3. Unsigned to strictly wider signed type (u8 -> i16, i32, i64; u16 -> i32, i64; u32 -> i64)
    if a == GooseType.U8 && (b == GooseType.I16 || b == GooseType.I32 || b == GooseType.I64) { return b, true; }
    if b == GooseType.U8 && (a == GooseType.I16 || a == GooseType.I32 || a == GooseType.I64) { return a, true; }
    if a == GooseType.U16 && (b == GooseType.I32 || b == GooseType.I64) { return b, true; }
    if b == GooseType.U16 && (a == GooseType.I32 || a == GooseType.I64) { return a, true; }
    if a == GooseType.U32 && b == GooseType.I64 { return b, true; }
    if b == GooseType.U32 && a == GooseType.I64 { return a, true; }

    // 4. Float widening
    if a == GooseType.F32 && b == GooseType.F64 { return GooseType.F64, true; }
    if b == GooseType.F32 && a == GooseType.F64 { return GooseType.F64, true; }

    // 5. Integer meeting float converts to float
    if is_integer_type(a) && is_float_type(b) { return (if b == GooseType.FloatLiteral { GooseType.F64 } else { b }), true; }
    if is_float_type(a) && is_integer_type(b) { return (if a == GooseType.FloatLiteral { GooseType.F64 } else { a }), true; }

    return GooseType.Void, false;
}

enum AstKind {
    // Expressions
    IntLit,
    FloatLit,
    BoolLit,
    StringLit,
    CharLit,
    Ident,
    Unary,
    Binary,
    Cast,
    Call,
    IfExpr,
    Block,
    FieldAccess,
    IndexAccess,
    StructLit,
    MatchExpr,

    // Statements
    VarDecl,
    Assign,
    IncDec,
    Return,
    Break,
    Continue,
    While,
    Loop,
    ForRange,
    Guard,
    Defer,
    ExprStmt,
}

struct AstNode {
    kind: AstKind = AstKind.IntLit,
    typ: GooseType = GooseType.Void,
    line: u32 = 0,
    col: u32 = 0,
    int_val: i64 = 0,
    uint_val: u64 = 0,
    float_val: f64 = 0.0,
    name: u8[..64] = [],
    op: TokenKind = TokenKind.Invalid,
    lhs: i32 = -1,
    rhs: i32 = -1,
    extra: i32 = -1,
    stmts: i32[..64] = [],
    args: i32[..16] = [],
    is_mut: bool = false,
    is_unchecked: bool = false,
}

struct ParamDecl {
    name: u8[..64] = [],
    param_type: GooseType = GooseType.I64,
    is_mut: bool = false,
}

struct FuncDecl {
    name: u8[..64] = [],
    is_export: bool = false,
    export_name: u8[..64] = [],
    is_inline: bool = false,
    is_recursive: bool = false,
    is_checkfree: bool = false,
    params: ParamDecl[..16] = [],
    ret_type: GooseType = GooseType.Void,
    body_node: i32 = -1,
}

struct ExternFuncDecl {
    name: u8[..64] = [],
    module_name: u8[..64] = [],
    field_name: u8[..64] = [],
    params: ParamDecl[..16] = [],
    ret_type: GooseType = GooseType.Void,
}

struct StructFieldDecl {
    name: u8[..64] = [],
    field_type: GooseType = GooseType.I32,
    offset: i32 = 0,
}

struct StructDecl {
    name: u8[..64] = [],
    fields: StructFieldDecl[..16] = [],
    byte_size: i32 = 0,
}

struct EnumDecl {
    name: u8[..64] = [],
    variants: u8[..64][..16] = [],
}

struct GlobalDecl {
    name: u8[..64] = [],
    is_mut: bool = false,
    is_named_const: bool = false,
    decl_type: GooseType = GooseType.I64,
    init_expr: i32 = -1,
    const_val: i64 = 0,
}

const MAX_AST_NODES: i64 = 2048;

struct AstPool {
    nodes: AstNode[2048] = [AstNode { .. }; 2048],
    count: i32 = 0,
}

fn new_ast_pool() -> AstPool {
    return AstPool {
        nodes: [AstNode { .. }; 2048],
        count: 0,
    };
}

fn alloc_node(pool: AstPool&, node: AstNode) -> i32 {
    guard pool.count < MAX_AST_NODES else { return -1; }
    let idx = pool.count;
    pool.nodes[idx] = node;
    pool.count += 1;
    return idx;
}

inline fn get_node(pool: const AstPool&, idx: i32) -> const AstNode& {
    if idx < 0 || idx >= MAX_AST_NODES {
        return pool.nodes[0];
    }
    return pool.nodes[idx];
}
