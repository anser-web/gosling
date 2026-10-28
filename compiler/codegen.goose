// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly instruction bytecode generator for the Goose language.
// Strictly adheres to W3C WebAssembly Core Specification Section 5.4.
namespace gosling;

import std;
import core from "..";
import wasm.types;
import wasm.opcodes;
import wasm.leb128;
import compiler.tokens;
import compiler.ast;
import compiler.sema;

struct CodeGen {
    pool: AstPool = AstPool { .. },
    st: SymbolTable = SymbolTable { .. },
    control_depth: u32 = 0,
    block_depths: u32[..32] = [],
    loop_depths: u32[..32] = [],
    defers: i32[..64] = [],
    defer_boundaries: u32[..32] = [],
    curr_ret_type: GooseType = GooseType.Void,
    ret_slot_idx: u32 = 0,
    func_names: u8[..64][..64] = [],
    func_ret_types: GooseType[..64] = [],
    func_param_types: GooseType[..16][..64] = [],
    structs: StructDecl[..32] = [],
    enums: EnumDecl[..32] = [],
    struct_alloc_offset: i32 = 16384,
    code: u8[>..] = [],
}

fn new_codegen(pool: const AstPool&, funcs: const FuncDecl[..64]&) -> CodeGen {
    var cg = CodeGen {
        pool: pool,
        st: new_symbol_table(),
        control_depth: 0,
        block_depths: [],
        loop_depths: [],
        defers: [],
        defer_boundaries: [],
        curr_ret_type: GooseType.Void,
        ret_slot_idx: 0,
        func_names: [],
        func_ret_types: [],
        func_param_types: [],
        structs: [],
        enums: [],
        struct_alloc_offset: 16384,
        code: [],
    };
    for i in funcs.len {
        if cg.func_names.len < cg.func_names.cap {
            cg.func_names.push(funcs[i].name);
            cg.func_ret_types.push(funcs[i].ret_type);
            var ptypes: GooseType[..16] = [];
            for pi in funcs[i].params.len {
                if ptypes.len < ptypes.cap { ptypes.push(funcs[i].params[pi].param_type); }
            }
            cg.func_param_types.push(ptypes);
        }
    }
    return cg;
}

fn init_codegen_env(
    cg: CodeGen&,
    extern_funcs: const ExternFuncDecl[..32]&,
    funcs: const FuncDecl[..64]&,
    globals: const GlobalDecl[..64]&,
    structs: const StructDecl[..32]&,
    enums: const EnumDecl[..32]&,
) {
    cg.func_names.clear();
    cg.func_ret_types.clear();
    cg.func_param_types.clear();
    for i in extern_funcs.len {
        if cg.func_names.len < cg.func_names.cap {
            cg.func_names.push(extern_funcs[i].name);
            cg.func_ret_types.push(extern_funcs[i].ret_type);
            var ptypes: GooseType[..16] = [];
            for pi in extern_funcs[i].params.len {
                if ptypes.len < ptypes.cap { ptypes.push(extern_funcs[i].params[pi].param_type); }
            }
            cg.func_param_types.push(ptypes);
        }
    }
    for i in funcs.len {
        if cg.func_names.len < cg.func_names.cap {
            cg.func_names.push(funcs[i].name);
            cg.func_ret_types.push(funcs[i].ret_type);
            var ptypes: GooseType[..16] = [];
            for pi in funcs[i].params.len {
                if ptypes.len < ptypes.cap { ptypes.push(funcs[i].params[pi].param_type); }
            }
            cg.func_param_types.push(ptypes);
        }
    }
    for i in globals.len {
        add_global(cg.st, globals[i].name[..], globals[i].decl_type, globals[i].is_mut, i as! u32);
    }
    cg.structs = structs;
    cg.enums = enums;
}

fn lookup_enum_variant(cg: const CodeGen&, enum_name: const u8[:], var_name: const u8[:]) -> i32 {
    for i in cg.enums.len {
        if enum_name.len == 0 || cg.enums[i].name[..] == enum_name {
            for vi in cg.enums[i].variants.len {
                if cg.enums[i].variants[vi][..] == var_name {
                    return vi as! i32;
                }
            }
        }
    }
    return -1;
}

fn lookup_struct_field(cg: const CodeGen&, field_name: const u8[:]) -> StructFieldDecl, bool {
    for i in cg.structs.len {
        for fi in cg.structs[i].fields.len {
            if cg.structs[i].fields[fi].name[..] == field_name {
                return cg.structs[i].fields[fi], true;
            }
        }
    }
    return StructFieldDecl { .. }, false;
}

fn lookup_struct_decl(cg: const CodeGen&, struct_name: const u8[:]) -> StructDecl, bool {
    for i in cg.structs.len {
        if cg.structs[i].name[..] == struct_name {
            return cg.structs[i], true;
        }
    }
    return StructDecl { .. }, false;
}

inline fn emit_byte(cg: CodeGen&, b: u8) {
    cg.code.push(b);
}

inline fn emit_u32(cg: CodeGen&, val: u32) {
    encode_u32_leb(val, cg.code);
}

inline fn emit_i32(cg: CodeGen&, val: i32) {
    encode_i32_leb(val, cg.code);
}

inline fn emit_i64(cg: CodeGen&, val: i64) {
    encode_i64_leb(val, cg.code);
}

fn emit_f32_raw(cg: CodeGen&, val: f32) {
    let u = native_f32_to_bits(val);
    emit_byte(cg, (u & 0xFF) as u8);
    emit_byte(cg, ((u >> 8) & 0xFF) as u8);
    emit_byte(cg, ((u >> 16) & 0xFF) as u8);
    emit_byte(cg, ((u >> 24) & 0xFF) as u8);
}

fn emit_f64_raw(cg: CodeGen&, val: f64) {
    let u = native_f64_to_bits(val);
    for i in 8 {
        emit_byte(cg, ((u >> (i * 8)) & 0xFF) as u8);
    }
}

fn lookup_func_idx(cg: const CodeGen&, name: const u8[:]) -> i32 {
    for i in cg.func_names.len {
        if cg.func_names[i][..] == name {
            return i as! i32;
        }
    }
    return -1;
}

// Emits defers currently active in the specified range in reverse (LIFO) order
recursive fn emit_defers_in_range(cg: CodeGen&, from_idx: u32, to_idx: u32) {
    if to_idx > from_idx && to_idx <= cg.defers.len {
        var i = (to_idx - 1) as! i32;
        while i >= (from_idx as! i32) {
            let stmt_idx = cg.defers[i as! u32];
            emit_stmt(cg, stmt_idx);
            i -= 1;
        }
    }
}

fn is_comparison_op(op: TokenKind) -> bool {
    return match op {
        EqEq, BangEq, DotEqEq, DotBangEq, Lt, Le, Gt, Ge => true,
        _ => false,
    };
}

// Inferred expression type evaluator
recursive fn get_expr_type(cg: const CodeGen&, node_idx: i32) -> GooseType {
    if node_idx < 0 { return GooseType.Void; }
    let node = get_node(cg.pool, node_idx);
    if node.kind == AstKind.IntLit { return node.typ; }
    if node.kind == AstKind.FloatLit { return node.typ; }
    if node.kind == AstKind.BoolLit { return GooseType.Bool; }
    if node.kind == AstKind.CharLit { return GooseType.U8; }
    if node.kind == AstKind.StringLit { return GooseType.SliceU8; }
    if node.kind == AstKind.IndexAccess { return GooseType.U8; }
    if node.kind == AstKind.StructLit { return GooseType.StructType; }
    if node.kind == AstKind.FieldAccess {
        if node.lhs >= 0 {
            let lhs_node = get_node(cg.pool, node.lhs);
            if lhs_node.kind == AstKind.Ident && lookup_enum_variant(cg, lhs_node.name[..], node.name[..]) >= 0 {
                return GooseType.I32;
            }
        }
        let f_decl, ok_f = lookup_struct_field(cg, node.name[..]);
        if ok_f { return f_decl.field_type; }
        return GooseType.I32;
    }
    if node.kind == AstKind.MatchExpr {
        if node.stmts.len > 0 {
            return get_expr_type(cg, node.stmts[0]);
        }
        return GooseType.I32;
    }
    if node.kind == AstKind.IfExpr {
        return get_expr_type(cg, node.rhs);
    }
    if node.kind == AstKind.Block {
        if node.lhs >= 0 { return get_expr_type(cg, node.lhs); }
        if node.stmts.len > 0 { return get_expr_type(cg, node.stmts[node.stmts.len - 1]); }
        return GooseType.Void;
    }
    if node.kind == AstKind.Call {
        if node.name[..] == "simd_i8x16_splat" || node.name[..] == "simd_i32x4_splat" ||
            node.name[..] == "simd_i8x16_eq" || node.name[..] == "simd_v128_and" ||
            node.name[..] == "simd_v128_or" || node.name[..] == "simd_v128_xor" ||
            node.name[..] == "simd_v128_not" || node.name[..] == "simd_v128_load" ||
            node.name[..] == "simd_i32x4_add" {
            return GooseType.V128;
        }
        if node.name[..] == "simd_i8x16_bitmask" || node.name[..] == "load_u8" ||
            node.name[..] == "load_u16" || node.name[..] == "load_u32" ||
            node.name[..] == "rotl32" || node.name[..] == "rotr32" ||
            node.name[..] == "clz32" || node.name[..] == "ctz32" || node.name[..] == "popcnt32" {
            return GooseType.I32;
        }
        let f_idx = lookup_func_idx(cg, node.name[..]);
        if f_idx >= 0 {
            return cg.func_ret_types[f_idx];
        }
        return GooseType.I64;
    }
    if node.kind == AstKind.Cast { return node.typ; }
    if node.kind == AstKind.Ident {
        let sym, ok = lookup_symbol(cg.st, node.name[..]);
        if ok { return sym.typ; }
        return GooseType.I64;
    }
    if node.kind == AstKind.Binary {
        let lt = get_expr_type(cg, node.lhs);
        let rt = get_expr_type(cg, node.rhs);
        let unified, ok_u = unify_goose_types(lt, rt);
        if ok_u {
            if is_comparison_op(node.op) {
                return GooseType.Bool;
            }
            if node.op == TokenKind.AmpAmp || node.op == TokenKind.PipePipe {
                return GooseType.Bool;
            }
            return unified;
        }
        return lt;
    }
    if node.kind == AstKind.Unary {
        if node.op == TokenKind.Bang { return GooseType.Bool; }
        return get_expr_type(cg, node.lhs);
    }
    return GooseType.I64;
}

fn coerce_int_width(cg: CodeGen&, actual_t: GooseType, target_t: GooseType) -> GooseType {
    if target_t == GooseType.Void || actual_t == GooseType.Void || actual_t == target_t {
        return actual_t;
    }
    let from_64 = (actual_t == GooseType.I64 || actual_t == GooseType.U64);
    let to_64 = (target_t == GooseType.I64 || target_t == GooseType.U64);
    if from_64 && !to_64 && (is_integer_type(target_t) || target_t == GooseType.Bool) {
        emit_byte(cg, OP_I32_WRAP_I64);
        return target_t;
    }
    if !from_64 && to_64 && (is_integer_type(actual_t) || actual_t == GooseType.Bool) {
        emit_byte(cg, if is_unsigned_int_type(actual_t) || actual_t == GooseType.Bool { OP_I64_EXTEND_I32_U } else { OP_I64_EXTEND_I32_S });
        return target_t;
    }
    return actual_t;
}

// Expression codegen
recursive fn emit_expr(cg: CodeGen&, node_idx: i32, expected_type: GooseType) -> GooseType {
    guard node_idx >= 0 else { return GooseType.Void; }
    let node = get_node(cg.pool, node_idx);

    // 1. Integer literals
    if node.kind == AstKind.IntLit {
        let target = if expected_type == GooseType.Void || expected_type == GooseType.IntLiteral { node.typ } else { expected_type };
        if is_float_type(target) {
            if target == GooseType.F32 {
                emit_byte(cg, OP_F32_CONST);
                emit_f32_raw(cg, node.int_val);
                return GooseType.F32;
            } else {
                emit_byte(cg, OP_F64_CONST);
                emit_f64_raw(cg, node.int_val);
                return GooseType.F64;
            }
        } else if target == GooseType.I64 || target == GooseType.U64 {
            emit_byte(cg, OP_I64_CONST);
            emit_i64(cg, node.int_val);
            return target;
        } else {
            emit_byte(cg, OP_I32_CONST);
            emit_i32(cg, node.int_val as! i32);
            return if target == GooseType.IntLiteral { GooseType.I32 } else { target };
        }
    }

    // 2. Float literals
    if node.kind == AstKind.FloatLit {
        if expected_type == GooseType.F32 {
            emit_byte(cg, OP_F32_CONST);
            emit_f32_raw(cg, node.float_val as f32);
            return GooseType.F32;
        } else {
            emit_byte(cg, OP_F64_CONST);
            emit_f64_raw(cg, node.float_val);
            return GooseType.F64;
        }
    }

    // 3. Boolean literals
    if node.kind == AstKind.BoolLit {
        emit_byte(cg, OP_I32_CONST);
        emit_i32(cg, node.int_val as! i32);
        return GooseType.Bool;
    }

    // 4. Character literals
    if node.kind == AstKind.CharLit {
        emit_byte(cg, OP_I32_CONST);
        emit_i32(cg, (node.int_val & 0xFF) as! i32);
        return GooseType.U8;
    }

    // 4b. String literals (pointer in linear memory)
    if node.kind == AstKind.StringLit {
        emit_byte(cg, OP_I32_CONST);
        emit_i32(cg, node.int_val as! i32);
        return GooseType.I32;
    }

    // 4c. Index access: a[i] (loads byte from memory at a + i)
    if node.kind == AstKind.IndexAccess {
        emit_expr(cg, node.lhs, GooseType.I32);
        emit_expr(cg, node.rhs, GooseType.I32);
        emit_byte(cg, OP_I32_ADD);
        emit_byte(cg, OP_I32_LOAD8_U);
        emit_u32(cg, 0); // align
        emit_u32(cg, 0); // offset
        return GooseType.U8;
    }

    // 4d. Struct literal: StructName { f1: v1, f2: v2 }
    if node.kind == AstKind.StructLit {
        let s_decl, ok_s = lookup_struct_decl(cg, node.name[..]);
        if ok_s {
            let base_addr = cg.struct_alloc_offset;
            cg.struct_alloc_offset += s_decl.byte_size;
            for fi in s_decl.fields.len {
                if fi < node.args.len && node.args[fi] >= 0 {
                    let f = s_decl.fields[fi];
                    emit_byte(cg, OP_I32_CONST);
                    emit_i32(cg, base_addr);
                    emit_expr(cg, node.args[fi], f.field_type);
                    if f.field_type == GooseType.I64 || f.field_type == GooseType.U64 {
                        emit_byte(cg, OP_I64_STORE);
                    } else if f.field_type == GooseType.F64 {
                        emit_byte(cg, OP_F64_STORE);
                    } else if f.field_type == GooseType.F32 {
                        emit_byte(cg, OP_F32_STORE);
                    } else {
                        emit_byte(cg, OP_I32_STORE);
                    }
                    emit_u32(cg, 0);
                    emit_u32(cg, f.offset as! u32);
                }
            }
            emit_byte(cg, OP_I32_CONST);
            emit_i32(cg, base_addr);
            return GooseType.StructType;
        }
        emit_byte(cg, OP_I32_CONST);
        emit_i32(cg, 0);
        return GooseType.StructType;
    }

    // 4e. Field access or Enum variant: s.field or Enum.Variant
    if node.kind == AstKind.FieldAccess {
        if node.lhs >= 0 {
            let lhs_node = get_node(cg.pool, node.lhs);
            if lhs_node.kind == AstKind.Ident {
                let v_idx = lookup_enum_variant(cg, lhs_node.name[..], node.name[..]);
                if v_idx >= 0 {
                    emit_byte(cg, OP_I32_CONST);
                    emit_i32(cg, v_idx);
                    return GooseType.I32;
                }
            }
        }
        let f_decl, ok_f = lookup_struct_field(cg, node.name[..]);
        if ok_f {
            emit_expr(cg, node.lhs, GooseType.I32);
            if f_decl.field_type == GooseType.I64 || f_decl.field_type == GooseType.U64 {
                emit_byte(cg, OP_I64_LOAD);
            } else if f_decl.field_type == GooseType.F64 {
                emit_byte(cg, OP_F64_LOAD);
            } else if f_decl.field_type == GooseType.F32 {
                emit_byte(cg, OP_F32_LOAD);
            } else {
                emit_byte(cg, OP_I32_LOAD);
            }
            emit_u32(cg, 0);
            emit_u32(cg, f_decl.offset as! u32);
            return f_decl.field_type;
        }
        return GooseType.I32;
    }

    // 4f. Match expression: match x { Variant1 => e1, Variant2 => e2, _ => def }
    if node.kind == AstKind.MatchExpr {
        let scrut_t = get_expr_type(cg, node.lhs);
        let scrut_local = add_local(cg.st, "__match_val", scrut_t, true);
        emit_expr(cg, node.lhs, scrut_t);
        emit_byte(cg, OP_LOCAL_SET);
        emit_u32(cg, scrut_local);

        let res_t = if expected_type != GooseType.Void {
            expected_type
        } else if node.stmts.len > 0 {
            get_expr_type(cg, node.stmts[0])
        } else {
            GooseType.I32
        };
        let res_vt = type_to_wasm_val_type(res_t);
        let bt_byte: u8 = if res_vt == ValType.I32 { 0x7F } else if res_vt == ValType.I64 { 0x7E } else if res_vt == ValType.F32 { 0x7D } else if res_vt == ValType.F64 { 0x7C } else { 0x40 };

        var opened_ifs: i32 = 0;
        var has_wildcard = false;
        let is_64 = (scrut_t == GooseType.I64 || scrut_t == GooseType.U64);

        for ai in node.args.len {
            let pat_idx = node.args[ai];
            let pat_node = get_node(cg.pool, pat_idx);
            let is_wild = (pat_node.kind == AstKind.Ident && pat_node.name[..] == "_");
            if is_wild {
                has_wildcard = true;
                emit_expr(cg, node.stmts[ai], res_t);
                break;
            } else {
                emit_byte(cg, OP_LOCAL_GET);
                emit_u32(cg, scrut_local);
                if pat_node.kind == AstKind.Ident {
                    let v_val = lookup_enum_variant(cg, "", pat_node.name[..]);
                    if v_val >= 0 {
                        emit_byte(cg, OP_I32_CONST);
                        emit_i32(cg, v_val);
                    } else {
                        emit_expr(cg, pat_idx, scrut_t);
                    }
                } else {
                    emit_expr(cg, pat_idx, scrut_t);
                }
                emit_byte(cg, if is_64 { OP_I64_EQ } else { OP_I32_EQ });
                emit_byte(cg, OP_IF);
                emit_byte(cg, bt_byte);
                cg.control_depth += 1;
                emit_expr(cg, node.stmts[ai], res_t);
                emit_byte(cg, OP_ELSE);
                opened_ifs += 1;
            }
        }

        if !has_wildcard && res_vt != ValType.EmptyBlock {
            if res_vt == ValType.I64 {
                emit_byte(cg, OP_I64_CONST);
                emit_i64(cg, 0);
            } else {
                emit_byte(cg, OP_I32_CONST);
                emit_i32(cg, 0);
            }
        }

        for _ in opened_ifs {
            emit_byte(cg, OP_END);
            cg.control_depth -= 1;
        }
        return res_t;
    }

    // 5. Identifiers (locals / params / globals)
    if node.kind == AstKind.Ident {
        let sym, ok = lookup_symbol(cg.st, node.name[..]);
        if ok {
            if sym.is_global {
                emit_byte(cg, OP_GLOBAL_GET);
                emit_u32(cg, sym.global_idx);
            } else {
                emit_byte(cg, OP_LOCAL_GET);
                emit_u32(cg, sym.local_idx);
            }
            return sym.typ;
        }
        return GooseType.I64;
    }

    // 6. Unary operators (-, !, ~)
    if node.kind == AstKind.Unary {
        if node.op == TokenKind.Bang {
            let t = emit_expr(cg, node.lhs, GooseType.Bool);
            emit_byte(cg, OP_I32_EQZ);
            return GooseType.Bool;
        }
        if node.op == TokenKind.Minus {
            let t = get_expr_type(cg, node.lhs);
            if is_float_type(t) {
                let actual = emit_expr(cg, node.lhs, t);
                if actual == GooseType.F32 {
                    emit_byte(cg, OP_F32_NEG);
                    return GooseType.F32;
                } else {
                    emit_byte(cg, OP_F64_NEG);
                    return GooseType.F64;
                }
            } else if t == GooseType.I64 || t == GooseType.U64 {
                emit_byte(cg, OP_I64_CONST);
                emit_i64(cg, 0);
                emit_expr(cg, node.lhs, t);
                emit_byte(cg, OP_I64_SUB);
                return GooseType.I64;
            } else {
                emit_byte(cg, OP_I32_CONST);
                emit_i32(cg, 0);
                emit_expr(cg, node.lhs, t);
                emit_byte(cg, OP_I32_SUB);
                return GooseType.I32;
            }
        }
        if node.op == TokenKind.Tilde {
            let t = get_expr_type(cg, node.lhs);
            let actual = emit_expr(cg, node.lhs, t);
            if actual == GooseType.I64 || actual == GooseType.U64 {
                emit_byte(cg, OP_I64_CONST);
                emit_i64(cg, -1);
                emit_byte(cg, OP_I64_XOR);
                return actual;
            } else {
                emit_byte(cg, OP_I32_CONST);
                emit_i32(cg, -1);
                emit_byte(cg, OP_I32_XOR);
                return actual;
            }
        }
    }

    // 7. Binary operators
    if node.kind == AstKind.Binary {
        // Short-circuiting logical AND (&&)
        if node.op == TokenKind.AmpAmp {
            emit_expr(cg, node.lhs, GooseType.Bool);
            emit_byte(cg, OP_IF);
            emit_byte(cg, 0x7F); // i32 block result
            cg.control_depth += 1;
            emit_expr(cg, node.rhs, GooseType.Bool);
            emit_byte(cg, OP_ELSE);
            emit_byte(cg, OP_I32_CONST);
            emit_i32(cg, 0);
            emit_byte(cg, OP_END);
            cg.control_depth -= 1;
            return GooseType.Bool;
        }

        // Short-circuiting logical OR (||)
        if node.op == TokenKind.PipePipe {
            emit_expr(cg, node.lhs, GooseType.Bool);
            emit_byte(cg, OP_IF);
            emit_byte(cg, 0x7F); // i32 block result
            cg.control_depth += 1;
            emit_byte(cg, OP_I32_CONST);
            emit_i32(cg, 1);
            emit_byte(cg, OP_ELSE);
            emit_expr(cg, node.rhs, GooseType.Bool);
            emit_byte(cg, OP_END);
            cg.control_depth -= 1;
            return GooseType.Bool;
        }

        let lt = get_expr_type(cg, node.lhs);
        let rt = get_expr_type(cg, node.rhs);
        let common_type, _ = unify_goose_types(lt, rt);
        let target = if common_type == GooseType.Void { GooseType.I32 } else { common_type };

        let lt_act = emit_expr(cg, node.lhs, target);
        coerce_int_width(cg, lt_act, target);
        let rt_act = emit_expr(cg, node.rhs, target);
        coerce_int_width(cg, rt_act, target);

        let is_64 = (target == GooseType.I64 || target == GooseType.U64);
        let is_f32 = (target == GooseType.F32);
        let is_f64 = (target == GooseType.F64);
        let is_unsigned = is_unsigned_int_type(target);

        // Arithmetic
        if node.op == TokenKind.Plus {
            if is_f32 { emit_byte(cg, OP_F32_ADD); return GooseType.F32; }
            if is_f64 { emit_byte(cg, OP_F64_ADD); return GooseType.F64; }
            if is_64 { emit_byte(cg, OP_I64_ADD); return target; }
            emit_byte(cg, OP_I32_ADD);
            return target;
        }
        if node.op == TokenKind.Minus {
            if is_f32 { emit_byte(cg, OP_F32_SUB); return GooseType.F32; }
            if is_f64 { emit_byte(cg, OP_F64_SUB); return GooseType.F64; }
            if is_64 { emit_byte(cg, OP_I64_SUB); return target; }
            emit_byte(cg, OP_I32_SUB);
            return target;
        }
        if node.op == TokenKind.Star {
            if is_f32 { emit_byte(cg, OP_F32_MUL); return GooseType.F32; }
            if is_f64 { emit_byte(cg, OP_F64_MUL); return GooseType.F64; }
            if is_64 { emit_byte(cg, OP_I64_MUL); return target; }
            emit_byte(cg, OP_I32_MUL);
            return target;
        }
        if node.op == TokenKind.Slash {
            if is_f32 { emit_byte(cg, OP_F32_DIV); return GooseType.F32; }
            if is_f64 { emit_byte(cg, OP_F64_DIV); return GooseType.F64; }
            if is_64 {
                emit_byte(cg, if is_unsigned { OP_I64_DIV_U } else { OP_I64_DIV_S });
                return target;
            }
            emit_byte(cg, if is_unsigned { OP_I32_DIV_U } else { OP_I32_DIV_S });
            return target;
        }
        if node.op == TokenKind.Percent {
            // Remainder
            if is_64 {
                emit_byte(cg, if is_unsigned { OP_I64_REM_U } else { OP_I64_REM_S });
                return target;
            }
            emit_byte(cg, if is_unsigned { OP_I32_REM_U } else { OP_I32_REM_S });
            return target;
        }

        // Bitwise
        if node.op == TokenKind.Amp {
            emit_byte(cg, if is_64 { OP_I64_AND } else { OP_I32_AND });
            return target;
        }
        if node.op == TokenKind.Pipe {
            emit_byte(cg, if is_64 { OP_I64_OR } else { OP_I32_OR });
            return target;
        }
        if node.op == TokenKind.Caret {
            emit_byte(cg, if is_64 { OP_I64_XOR } else { OP_I32_XOR });
            return target;
        }
        if node.op == TokenKind.Shl {
            emit_byte(cg, if is_64 { OP_I64_SHL } else { OP_I32_SHL });
            return target;
        }
        if node.op == TokenKind.Shr {
            if is_64 {
                emit_byte(cg, if is_unsigned { OP_I64_SHR_U } else { OP_I64_SHR_S });
                return target;
            }
            emit_byte(cg, if is_unsigned { OP_I32_SHR_U } else { OP_I32_SHR_S });
            return target;
        }

        // Comparisons (result is always Bool)
        if node.op == TokenKind.EqEq || node.op == TokenKind.DotEqEq {
            if is_f32 { emit_byte(cg, OP_F32_EQ); return GooseType.Bool; }
            if is_f64 { emit_byte(cg, OP_F64_EQ); return GooseType.Bool; }
            if is_64 { emit_byte(cg, OP_I64_EQ); return GooseType.Bool; }
            emit_byte(cg, OP_I32_EQ);
            return GooseType.Bool;
        }
        if node.op == TokenKind.BangEq || node.op == TokenKind.DotBangEq {
            if is_f32 { emit_byte(cg, OP_F32_NE); return GooseType.Bool; }
            if is_f64 { emit_byte(cg, OP_F64_NE); return GooseType.Bool; }
            if is_64 { emit_byte(cg, OP_I64_NE); return GooseType.Bool; }
            emit_byte(cg, OP_I32_NE);
            return GooseType.Bool;
        }
        if node.op == TokenKind.Lt {
            if is_f32 { emit_byte(cg, OP_F32_LT); return GooseType.Bool; }
            if is_f64 { emit_byte(cg, OP_F64_LT); return GooseType.Bool; }
            if is_64 { emit_byte(cg, if is_unsigned { OP_I64_LT_U } else { OP_I64_LT_S }); return GooseType.Bool; }
            emit_byte(cg, if is_unsigned { OP_I32_LT_U } else { OP_I32_LT_S });
            return GooseType.Bool;
        }
        if node.op == TokenKind.Le {
            if is_f32 { emit_byte(cg, OP_F32_LE); return GooseType.Bool; }
            if is_f64 { emit_byte(cg, OP_F64_LE); return GooseType.Bool; }
            if is_64 { emit_byte(cg, if is_unsigned { OP_I64_LE_U } else { OP_I64_LE_S }); return GooseType.Bool; }
            emit_byte(cg, if is_unsigned { OP_I32_LE_U } else { OP_I32_LE_S });
            return GooseType.Bool;
        }
        if node.op == TokenKind.Gt {
            if is_f32 { emit_byte(cg, OP_F32_GT); return GooseType.Bool; }
            if is_f64 { emit_byte(cg, OP_F64_GT); return GooseType.Bool; }
            if is_64 { emit_byte(cg, if is_unsigned { OP_I64_GT_U } else { OP_I64_GT_S }); return GooseType.Bool; }
            emit_byte(cg, if is_unsigned { OP_I32_GT_U } else { OP_I32_GT_S });
            return GooseType.Bool;
        }
        if node.op == TokenKind.Ge {
            if is_f32 { emit_byte(cg, OP_F32_GE); return GooseType.Bool; }
            if is_f64 { emit_byte(cg, OP_F64_GE); return GooseType.Bool; }
            if is_64 { emit_byte(cg, if is_unsigned { OP_I64_GE_U } else { OP_I64_GE_S }); return GooseType.Bool; }
            emit_byte(cg, if is_unsigned { OP_I32_GE_U } else { OP_I32_GE_S });
            return GooseType.Bool;
        }
    }

    // 8. Explicit type cast (x as T or x as! T)
    if node.kind == AstKind.Cast {
        let from_t = get_expr_type(cg, node.lhs);
        let to_t = node.typ;
        emit_expr(cg, node.lhs, from_t);

        if from_t == to_t { return to_t; }

        let from_64 = (from_t == GooseType.I64 || from_t == GooseType.U64);
        let to_64 = (to_t == GooseType.I64 || to_t == GooseType.U64);

        if from_64 && !to_64 && is_integer_type(to_t) {
            emit_byte(cg, OP_I32_WRAP_I64);
        } else if !from_64 && is_integer_type(from_t) && to_64 {
            emit_byte(cg, if is_unsigned_int_type(from_t) { OP_I64_EXTEND_I32_U } else { OP_I64_EXTEND_I32_S });
        } else if is_float_type(from_t) && is_integer_type(to_t) {
            // Non-trapping float to int conversion (0xFC prefix)
            emit_byte(cg, OP_PREFIX_FC);
            if from_t == GooseType.F32 {
                emit_u32(cg, if to_t == GooseType.I64 || to_t == GooseType.U64 { OP_FC_I64_TRUNC_SAT_F32_S } else { OP_FC_I32_TRUNC_SAT_F32_S });
            } else {
                emit_u32(cg, if to_t == GooseType.I64 || to_t == GooseType.U64 { OP_FC_I64_TRUNC_SAT_F64_S } else { OP_FC_I32_TRUNC_SAT_F64_S });
            }
        } else if is_integer_type(from_t) && is_float_type(to_t) {
            if to_t == GooseType.F32 {
                emit_byte(cg, if from_t == GooseType.I64 { OP_F32_CONVERT_I64_S } else { OP_F32_CONVERT_I32_S });
            } else {
                emit_byte(cg, if from_t == GooseType.I64 { OP_F64_CONVERT_I64_S } else { OP_F64_CONVERT_I32_S });
            }
        }
        return to_t;
    }

    // 9. Function calls & builtins
    if node.kind == AstKind.Call {
        // Builtin: assert(cond)
        if node.name[..] == "assert" && node.args.len >= 1 {
            emit_expr(cg, node.args[0], GooseType.Bool);
            emit_byte(cg, OP_I32_EQZ);
            emit_byte(cg, OP_IF);
            emit_byte(cg, 0x40); // empty blocktype
            emit_byte(cg, OP_UNREACHABLE);
            emit_byte(cg, OP_END);
            return GooseType.Void;
        }

        // Memory builtins
        if node.name[..] == "load_u8" && node.args.len == 1 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            emit_byte(cg, OP_I32_LOAD8_U);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.I32;
        }
        if node.name[..] == "store_u8" && node.args.len == 2 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            let t1 = emit_expr(cg, node.args[1], GooseType.I32); coerce_int_width(cg, t1, GooseType.I32);
            emit_byte(cg, OP_I32_STORE8);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.Void;
        }
        if node.name[..] == "load_u16" && node.args.len == 1 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            emit_byte(cg, OP_I32_LOAD16_U);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.I32;
        }
        if node.name[..] == "store_u16" && node.args.len == 2 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            let t1 = emit_expr(cg, node.args[1], GooseType.I32); coerce_int_width(cg, t1, GooseType.I32);
            emit_byte(cg, OP_I32_STORE16);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.Void;
        }
        if node.name[..] == "load_u32" && node.args.len == 1 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            emit_byte(cg, OP_I32_LOAD);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.I32;
        }
        if node.name[..] == "store_u32" && node.args.len == 2 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            let t1 = emit_expr(cg, node.args[1], GooseType.I32); coerce_int_width(cg, t1, GooseType.I32);
            emit_byte(cg, OP_I32_STORE);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.Void;
        }
        if node.name[..] == "load_u64" && node.args.len == 1 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            emit_byte(cg, OP_I64_LOAD);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.I64;
        }
        if node.name[..] == "store_u64" && node.args.len == 2 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            let t1 = emit_expr(cg, node.args[1], GooseType.I64); coerce_int_width(cg, t1, GooseType.I64);
            emit_byte(cg, OP_I64_STORE);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.Void;
        }
        if node.name[..] == "memory_copy" && node.args.len == 3 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            let t1 = emit_expr(cg, node.args[1], GooseType.I32); coerce_int_width(cg, t1, GooseType.I32);
            let t2 = emit_expr(cg, node.args[2], GooseType.I32); coerce_int_width(cg, t2, GooseType.I32);
            emit_byte(cg, OP_PREFIX_FC);
            emit_u32(cg, OP_FC_MEMORY_COPY);
            emit_byte(cg, 0); emit_byte(cg, 0);
            return GooseType.Void;
        }
        if node.name[..] == "memory_fill" && node.args.len == 3 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            let t1 = emit_expr(cg, node.args[1], GooseType.I32); coerce_int_width(cg, t1, GooseType.I32);
            let t2 = emit_expr(cg, node.args[2], GooseType.I32); coerce_int_width(cg, t2, GooseType.I32);
            emit_byte(cg, OP_PREFIX_FC);
            emit_u32(cg, OP_FC_MEMORY_FILL);
            emit_byte(cg, 0);
            return GooseType.Void;
        }
        if node.name[..] == "rotl32" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.I32);
            emit_expr(cg, node.args[1], GooseType.I32);
            emit_byte(cg, OP_I32_ROTL);
            return GooseType.I32;
        }
        if node.name[..] == "rotr32" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.I32);
            emit_expr(cg, node.args[1], GooseType.I32);
            emit_byte(cg, OP_I32_ROTR);
            return GooseType.I32;
        }
        if node.name[..] == "clz32" && node.args.len == 1 {
            emit_expr(cg, node.args[0], GooseType.I32);
            emit_byte(cg, OP_I32_CLZ);
            return GooseType.I32;
        }
        if node.name[..] == "ctz32" && node.args.len == 1 {
            emit_expr(cg, node.args[0], GooseType.I32);
            emit_byte(cg, OP_I32_CTZ);
            return GooseType.I32;
        }
        if node.name[..] == "popcnt32" && node.args.len == 1 {
            emit_expr(cg, node.args[0], GooseType.I32);
            emit_byte(cg, OP_I32_POPCNT);
            return GooseType.I32;
        }
        if node.name[..] == "rotl64" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.I64);
            emit_expr(cg, node.args[1], GooseType.I64);
            emit_byte(cg, OP_I64_ROTL);
            return GooseType.I64;
        }
        if node.name[..] == "rotr64" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.I64);
            emit_expr(cg, node.args[1], GooseType.I64);
            emit_byte(cg, OP_I64_ROTR);
            return GooseType.I64;
        }
        if node.name[..] == "clz64" && node.args.len == 1 {
            emit_expr(cg, node.args[0], GooseType.I64);
            emit_byte(cg, OP_I64_CLZ);
            return GooseType.I64;
        }
        if node.name[..] == "ctz64" && node.args.len == 1 {
            emit_expr(cg, node.args[0], GooseType.I64);
            emit_byte(cg, OP_I64_CTZ);
            return GooseType.I64;
        }
        if node.name[..] == "popcnt64" && node.args.len == 1 {
            emit_expr(cg, node.args[0], GooseType.I64);
            emit_byte(cg, OP_I64_POPCNT);
            return GooseType.I64;
        }

        // SIMD 128-bit operations (0xFD prefix)
        if node.name[..] == "simd_i8x16_splat" && node.args.len == 1 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_I8X16_SPLAT);
            return GooseType.V128;
        }
        if node.name[..] == "simd_i32x4_splat" && node.args.len == 1 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_I32X4_SPLAT);
            return GooseType.V128;
        }
        if node.name[..] == "simd_i8x16_eq" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.V128);
            emit_expr(cg, node.args[1], GooseType.V128);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_I8X16_EQ);
            return GooseType.V128;
        }
        if node.name[..] == "simd_i8x16_bitmask" && node.args.len == 1 {
            emit_expr(cg, node.args[0], GooseType.V128);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_I8X16_BITMASK);
            return GooseType.I32;
        }
        if node.name[..] == "simd_v128_and" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.V128);
            emit_expr(cg, node.args[1], GooseType.V128);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_V128_AND);
            return GooseType.V128;
        }
        if node.name[..] == "simd_v128_or" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.V128);
            emit_expr(cg, node.args[1], GooseType.V128);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_V128_OR);
            return GooseType.V128;
        }
        if node.name[..] == "simd_v128_xor" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.V128);
            emit_expr(cg, node.args[1], GooseType.V128);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_V128_XOR);
            return GooseType.V128;
        }
        if node.name[..] == "simd_v128_not" && node.args.len == 1 {
            emit_expr(cg, node.args[0], GooseType.V128);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_V128_NOT);
            return GooseType.V128;
        }
        if node.name[..] == "simd_v128_load" && node.args.len == 1 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_V128_LOAD);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.V128;
        }
        if node.name[..] == "simd_v128_store" && node.args.len == 2 {
            let t0 = emit_expr(cg, node.args[0], GooseType.I32); coerce_int_width(cg, t0, GooseType.I32);
            emit_expr(cg, node.args[1], GooseType.V128);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_V128_STORE);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return GooseType.Void;
        }
        if node.name[..] == "simd_i32x4_add" && node.args.len == 2 {
            emit_expr(cg, node.args[0], GooseType.V128);
            emit_expr(cg, node.args[1], GooseType.V128);
            emit_byte(cg, OP_PREFIX_FD);
            emit_u32(cg, OP_SIMD_I32X4_ADD);
            return GooseType.V128;
        }

        // User defined or extern function call
        let f_idx = lookup_func_idx(cg, node.name[..]);
        if f_idx >= 0 {
            for i in node.args.len {
                let p_type = if i < cg.func_param_types[f_idx].len { cg.func_param_types[f_idx][i] } else { GooseType.Void };
                let arg_t = emit_expr(cg, node.args[i], p_type);
                coerce_int_width(cg, arg_t, p_type);
            }
            emit_byte(cg, OP_CALL);
            emit_u32(cg, f_idx as! u32);
            return cg.func_ret_types[f_idx];
        }
    }

    // 10. If-Else as value expression
    if node.kind == AstKind.IfExpr {
        emit_expr(cg, node.lhs, GooseType.Bool);
        emit_byte(cg, OP_IF);
        let res_vt = type_to_wasm_val_type(expected_type);
        emit_byte(cg, if res_vt == ValType.I32 { 0x7F } else if res_vt == ValType.I64 { 0x7E } else if res_vt == ValType.F32 { 0x7D } else if res_vt == ValType.F64 { 0x7C } else { 0x40 });
        cg.control_depth += 1;

        let t1 = emit_expr(cg, node.rhs, expected_type);
        if node.extra >= 0 {
            emit_byte(cg, OP_ELSE);
            emit_expr(cg, node.extra, expected_type);
        }
        emit_byte(cg, OP_END);
        cg.control_depth -= 1;
        return t1;
    }

    // 11. Block expression
    if node.kind == AstKind.Block {
        enter_scope(cg.st);
        let prev_defer_count = cg.defers.len as! u32;
        if cg.defer_boundaries.len < cg.defer_boundaries.cap {
            cg.defer_boundaries.push(prev_defer_count);
        }

        var res_t = GooseType.Void;
        if expected_type != GooseType.Void && node.lhs < 0 && node.stmts.len > 0 {
            for i in node.stmts.len - 1 {
                emit_stmt(cg, node.stmts[i]);
            }
            res_t = emit_expr(cg, node.stmts[node.stmts.len - 1], expected_type);
        } else {
            for i in node.stmts.len {
                emit_stmt(cg, node.stmts[i]);
            }
            if node.lhs >= 0 {
                res_t = emit_expr(cg, node.lhs, expected_type);
            }
        }

        // Run block defers
        emit_defers_in_range(cg, prev_defer_count, cg.defers.len as! u32);
        cg.defers.resize(prev_defer_count as! i64, 0);
        if cg.defer_boundaries.len > 0 {
            cg.defer_boundaries.pop();
        }
        exit_scope(cg.st);
        return res_t;
    }

    return GooseType.Void;
}

// Statement codegen
recursive fn emit_stmt(cg: CodeGen&, node_idx: i32) {
    guard node_idx >= 0 else { return; }
    let node = get_node(cg.pool, node_idx);

    // 1. Variable declaration: let / var name [: type] = expr;
    if node.kind == AstKind.VarDecl {
        let inferred_t = if node.lhs >= 0 { get_expr_type(cg, node.lhs) } else { node.typ };
        let final_t = if node.typ != GooseType.Void { node.typ } else { inferred_t };
        let l_idx = add_local(cg.st, node.name[..], final_t, node.is_mut);

        if node.lhs >= 0 {
            let act_t = emit_expr(cg, node.lhs, final_t);
            coerce_int_width(cg, act_t, final_t);
            emit_byte(cg, OP_LOCAL_SET);
            emit_u32(cg, l_idx);
        }
        return;
    }

    // 2. Assignment: target = expr; or target += expr;
    if node.kind == AstKind.Assign {
        let target_node = get_node(cg.pool, node.lhs);
        if target_node.kind == AstKind.FieldAccess {
            let f_decl, ok_f = lookup_struct_field(cg, target_node.name[..]);
            if ok_f {
                emit_expr(cg, target_node.lhs, GooseType.I32);
                let is_64 = (f_decl.field_type == GooseType.I64 || f_decl.field_type == GooseType.U64);
                if node.op == TokenKind.Eq || node.op == TokenKind.DotEq {
                    emit_expr(cg, node.rhs, f_decl.field_type);
                } else {
                    emit_expr(cg, target_node.lhs, GooseType.I32);
                    emit_byte(cg, if is_64 { OP_I64_LOAD } else { OP_I32_LOAD });
                    emit_u32(cg, 0);
                    emit_u32(cg, f_decl.offset as! u32);

                    emit_expr(cg, node.rhs, f_decl.field_type);
                    if node.op == TokenKind.PlusEq { emit_byte(cg, if is_64 { OP_I64_ADD } else { OP_I32_ADD }); }
                    else if node.op == TokenKind.MinusEq { emit_byte(cg, if is_64 { OP_I64_SUB } else { OP_I32_SUB }); }
                    else if node.op == TokenKind.StarEq { emit_byte(cg, if is_64 { OP_I64_MUL } else { OP_I32_MUL }); }
                    else if node.op == TokenKind.SlashEq { emit_byte(cg, if is_64 { OP_I64_DIV_S } else { OP_I32_DIV_S }); }
                    else if node.op == TokenKind.AmpEq { emit_byte(cg, if is_64 { OP_I64_AND } else { OP_I32_AND }); }
                    else if node.op == TokenKind.PipeEq { emit_byte(cg, if is_64 { OP_I64_OR } else { OP_I32_OR }); }
                    else if node.op == TokenKind.CaretEq { emit_byte(cg, if is_64 { OP_I64_XOR } else { OP_I32_XOR }); }
                }
                emit_byte(cg, if is_64 { OP_I64_STORE } else { OP_I32_STORE });
                emit_u32(cg, 0);
                emit_u32(cg, f_decl.offset as! u32);
            }
            return;
        }
        if target_node.kind == AstKind.IndexAccess {
            emit_expr(cg, target_node.lhs, GooseType.I32);
            emit_expr(cg, target_node.rhs, GooseType.I32);
            emit_byte(cg, OP_I32_ADD);

            if node.op == TokenKind.Eq || node.op == TokenKind.DotEq {
                emit_expr(cg, node.rhs, GooseType.I32);
            } else {
                emit_expr(cg, target_node.lhs, GooseType.I32);
                emit_expr(cg, target_node.rhs, GooseType.I32);
                emit_byte(cg, OP_I32_ADD);
                emit_byte(cg, OP_I32_LOAD8_U);
                emit_u32(cg, 0); emit_u32(cg, 0);

                emit_expr(cg, node.rhs, GooseType.I32);
                if node.op == TokenKind.PlusEq { emit_byte(cg, OP_I32_ADD); }
                else if node.op == TokenKind.MinusEq { emit_byte(cg, OP_I32_SUB); }
                else if node.op == TokenKind.StarEq { emit_byte(cg, OP_I32_MUL); }
                else if node.op == TokenKind.SlashEq { emit_byte(cg, OP_I32_DIV_S); }
                else if node.op == TokenKind.AmpEq { emit_byte(cg, OP_I32_AND); }
                else if node.op == TokenKind.PipeEq { emit_byte(cg, OP_I32_OR); }
                else if node.op == TokenKind.CaretEq { emit_byte(cg, OP_I32_XOR); }
            }
            emit_byte(cg, OP_I32_STORE8);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return;
        }

        let sym, ok = lookup_symbol(cg.st, target_node.name[..]);
        guard ok else { return; }

        if node.op == TokenKind.Eq || node.op == TokenKind.DotEq {
            let act_t = emit_expr(cg, node.rhs, sym.typ);
            coerce_int_width(cg, act_t, sym.typ);
            if sym.is_global {
                emit_byte(cg, OP_GLOBAL_SET);
                emit_u32(cg, sym.global_idx);
            } else {
                emit_byte(cg, OP_LOCAL_SET);
                emit_u32(cg, sym.local_idx);
            }
        } else {
            // Compound assignment (+=, -=, etc.)
            if sym.is_global {
                emit_byte(cg, OP_GLOBAL_GET);
                emit_u32(cg, sym.global_idx);
            } else {
                emit_byte(cg, OP_LOCAL_GET);
                emit_u32(cg, sym.local_idx);
            }
            let act_t = emit_expr(cg, node.rhs, sym.typ);
            coerce_int_width(cg, act_t, sym.typ);

            let is_64 = (sym.typ == GooseType.I64 || sym.typ == GooseType.U64);
            if node.op == TokenKind.PlusEq { emit_byte(cg, if is_64 { OP_I64_ADD } else { OP_I32_ADD }); }
            else if node.op == TokenKind.MinusEq { emit_byte(cg, if is_64 { OP_I64_SUB } else { OP_I32_SUB }); }
            else if node.op == TokenKind.StarEq { emit_byte(cg, if is_64 { OP_I64_MUL } else { OP_I32_MUL }); }
            else if node.op == TokenKind.SlashEq { emit_byte(cg, if is_64 { OP_I64_DIV_S } else { OP_I32_DIV_S }); }
            else if node.op == TokenKind.AmpEq { emit_byte(cg, if is_64 { OP_I64_AND } else { OP_I32_AND }); }
            else if node.op == TokenKind.PipeEq { emit_byte(cg, if is_64 { OP_I64_OR } else { OP_I32_OR }); }
            else if node.op == TokenKind.CaretEq { emit_byte(cg, if is_64 { OP_I64_XOR } else { OP_I32_XOR }); }

            if sym.is_global {
                emit_byte(cg, OP_GLOBAL_SET);
                emit_u32(cg, sym.global_idx);
            } else {
                emit_byte(cg, OP_LOCAL_SET);
                emit_u32(cg, sym.local_idx);
            }
        }
        return;
    }

    // 3. Increment / Decrement: x++; or x--;
    if node.kind == AstKind.IncDec {
        let target_node = get_node(cg.pool, node.lhs);
        if target_node.kind == AstKind.IndexAccess {
            emit_expr(cg, target_node.lhs, GooseType.I32);
            emit_expr(cg, target_node.rhs, GooseType.I32);
            emit_byte(cg, OP_I32_ADD);

            emit_expr(cg, target_node.lhs, GooseType.I32);
            emit_expr(cg, target_node.rhs, GooseType.I32);
            emit_byte(cg, OP_I32_ADD);
            emit_byte(cg, OP_I32_LOAD8_U);
            emit_u32(cg, 0); emit_u32(cg, 0);

            emit_byte(cg, OP_I32_CONST);
            emit_i32(cg, 1);
            emit_byte(cg, if node.op == TokenKind.PlusPlus { OP_I32_ADD } else { OP_I32_SUB });

            emit_byte(cg, OP_I32_STORE8);
            emit_u32(cg, 0); emit_u32(cg, 0);
            return;
        }

        let sym, ok = lookup_symbol(cg.st, target_node.name[..]);
        guard ok else { return; }

        if sym.is_global {
            emit_byte(cg, OP_GLOBAL_GET);
            emit_u32(cg, sym.global_idx);
        } else {
            emit_byte(cg, OP_LOCAL_GET);
            emit_u32(cg, sym.local_idx);
        }

        let is_64 = (sym.typ == GooseType.I64 || sym.typ == GooseType.U64);
        if is_64 {
            emit_byte(cg, OP_I64_CONST);
            emit_i64(cg, 1);
            emit_byte(cg, if node.op == TokenKind.PlusPlus { OP_I64_ADD } else { OP_I64_SUB });
        } else {
            emit_byte(cg, OP_I32_CONST);
            emit_i32(cg, 1);
            emit_byte(cg, if node.op == TokenKind.PlusPlus { OP_I32_ADD } else { OP_I32_SUB });
        }

        if sym.is_global {
            emit_byte(cg, OP_GLOBAL_SET);
            emit_u32(cg, sym.global_idx);
        } else {
            emit_byte(cg, OP_LOCAL_SET);
            emit_u32(cg, sym.local_idx);
        }
        return;
    }

    // 4. Return statement (Spec §6.6: runs defers after return value is built)
    if node.kind == AstKind.Return {
        if node.lhs >= 0 {
            let act_t = emit_expr(cg, node.lhs, cg.curr_ret_type);
            if act_t == GooseType.Void {
                if cg.curr_ret_type == GooseType.I64 || cg.curr_ret_type == GooseType.U64 {
                    emit_byte(cg, OP_I64_CONST);
                    emit_i64(cg, 0);
                } else {
                    emit_byte(cg, OP_I32_CONST);
                    emit_i32(cg, 0);
                }
            } else {
                coerce_int_width(cg, act_t, cg.curr_ret_type);
            }
            emit_byte(cg, OP_LOCAL_SET);
            emit_u32(cg, cg.ret_slot_idx);
        }
        // Emit ALL active defers currently in flight
        emit_defers_in_range(cg, 0, cg.defers.len as! u32);
        if node.lhs >= 0 {
            emit_byte(cg, OP_LOCAL_GET);
            emit_u32(cg, cg.ret_slot_idx);
        }
        emit_byte(cg, OP_RETURN);
        return;
    }

    // 5. While loop: while cond { body }
    if node.kind == AstKind.While {
        emit_byte(cg, OP_BLOCK);
        emit_byte(cg, 0x40); // empty blocktype
        cg.control_depth += 1;
        if cg.block_depths.len < cg.block_depths.cap { cg.block_depths.push(cg.control_depth); }

        emit_byte(cg, OP_LOOP);
        emit_byte(cg, 0x40);
        cg.control_depth += 1;
        if cg.loop_depths.len < cg.loop_depths.cap { cg.loop_depths.push(cg.control_depth); }

        emit_expr(cg, node.lhs, GooseType.Bool);
        emit_byte(cg, OP_I32_EQZ);
        emit_byte(cg, OP_BR_IF);
        emit_u32(cg, cg.control_depth - cg.block_depths[cg.block_depths.len - 1]); // break out of block

        emit_stmt(cg, node.rhs);

        emit_byte(cg, OP_BR);
        emit_u32(cg, cg.control_depth - cg.loop_depths[cg.loop_depths.len - 1]); // loop again

        emit_byte(cg, OP_END); // end loop
        emit_byte(cg, OP_END); // end block

        cg.control_depth -= 2;
        if cg.block_depths.len > 0 { cg.block_depths.pop(); }
        if cg.loop_depths.len > 0 { cg.loop_depths.pop(); }
        return;
    }

    // 6. Infinite Loop: loop { body }
    if node.kind == AstKind.Loop {
        emit_byte(cg, OP_BLOCK);
        emit_byte(cg, 0x40);
        cg.control_depth += 1;
        if cg.block_depths.len < cg.block_depths.cap { cg.block_depths.push(cg.control_depth); }

        emit_byte(cg, OP_LOOP);
        emit_byte(cg, 0x40);
        cg.control_depth += 1;
        if cg.loop_depths.len < cg.loop_depths.cap { cg.loop_depths.push(cg.control_depth); }

        emit_stmt(cg, node.lhs);

        emit_byte(cg, OP_BR);
        emit_u32(cg, cg.control_depth - cg.loop_depths[cg.loop_depths.len - 1]); // continue loop

        emit_byte(cg, OP_END);
        emit_byte(cg, OP_END);

        cg.control_depth -= 2;
        if cg.block_depths.len > 0 { cg.block_depths.pop(); }
        if cg.loop_depths.len > 0 { cg.loop_depths.pop(); }
        return;
    }

    // 7. For loop: for i in start..end { body }
    if node.kind == AstKind.ForRange {
        enter_scope(cg.st);
        let it_idx = add_local(cg.st, node.name[..], node.typ, true);

        // Initialize i = start
        emit_expr(cg, node.lhs, node.typ);
        emit_byte(cg, OP_LOCAL_SET);
        emit_u32(cg, it_idx);

        emit_byte(cg, OP_BLOCK);
        emit_byte(cg, 0x40);
        cg.control_depth += 1;
        if cg.block_depths.len < cg.block_depths.cap { cg.block_depths.push(cg.control_depth); }

        emit_byte(cg, OP_LOOP);
        emit_byte(cg, 0x40);
        cg.control_depth += 1;
        if cg.loop_depths.len < cg.loop_depths.cap { cg.loop_depths.push(cg.control_depth); }

        // Condition: i < end
        emit_byte(cg, OP_LOCAL_GET);
        emit_u32(cg, it_idx);
        emit_expr(cg, node.rhs, node.typ);
        let is_64 = (node.typ == GooseType.I64 || node.typ == GooseType.U64);
        emit_byte(cg, if is_64 { OP_I64_LT_S } else { OP_I32_LT_S });
        emit_byte(cg, OP_I32_EQZ);
        emit_byte(cg, OP_BR_IF);
        emit_u32(cg, cg.control_depth - cg.block_depths[cg.block_depths.len - 1]); // break out of block

        // Body
        emit_stmt(cg, node.extra);

        // Increment: i++
        emit_byte(cg, OP_LOCAL_GET);
        emit_u32(cg, it_idx);
        if is_64 {
            emit_byte(cg, OP_I64_CONST);
            emit_i64(cg, 1);
            emit_byte(cg, OP_I64_ADD);
        } else {
            emit_byte(cg, OP_I32_CONST);
            emit_i32(cg, 1);
            emit_byte(cg, OP_I32_ADD);
        }
        emit_byte(cg, OP_LOCAL_SET);
        emit_u32(cg, it_idx);

        emit_byte(cg, OP_BR);
        emit_u32(cg, cg.control_depth - cg.loop_depths[cg.loop_depths.len - 1]); // repeat loop

        emit_byte(cg, OP_END);
        emit_byte(cg, OP_END);

        cg.control_depth -= 2;
        if cg.block_depths.len > 0 { cg.block_depths.pop(); }
        if cg.loop_depths.len > 0 { cg.loop_depths.pop(); }
        exit_scope(cg.st);
        return;
    }

    // 8. Guard statement: guard cond else { body }
    if node.kind == AstKind.Guard {
        emit_expr(cg, node.lhs, GooseType.Bool);
        emit_byte(cg, OP_I32_EQZ);
        emit_byte(cg, OP_IF);
        emit_byte(cg, 0x40); // empty blocktype
        cg.control_depth += 1;

        if node.rhs >= 0 {
            emit_stmt(cg, node.rhs);
        } else {
            // Bare guard cond; -> skips to next iteration / exit
            let brk_d = if cg.block_depths.len > 0 { cg.control_depth - cg.block_depths[cg.block_depths.len - 1] } else { 1 };
            emit_byte(cg, OP_BR);
            emit_u32(cg, brk_d);
        }
        emit_byte(cg, OP_END);
        cg.control_depth -= 1;
        return;
    }

    // 9. Defer statement
    if node.kind == AstKind.Defer {
        if cg.defers.len < cg.defers.cap {
            cg.defers.push(node.lhs);
        }
        return;
    }

    // 10. Break / Continue
    if node.kind == AstKind.Break {
        let brk_d = if cg.block_depths.len > 0 { cg.control_depth - cg.block_depths[cg.block_depths.len - 1] } else { 1 };
        emit_byte(cg, OP_BR);
        emit_u32(cg, brk_d);
        return;
    }
    if node.kind == AstKind.Continue {
        let cont_d = if cg.loop_depths.len > 0 { cg.control_depth - cg.loop_depths[cg.loop_depths.len - 1] } else { 0 };
        emit_byte(cg, OP_BR);
        emit_u32(cg, cont_d);
        return;
    }

    // 11. If statement
    if node.kind == AstKind.IfExpr {
        emit_expr(cg, node_idx, GooseType.Void);
        return;
    }

    // 12. Block
    if node.kind == AstKind.Block {
        emit_expr(cg, node_idx, GooseType.Void);
        return;
    }

    // 13. Expression statement: expr;
    let inner = if node.kind == AstKind.ExprStmt { node.lhs } else { node_idx };
    let t = emit_expr(cg, inner, GooseType.Void);
    if t != GooseType.Void {
        emit_byte(cg, OP_DROP);
    }
}
