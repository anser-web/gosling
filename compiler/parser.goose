// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Recursive-descent Pratt parser for the Goose programming language.
// Strictly conforms to Goose Language Specification v4 Section 2, 6, 7 & Appendix A/D.
namespace gosling;

import std;
import core from "..";
import compiler.tokens;
import compiler.ast;
import compiler.lexer;

struct Parser {
    lexer: Lexer = Lexer { .. },
    curr: Token = Token { .. },
    pool: AstPool = AstPool { .. },
    extern_funcs: ExternFuncDecl[..32] = [],
    funcs: FuncDecl[..64] = [],
    globals: GlobalDecl[..64] = [],
    structs: StructDecl[..32] = [],
    enums: EnumDecl[..32] = [],
    has_error: bool = false,
    error_msg: u8[..128] = [],
    string_data: u8[>..] = [],
}

fn new_parser(src: const u8[:]) -> Parser {
    var p = Parser {
        lexer: new_lexer(src),
        curr: Token { .. },
        pool: new_ast_pool(),
        extern_funcs: [],
        funcs: [],
        globals: [],
        structs: [],
        enums: [],
        has_error: false,
        error_msg: [],
        string_data: [],
    };
    advance(p);
    return p;
}

fn find_struct_idx(p: const Parser&, name: const u8[:]) -> i32 {
    for i in p.structs.len {
        if p.structs[i].name[..] == name {
            return i as! i32;
        }
    }
    return -1;
}

fn find_enum_idx(p: const Parser&, name: const u8[:]) -> i32 {
    for i in p.enums.len {
        if p.enums[i].name[..] == name {
            return i as! i32;
        }
    }
    return -1;
}

fn set_error(p: Parser&, msg: const u8[:]) {
    if !p.has_error {
        p.has_error = true;
        p.error_msg.clear();
        for b in msg {
            if p.error_msg.len < p.error_msg.cap {
                p.error_msg.push(b);
            }
        }
    }
}

inline fn advance(p: Parser&) {
    p.curr = next_token(p.lexer);
}

inline fn check(p: const Parser&, k: TokenKind) -> bool {
    return p.curr.kind == k;
}

fn match_tok(p: Parser&, k: TokenKind) -> bool {
    if check(p, k) {
        advance(p);
        return true;
    }
    return false;
}

fn expect(p: Parser&, k: TokenKind, msg: const u8[:]) -> bool {
    if check(p, k) {
        advance(p);
        return true;
    }
    set_error(p, msg);
    return false;
}

recursive fn parse_goose_type(p: Parser&) -> GooseType {
    if match_tok(p, TokenKind.KwI32) { return GooseType.I32; }
    if match_tok(p, TokenKind.KwI64) { return GooseType.I64; }
    if match_tok(p, TokenKind.KwU32) { return GooseType.U32; }
    if match_tok(p, TokenKind.KwU64) { return GooseType.U64; }
    if match_tok(p, TokenKind.KwF32) { return GooseType.F32; }
    if match_tok(p, TokenKind.KwF64) { return GooseType.F64; }
    if match_tok(p, TokenKind.KwBool) { return GooseType.Bool; }
    if match_tok(p, TokenKind.KwU8) {
        if match_tok(p, TokenKind.LBracket) {
            if match_tok(p, TokenKind.Colon) {
                if match_tok(p, TokenKind.RBracket) {
                    return GooseType.SliceU8;
                }
            }
        }
        return GooseType.U8;
    }
    if match_tok(p, TokenKind.KwI8) { return GooseType.I8; }
    if match_tok(p, TokenKind.KwI16) { return GooseType.I16; }
    if match_tok(p, TokenKind.KwU16) { return GooseType.U16; }
    if match_tok(p, TokenKind.KwConst) {
        // const T[:]
        return parse_goose_type(p);
    }
    if check(p, TokenKind.Ident) {
        if p.curr.lexeme == "v128" {
            advance(p);
            return GooseType.V128;
        }
        let t_tok = p.curr;
        advance(p);
        match_tok(p, TokenKind.Amp);
        if find_enum_idx(p, t_tok.lexeme) >= 0 {
            return GooseType.I32;
        }
        return GooseType.StructType;
    }
    return GooseType.Void;
}

// Precedence levels conforming to Goose Appendix A
fn get_binary_precedence(k: TokenKind) -> i32 {
    return match k {
        PipePipe => 1,
        AmpAmp => 2,
        EqEq, BangEq, DotEqEq, DotBangEq => 3,
        Lt, Le, Gt, Ge => 4,
        Pipe => 5,
        Caret => 6,
        Amp => 7,
        Shl, Shr => 8,
        Plus, Minus => 9,
        Star, Slash, Percent => 10,
        _ => 0,
    };
}

fn copy_token_lexeme(tok: const Token&, out: u8[..64]&) {
    out.clear();
    let max_len = if tok.lexeme.len < out.cap { tok.lexeme.len } else { out.cap };
    for i in max_len {
        out.push(tok.lexeme[i]);
    }
}

fn append_unescaped_string(p: Parser&, lexeme: const u8[:]) -> i64 {
    let start_len = p.string_data.len;
    if lexeme.len >= 6 && lexeme[0] == '\"' && lexeme[1] == '\"' && lexeme[2] == '\"' {
        let inner = lexeme[3..lexeme.len - 3];
        for b in inner {
            p.string_data.push(b);
        }
    } else if lexeme.len >= 2 && lexeme[0] == '\"' && lexeme[lexeme.len - 1] == '\"' {
        let inner = lexeme[1..lexeme.len - 1];
        var i: i64 = 0;
        while i < inner.len {
            let b = inner[i];
            if b == '\\' && i + 1 < inner.len {
                let esc = inner[i + 1];
                if esc == 'n' { p.string_data.push(10); }
                else if esc == 'r' { p.string_data.push(13); }
                else if esc == 't' { p.string_data.push(9); }
                else if esc == '0' { p.string_data.push(0); }
                else if esc == '\\' { p.string_data.push(92); }
                else if esc == '\"' { p.string_data.push(34); }
                else { p.string_data.push(esc); }
                i += 2;
            } else {
                p.string_data.push(b);
                i += 1;
            }
        }
    } else {
        for b in lexeme {
            p.string_data.push(b);
        }
    }
    p.string_data.push(0); // null terminator
    return (p.string_data.len - start_len - 1);
}

// Prefix expression parsing
recursive fn parse_prefix(p: Parser&) -> i32 {
    let tok = p.curr;

    if match_tok(p, TokenKind.IntLit) {
        var node = AstNode {
            kind: AstKind.IntLit,
            typ: if tok.is_u64_lit { GooseType.U64 } else { GooseType.IntLiteral },
            line: tok.line,
            col: tok.col,
            int_val: tok.int_val,
            uint_val: tok.uint_val,
        };
        return alloc_node(p.pool, node);
    }

    if match_tok(p, TokenKind.FloatLit) {
        var node = AstNode {
            kind: AstKind.FloatLit,
            typ: GooseType.FloatLiteral,
            line: tok.line,
            col: tok.col,
            float_val: tok.float_val,
        };
        return alloc_node(p.pool, node);
    }

    if match_tok(p, TokenKind.CharLit) {
        var node = AstNode {
            kind: AstKind.CharLit,
            typ: GooseType.U8,
            line: tok.line,
            col: tok.col,
            int_val: tok.int_val,
            uint_val: tok.uint_val,
        };
        return alloc_node(p.pool, node);
    }

    if match_tok(p, TokenKind.StringLit) {
        let str_offset = 1024 + p.string_data.len;
        let str_len = append_unescaped_string(p, tok.lexeme);
        var node = AstNode {
            kind: AstKind.StringLit,
            typ: GooseType.SliceU8,
            line: tok.line,
            col: tok.col,
            int_val: str_offset,
            uint_val: str_len as! u64,
        };
        copy_token_lexeme(tok, node.name);
        return alloc_node(p.pool, node);
    }

    if match_tok(p, TokenKind.KwTrue) {
        var node = AstNode {
            kind: AstKind.BoolLit,
            typ: GooseType.Bool,
            line: tok.line,
            col: tok.col,
            int_val: 1,
        };
        return alloc_node(p.pool, node);
    }

    if match_tok(p, TokenKind.KwFalse) {
        var node = AstNode {
            kind: AstKind.BoolLit,
            typ: GooseType.Bool,
            line: tok.line,
            col: tok.col,
            int_val: 0,
        };
        return alloc_node(p.pool, node);
    }

    // Identifiers or function calls
    if match_tok(p, TokenKind.Ident) {
        var ident_name: u8[..64] = [];
        copy_token_lexeme(tok, ident_name);

        if match_tok(p, TokenKind.LParen) {
            // Function call: f(arg1, arg2)
            var call_node = AstNode {
                kind: AstKind.Call,
                line: tok.line,
                col: tok.col,
                name: ident_name,
                args: [],
            };
            if !check(p, TokenKind.RParen) {
                while true {
                    let arg = parse_expression(p, 0);
                    if call_node.args.len < call_node.args.cap {
                        call_node.args.push(arg);
                    }
                    if !match_tok(p, TokenKind.Comma) {
                        break;
                    }
                }
            }
            expect(p, TokenKind.RParen, "expected ')' after call arguments");
            return alloc_node(p.pool, call_node);
        }

        let s_idx = find_struct_idx(p, ident_name[..]);
        if s_idx >= 0 && match_tok(p, TokenKind.LBrace) {
            var s_node = AstNode {
                kind: AstKind.StructLit,
                typ: GooseType.StructType,
                line: tok.line,
                col: tok.col,
                name: ident_name,
                args: [],
            };
            let s_decl = p.structs[s_idx];
            for _ in s_decl.fields.len {
                s_node.args.push(-1);
            }
            while !check(p, TokenKind.RBrace) && !check(p, TokenKind.Eof) {
                if match_tok(p, TokenKind.DotDot) {
                    match_tok(p, TokenKind.Comma);
                    continue;
                }
                let f_tok = p.curr;
                if expect(p, TokenKind.Ident, "expected field name in struct literal") {
                    expect(p, TokenKind.Colon, "expected ':' after field name");
                    let f_val = parse_expression(p, 0);
                    for fi in s_decl.fields.len {
                        if s_decl.fields[fi].name[..] == f_tok.lexeme {
                            s_node.args[fi] = f_val;
                        }
                    }
                }
                if !match_tok(p, TokenKind.Comma) {
                    break;
                }
            }
            expect(p, TokenKind.RBrace, "expected '}' after struct literal");
            return alloc_node(p.pool, s_node);
        }

        var node = AstNode {
            kind: AstKind.Ident,
            line: tok.line,
            col: tok.col,
            name: ident_name,
        };
        return alloc_node(p.pool, node);
    }

    // match expression
    if match_tok(p, TokenKind.KwMatch) {
        let scrutinee = parse_expression(p, 0);
        expect(p, TokenKind.LBrace, "expected '{' after match expression");
        var m_node = AstNode {
            kind: AstKind.MatchExpr,
            line: tok.line,
            col: tok.col,
            lhs: scrutinee,
            args: [],
            stmts: [],
        };
        while !check(p, TokenKind.RBrace) && !check(p, TokenKind.Eof) {
            let pat_node = parse_expression(p, 0);
            expect(p, TokenKind.FatArrow, "expected '=>' in match arm");
            var arm_body: i32 = -1;
            if match_tok(p, TokenKind.LBrace) {
                arm_body = parse_block_expression(p);
            } else {
                arm_body = parse_expression(p, 0);
            }
            if m_node.args.len < m_node.args.cap && m_node.stmts.len < m_node.stmts.cap {
                m_node.args.push(pat_node);
                m_node.stmts.push(arm_body);
            }
            match_tok(p, TokenKind.Comma);
        }
        expect(p, TokenKind.RBrace, "expected '}' after match arms");
        return alloc_node(p.pool, m_node);
    }

    // Grouping (expr)
    if match_tok(p, TokenKind.LParen) {
        let inner = parse_expression(p, 0);
        expect(p, TokenKind.RParen, "expected ')' after grouped expression");
        return inner;
    }

    // Prefix unary operators: -, !, ~, &
    if match_tok(p, TokenKind.Minus) || match_tok(p, TokenKind.Bang) || match_tok(p, TokenKind.Tilde) || match_tok(p, TokenKind.Amp) {
        let op_tok = tok;
        let operand = parse_expression(p, 11);
        var un_node = AstNode {
            kind: AstKind.Unary,
            line: op_tok.line,
            col: op_tok.col,
            op: op_tok.kind,
            lhs: operand,
        };
        return alloc_node(p.pool, un_node);
    }

    // if-else as expression
    if match_tok(p, TokenKind.KwIf) {
        let cond = parse_expression(p, 0);
        expect(p, TokenKind.LBrace, "expected '{' after if condition");
        let then_expr = parse_block_expression(p);
        var else_expr: i32 = -1;
        if match_tok(p, TokenKind.KwElse) {
            if check(p, TokenKind.KwIf) {
                else_expr = parse_prefix(p);
            } else {
                expect(p, TokenKind.LBrace, "expected '{' after else");
                else_expr = parse_block_expression(p);
            }
        }
        var if_node = AstNode {
            kind: AstKind.IfExpr,
            line: tok.line,
            col: tok.col,
            lhs: cond,
            rhs: then_expr,
            extra: else_expr,
        };
        return alloc_node(p.pool, if_node);
    }

    // block { ... } as expression
    if match_tok(p, TokenKind.KwBlock) {
        expect(p, TokenKind.LBrace, "expected '{' after block");
        return parse_block_expression(p);
    }

    // Bare { ... } block
    if match_tok(p, TokenKind.LBrace) {
        return parse_block_expression(p);
    }

    set_error(p, "unexpected token in expression");
    advance(p);
    return -1;
}

// Infix expression parsing (Pratt loop)
recursive fn parse_expression(p: Parser&, min_prec: i32) -> i32 {
    var left = parse_prefix(p);
    if left < 0 { return -1; }

    while true {
        let op_tok = p.curr;

        // Postfix cast: `x as T` or `x as! T`
        if match_tok(p, TokenKind.KwAs) {
            let is_unchecked = match_tok(p, TokenKind.Bang);
            let target_type = parse_goose_type(p);
            var cast_node = AstNode {
                kind: AstKind.Cast,
                typ: target_type,
                line: op_tok.line,
                col: op_tok.col,
                lhs: left,
                is_unchecked: is_unchecked,
            };
            left = alloc_node(p.pool, cast_node);
            continue;
        }

        // Postfix indexing: expr[idx]
        if match_tok(p, TokenKind.LBracket) {
            let idx_expr = parse_expression(p, 0);
            expect(p, TokenKind.RBracket, "expected ']' after index");
            var idx_node = AstNode {
                kind: AstKind.IndexAccess,
                line: op_tok.line,
                col: op_tok.col,
                lhs: left,
                rhs: idx_expr,
            };
            left = alloc_node(p.pool, idx_node);
            continue;
        }

        // Postfix UFCS or field access: `x.f(...)` or `x.field`
        if match_tok(p, TokenKind.Dot) {
            let member_tok = p.curr;
            if expect(p, TokenKind.Ident, "expected identifier after '.'") {
                var member_name: u8[..64] = [];
                copy_token_lexeme(member_tok, member_name);

                if match_tok(p, TokenKind.LParen) {
                    // UFCS method call: x.f(arg1) -> Call f(x, arg1)
                    var call_node = AstNode {
                        kind: AstKind.Call,
                        line: member_tok.line,
                        col: member_tok.col,
                        name: member_name,
                        args: [],
                    };
                    call_node.args.push(left); // receiver is 1st argument
                    if !check(p, TokenKind.RParen) {
                        while true {
                            let arg = parse_expression(p, 0);
                            if call_node.args.len < call_node.args.cap {
                                call_node.args.push(arg);
                            }
                            if !match_tok(p, TokenKind.Comma) {
                                break;
                            }
                        }
                    }
                    expect(p, TokenKind.RParen, "expected ')' after UFCS arguments");
                    left = alloc_node(p.pool, call_node);
                    continue;
                } else {
                    var field_node = AstNode {
                        kind: AstKind.FieldAccess,
                        line: member_tok.line,
                        col: member_tok.col,
                        lhs: left,
                        name: member_name,
                    };
                    left = alloc_node(p.pool, field_node);
                    continue;
                }
            }
        }

        // Binary operators
        let prec = get_binary_precedence(op_tok.kind);
        if prec <= min_prec {
            break;
        }

        advance(p); // consume binary operator
        let right = parse_expression(p, prec);
        var bin_node = AstNode {
            kind: AstKind.Binary,
            line: op_tok.line,
            col: op_tok.col,
            op: op_tok.kind,
            lhs: left,
            rhs: right,
        };
        left = alloc_node(p.pool, bin_node);
    }

    return left;
}

// Parses block body until matching '}'
recursive fn parse_block_expression(p: Parser&) -> i32 {
    var blk_node = AstNode {
        kind: AstKind.Block,
        line: p.curr.line,
        col: p.curr.col,
        lhs: -1, // tail expression
        stmts: [],
    };

    while !check(p, TokenKind.RBrace) && !check(p, TokenKind.Eof) {
        let stmt = parse_statement(p);
        if stmt >= 0 {
            if blk_node.stmts.len < blk_node.stmts.cap {
                blk_node.stmts.push(stmt);
            }
        }
    }
    expect(p, TokenKind.RBrace, "expected '}' to close block");
    return alloc_node(p.pool, blk_node);
}

// Statement parser
recursive fn parse_statement(p: Parser&) -> i32 {
    let tok = p.curr;

    // 1. let / var / const variable declarations
    if match_tok(p, TokenKind.KwLet) || match_tok(p, TokenKind.KwVar) || match_tok(p, TokenKind.KwConst) {
        let is_mut = (tok.kind == TokenKind.KwVar);
        let name_tok = p.curr;
        expect(p, TokenKind.Ident, "expected variable name");
        var var_name: u8[..64] = [];
        copy_token_lexeme(name_tok, var_name);

        var decl_type = GooseType.Void;
        if match_tok(p, TokenKind.Colon) {
            decl_type = parse_goose_type(p);
        }

        var init_expr: i32 = -1;
        if match_tok(p, TokenKind.Eq) || match_tok(p, TokenKind.DotEq) {
            init_expr = parse_expression(p, 0);
        }
        expect(p, TokenKind.Semi, "expected ';' after variable declaration");

        var node = AstNode {
            kind: AstKind.VarDecl,
            typ: decl_type,
            line: tok.line,
            col: tok.col,
            name: var_name,
            lhs: init_expr,
            is_mut: is_mut,
        };
        return alloc_node(p.pool, node);
    }

    // 2. return [expr];
    if match_tok(p, TokenKind.KwReturn) {
        var ret_val: i32 = -1;
        if !check(p, TokenKind.Semi) {
            ret_val = parse_expression(p, 0);
        }
        expect(p, TokenKind.Semi, "expected ';' after return");
        var node = AstNode {
            kind: AstKind.Return,
            line: tok.line,
            col: tok.col,
            lhs: ret_val,
        };
        return alloc_node(p.pool, node);
    }

    // 3. break [expr];
    if match_tok(p, TokenKind.KwBreak) {
        var brk_val: i32 = -1;
        if !check(p, TokenKind.Semi) {
            brk_val = parse_expression(p, 0);
        }
        expect(p, TokenKind.Semi, "expected ';' after break");
        var node = AstNode {
            kind: AstKind.Break,
            line: tok.line,
            col: tok.col,
            lhs: brk_val,
        };
        return alloc_node(p.pool, node);
    }

    // 4. continue;
    if match_tok(p, TokenKind.KwContinue) {
        expect(p, TokenKind.Semi, "expected ';' after continue");
        var node = AstNode {
            kind: AstKind.Continue,
            line: tok.line,
            col: tok.col,
        };
        return alloc_node(p.pool, node);
    }

    // 5. while cond { body }
    if match_tok(p, TokenKind.KwWhile) {
        let cond = parse_expression(p, 0);
        expect(p, TokenKind.LBrace, "expected '{' after while condition");
        let body = parse_block_expression(p);
        var node = AstNode {
            kind: AstKind.While,
            line: tok.line,
            col: tok.col,
            lhs: cond,
            rhs: body,
        };
        return alloc_node(p.pool, node);
    }

    // 6. loop { body }
    if match_tok(p, TokenKind.KwLoop) {
        expect(p, TokenKind.LBrace, "expected '{' after loop");
        let body = parse_block_expression(p);
        var node = AstNode {
            kind: AstKind.Loop,
            line: tok.line,
            col: tok.col,
            lhs: body,
        };
        return alloc_node(p.pool, node);
    }

    // 7. for i in 0..N { body } or for i in N { body }
    if match_tok(p, TokenKind.KwFor) {
        let it_tok = p.curr;
        expect(p, TokenKind.Ident, "expected iterator variable name");
        var it_name: u8[..64] = [];
        copy_token_lexeme(it_tok, it_name);

        var iter_type = GooseType.I64;
        if match_tok(p, TokenKind.Colon) {
            iter_type = parse_goose_type(p);
        }
        expect(p, TokenKind.KwIn, "expected 'in' in for loop");

        let first_bound = parse_expression(p, 0);
        var start_expr: i32 = -1;
        var end_expr: i32 = -1;

        if match_tok(p, TokenKind.DotDot) {
            // for i in A..B
            start_expr = first_bound;
            end_expr = parse_expression(p, 0);
        } else {
            // for i in N (equivalent to 0..N per Spec §6.5)
            var zero_node = AstNode {
                kind: AstKind.IntLit,
                typ: GooseType.IntLiteral,
                int_val: 0,
            };
            start_expr = alloc_node(p.pool, zero_node);
            end_expr = first_bound;
        }

        expect(p, TokenKind.LBrace, "expected '{' after for header");
        let body = parse_block_expression(p);
        var node = AstNode {
            kind: AstKind.ForRange,
            line: tok.line,
            col: tok.col,
            name: it_name,
            typ: iter_type,
            lhs: start_expr,
            rhs: end_expr,
            extra: body,
        };
        return alloc_node(p.pool, node);
    }

    // 8. guard cond else { body } or guard cond; (Spec §6.4)
    if match_tok(p, TokenKind.KwGuard) {
        let cond = parse_expression(p, 0);
        var else_body: i32 = -1;
        if match_tok(p, TokenKind.KwElse) {
            expect(p, TokenKind.LBrace, "expected '{' after guard else");
            else_body = parse_block_expression(p);
        } else {
            expect(p, TokenKind.Semi, "expected ';' after bare guard");
        }
        var node = AstNode {
            kind: AstKind.Guard,
            line: tok.line,
            col: tok.col,
            lhs: cond,
            rhs: else_body,
        };
        return alloc_node(p.pool, node);
    }

    // 9. defer stmt; or defer { body } (Spec §6.6)
    if match_tok(p, TokenKind.KwDefer) {
        var def_body: i32 = -1;
        if match_tok(p, TokenKind.LBrace) {
            def_body = parse_block_expression(p);
        } else {
            def_body = parse_statement(p);
        }
        var node = AstNode {
            kind: AstKind.Defer,
            line: tok.line,
            col: tok.col,
            lhs: def_body,
        };
        return alloc_node(p.pool, node);
    }

    // 10. Expressions, assignments, or increments
    let expr = parse_expression(p, 0);

    // Assignment: target = expr; or target += expr;
    let assign_op = p.curr;
    if match_tok(p, TokenKind.Eq) || match_tok(p, TokenKind.DotEq) ||
       match_tok(p, TokenKind.PlusEq) || match_tok(p, TokenKind.MinusEq) ||
       match_tok(p, TokenKind.StarEq) || match_tok(p, TokenKind.SlashEq) ||
       match_tok(p, TokenKind.PercentEq) || match_tok(p, TokenKind.AmpEq) ||
       match_tok(p, TokenKind.PipeEq) || match_tok(p, TokenKind.CaretEq) ||
       match_tok(p, TokenKind.ShlEq) || match_tok(p, TokenKind.ShrEq) {
        let val_expr = parse_expression(p, 0);
        expect(p, TokenKind.Semi, "expected ';' after assignment");
        var assign_node = AstNode {
            kind: AstKind.Assign,
            line: assign_op.line,
            col: assign_op.col,
            op: assign_op.kind,
            lhs: expr,
            rhs: val_expr,
        };
        return alloc_node(p.pool, assign_node);
    }

    // Increments / Decrements: x++; or x--; (Spec §2, §6.1)
    let inc_op = p.curr;
    if match_tok(p, TokenKind.PlusPlus) || match_tok(p, TokenKind.MinusMinus) {
        expect(p, TokenKind.Semi, "expected ';' after increment/decrement");
        var inc_node = AstNode {
            kind: AstKind.IncDec,
            line: inc_op.line,
            col: inc_op.col,
            op: inc_op.kind,
            lhs: expr,
        };
        return alloc_node(p.pool, inc_node);
    }

    // Expression statement or block trailing expression
    if match_tok(p, TokenKind.Semi) {
        var node = AstNode {
            kind: AstKind.ExprStmt,
            line: tok.line,
            col: tok.col,
            lhs: expr,
        };
        return alloc_node(p.pool, node);
    }

    return expr;
}

// Parses top-level declarations: fn, global let/var/const, namespace, import
fn parse_program(p: Parser&) {
    while !check(p, TokenKind.Eof) {
        // Skip namespace and import statements
        if match_tok(p, TokenKind.KwNamespace) {
            while !check(p, TokenKind.Semi) && !check(p, TokenKind.Eof) { advance(p); }
            match_tok(p, TokenKind.Semi);
            continue;
        }
        if match_tok(p, TokenKind.KwImport) {
            while !check(p, TokenKind.Semi) && !check(p, TokenKind.Eof) { advance(p); }
            match_tok(p, TokenKind.Semi);
            continue;
        }

        // Struct declarations
        if match_tok(p, TokenKind.KwStruct) {
            let s_name_tok = p.curr;
            expect(p, TokenKind.Ident, "expected struct name");
            var s_decl = StructDecl {
                name: [],
                fields: [],
                byte_size: 0,
            };
            copy_token_lexeme(s_name_tok, s_decl.name);
            expect(p, TokenKind.LBrace, "expected '{' in struct declaration");
            var cur_offset: i32 = 0;
            while !check(p, TokenKind.RBrace) && !check(p, TokenKind.Eof) {
                let f_name_tok = p.curr;
                expect(p, TokenKind.Ident, "expected struct field name");
                var f_name: u8[..64] = [];
                copy_token_lexeme(f_name_tok, f_name);
                expect(p, TokenKind.Colon, "expected ':' after struct field name");
                let f_type = parse_goose_type(p);
                if match_tok(p, TokenKind.Eq) {
                    let _ = parse_expression(p, 0);
                }
                if s_decl.fields.len < s_decl.fields.cap {
                    s_decl.fields.push(StructFieldDecl {
                        name: f_name,
                        field_type: f_type,
                        offset: cur_offset,
                    });
                    cur_offset += 8;
                }
                if !match_tok(p, TokenKind.Comma) {
                    break;
                }
            }
            s_decl.byte_size = cur_offset;
            expect(p, TokenKind.RBrace, "expected '}' after struct declaration");
            var existing_s: i32 = -1;
            for si in p.structs.len {
                if p.structs[si].name[..] == s_decl.name[..] {
                    existing_s = si as! i32;
                    break;
                }
            }
            if existing_s >= 0 {
                p.structs[existing_s] = s_decl;
            } else if p.structs.len < p.structs.cap {
                p.structs.push(s_decl);
            }
            continue;
        }

        // Enum declarations
        if match_tok(p, TokenKind.KwEnum) {
            let e_name_tok = p.curr;
            expect(p, TokenKind.Ident, "expected enum name");
            var e_decl = EnumDecl {
                name: [],
                variants: [],
            };
            copy_token_lexeme(e_name_tok, e_decl.name);
            expect(p, TokenKind.LBrace, "expected '{' in enum declaration");
            while !check(p, TokenKind.RBrace) && !check(p, TokenKind.Eof) {
                let v_tok = p.curr;
                expect(p, TokenKind.Ident, "expected enum variant name");
                var v_name: u8[..64] = [];
                copy_token_lexeme(v_tok, v_name);
                if e_decl.variants.len < e_decl.variants.cap {
                    e_decl.variants.push(v_name);
                }
                if !match_tok(p, TokenKind.Comma) {
                    break;
                }
            }
            expect(p, TokenKind.RBrace, "expected '}' after enum declaration");
            var existing_e: i32 = -1;
            for ei in p.enums.len {
                if p.enums[ei].name[..] == e_decl.name[..] {
                    existing_e = ei as! i32;
                    break;
                }
            }
            if existing_e >= 0 {
                p.enums[existing_e] = e_decl;
            } else if p.enums.len < p.enums.cap {
                p.enums.push(e_decl);
            }
            continue;
        }

        // Extern function declarations (Goose Spec §7.10 & §24)
        if match_tok(p, TokenKind.KwExtern) {
            expect(p, TokenKind.KwFn, "expected 'fn' after 'extern'");
            let fn_name_tok = p.curr;
            expect(p, TokenKind.Ident, "expected extern function name");
            var fn_name: u8[..64] = [];
            copy_token_lexeme(fn_name_tok, fn_name);

            expect(p, TokenKind.LParen, "expected '(' after extern function name");
            var params: ParamDecl[..16] = [];
            if !check(p, TokenKind.RParen) {
                while true {
                    let is_p_mut = match_tok(p, TokenKind.KwVar);
                    let p_name_tok = p.curr;
                    expect(p, TokenKind.Ident, "expected parameter name");
                    var p_name: u8[..64] = [];
                    copy_token_lexeme(p_name_tok, p_name);
                    expect(p, TokenKind.Colon, "expected ':' after parameter name");
                    let p_type = parse_goose_type(p);
                    if params.len < params.cap {
                        params.push(ParamDecl { name: p_name, param_type: p_type, is_mut: is_p_mut });
                    }
                    if !match_tok(p, TokenKind.Comma) {
                        break;
                    }
                }
            }
            expect(p, TokenKind.RParen, "expected ')' after extern parameter list");

            var ret_type = GooseType.Void;
            if match_tok(p, TokenKind.Arrow) {
                ret_type = parse_goose_type(p);
            }

            var mod_name: u8[..64] = [];
            var fld_name: u8[..64] = [];
            if match_tok(p, TokenKind.Eq) {
                let sym_tok = p.curr;
                expect(p, TokenKind.StringLit, "expected string literal after '=' in extern fn");
                let raw = sym_tok.lexeme;
                let inner = if raw.len >= 2 { raw[1..raw.len - 1] } else { raw };
                var dot_pos: i64 = -1;
                for idx in inner.len {
                    if inner[idx] == '.' {
                        dot_pos = idx;
                        break;
                    }
                }
                if dot_pos > 0 {
                    for i in dot_pos { if mod_name.len < mod_name.cap { mod_name.push(inner[i]); } }
                    for i in (dot_pos + 1)..inner.len { if fld_name.len < fld_name.cap { fld_name.push(inner[i]); } }
                } else {
                    mod_name.push('e'); mod_name.push('n'); mod_name.push('v');
                    for b in inner { if fld_name.len < fld_name.cap { fld_name.push(b); } }
                }
            } else {
                mod_name.push('e'); mod_name.push('n'); mod_name.push('v');
                for b in fn_name { if fld_name.len < fld_name.cap { fld_name.push(b); } }
            }
            expect(p, TokenKind.Semi, "expected ';' after extern fn declaration");

            if p.extern_funcs.len < p.extern_funcs.cap {
                p.extern_funcs.push(ExternFuncDecl {
                    name: fn_name,
                    module_name: mod_name,
                    field_name: fld_name,
                    params: params,
                    ret_type: ret_type,
                });
            }
            continue;
        }

        // Global declarations
        if check(p, TokenKind.KwConst) || check(p, TokenKind.KwLet) || check(p, TokenKind.KwVar) {
            let kw_kind = p.curr.kind;
            advance(p);
            let is_mut = (kw_kind == TokenKind.KwVar);
            let name_tok = p.curr;
            expect(p, TokenKind.Ident, "expected global name");
            var g_name: u8[..64] = [];
            copy_token_lexeme(name_tok, g_name);

            var g_type = GooseType.Void;
            if match_tok(p, TokenKind.Colon) {
                g_type = parse_goose_type(p);
            }
            var init_expr: i32 = -1;
            var c_val: i64 = 0;
            if match_tok(p, TokenKind.Eq) {
                init_expr = parse_expression(p, 0);
                if init_expr >= 0 {
                    let init_node = get_node(p.pool, init_expr);
                    if init_node.kind == AstKind.IntLit || init_node.kind == AstKind.BoolLit || init_node.kind == AstKind.CharLit {
                        c_val = init_node.int_val;
                    } else if init_node.kind == AstKind.Unary && init_node.op == TokenKind.Minus && init_node.lhs >= 0 {
                        let inner_node = get_node(p.pool, init_node.lhs);
                        c_val = -inner_node.int_val;
                    }
                }
            }
            expect(p, TokenKind.Semi, "expected ';' after global declaration");

            let g_decl = GlobalDecl {
                name: g_name,
                is_mut: is_mut,
                is_named_const: (kw_kind == TokenKind.KwConst),
                decl_type: if g_type == GooseType.Void { GooseType.I64 } else { g_type },
                init_expr: init_expr,
                const_val: c_val,
            };
            var existing_g: i32 = -1;
            for gi in p.globals.len {
                if p.globals[gi].name[..] == g_name[..] {
                    existing_g = gi as! i32;
                    break;
                }
            }
            if existing_g >= 0 {
                p.globals[existing_g] = g_decl;
            } else if p.globals.len < p.globals.cap {
                p.globals.push(g_decl);
            }
            continue;
        }

        // Functions
        var is_export = false;
        var export_name: u8[..64] = [];
        if match_tok(p, TokenKind.KwExport) {
            is_export = true;
            if check(p, TokenKind.StringLit) {
                let s_tok = p.curr;
                advance(p);
                // Strip quotes
                let raw_lex = s_tok.lexeme;
                if raw_lex.len >= 2 {
                    let unq = raw_lex[1..raw_lex.len - 1];
                    for b in unq {
                        if export_name.len < export_name.cap {
                            export_name.push(b);
                        }
                    }
                }
            }
        }

        var is_inline = match_tok(p, TokenKind.KwInline);
        var is_recursive = match_tok(p, TokenKind.KwRecursive);
        var is_checkfree = match_tok(p, TokenKind.KwCheckfree);

        if match_tok(p, TokenKind.KwFn) {
            let fn_name_tok = p.curr;
            expect(p, TokenKind.Ident, "expected function name");
            var fn_name: u8[..64] = [];
            copy_token_lexeme(fn_name_tok, fn_name);

            if is_export && export_name.len == 0 {
                // Default export name equals function name
                for b in fn_name { export_name.push(b); }
            }

            expect(p, TokenKind.LParen, "expected '(' after function name");
            var params: ParamDecl[..16] = [];
            if !check(p, TokenKind.RParen) {
                while true {
                    let is_p_mut = match_tok(p, TokenKind.KwVar);
                    let p_name_tok = p.curr;
                    expect(p, TokenKind.Ident, "expected parameter name");
                    var p_name: u8[..64] = [];
                    copy_token_lexeme(p_name_tok, p_name);

                    expect(p, TokenKind.Colon, "expected ':' after parameter name");
                    let p_type = parse_goose_type(p);

                    if params.len < params.cap {
                        params.push(ParamDecl {
                            name: p_name,
                            param_type: p_type,
                            is_mut: is_p_mut,
                        });
                    }

                    if !match_tok(p, TokenKind.Comma) {
                        break;
                    }
                }
            }
            expect(p, TokenKind.RParen, "expected ')' after parameter list");

            var ret_type = GooseType.Void;
            if match_tok(p, TokenKind.Arrow) {
                ret_type = parse_goose_type(p);
            }

            expect(p, TokenKind.LBrace, "expected '{' before function body");
            let body = parse_block_expression(p);

            let f_decl = FuncDecl {
                name: fn_name,
                is_export: is_export,
                export_name: export_name,
                is_inline: is_inline,
                is_recursive: is_recursive,
                is_checkfree: is_checkfree,
                params: params,
                ret_type: ret_type,
                body_node: body,
            };
            var existing_f: i32 = -1;
            for fi in p.funcs.len {
                if p.funcs[fi].name[..] == fn_name[..] {
                    existing_f = fi as! i32;
                    break;
                }
            }
            if existing_f >= 0 {
                p.funcs[existing_f] = f_decl;
            } else if p.funcs.len < p.funcs.cap {
                p.funcs.push(f_decl);
            }
            continue;
        }

        // Unknown or unsupported top-level token: skip to avoid infinite loop
        advance(p);
    }
}
