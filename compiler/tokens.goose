// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Lexical token definitions for the Goose-to-WebAssembly compiler.
// Conforms to Goose Language Specification v4 Section 2 & Appendix A.
namespace gosling;

import std;

enum TokenKind {
    Eof,
    Invalid,

    // Identifiers and literals
    Ident,
    IntLit,
    FloatLit,
    StringLit,
    CharLit,

    // Keywords (Goose Spec Appendix A)
    KwImport,
    KwNamespace,
    KwStruct,
    KwEnum,
    KwType,
    KwFn,
    KwThreadFn,
    KwExport,
    KwSimd,
    KwRecursive,
    KwInline,
    KwCheckfree,
    KwLet,
    KwVar,
    KwExtern,
    KwConst,
    KwPad,
    KwReusable,
    KwIf,
    KwElse,
    KwWhile,
    KwFor,
    KwIn,
    KwLoop,
    KwBlock,
    KwGuard,
    KwDefer,
    KwMatch,
    KwReturn,
    KwFrom,
    KwBreak,
    KwContinue,
    KwAs,
    KwTrue,
    KwFalse,
    KwNull,
    KwSelf,

    // Built-in scalar type keywords
    KwBool,
    KwVarint,
    KwI8,
    KwI16,
    KwI32,
    KwI64,
    KwU8,
    KwU16,
    KwU32,
    KwU64,
    KwF32,
    KwF64,

    // Delimiters and punctuation
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    ColonColon,
    Dot,
    DotDot,
    Arrow,
    FatArrow,
    Question,

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Tilde,
    Bang,
    Shl,
    Shr,

    // Comparisons
    EqEq,
    BangEq,
    DotEqEq,
    DotBangEq,
    Lt,
    Le,
    Gt,
    Ge,

    // Logical
    AmpAmp,
    PipePipe,

    // Assignments and mutations
    Eq,
    DotEq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    ShlEq,
    ShrEq,
    PlusPlus,
    MinusMinus,
}

struct Token {
    kind: TokenKind = TokenKind.Eof,
    lexeme: const u8[:] = "",
    line: u32 = 1,
    col: u32 = 1,
    int_val: i64 = 0,
    uint_val: u64 = 0,
    is_u64_lit: bool = false,
    float_val: f64 = 0.0,
}

fn token_kind_name(k: TokenKind) -> const u8[:] {
    return match k {
        Eof => "eof",
        Invalid => "invalid",
        Ident => "ident",
        IntLit => "int_lit",
        FloatLit => "float_lit",
        StringLit => "string_lit",
        CharLit => "char_lit",
        KwImport => "import",
        KwNamespace => "namespace",
        KwStruct => "struct",
        KwEnum => "enum",
        KwType => "type",
        KwFn => "fn",
        KwThreadFn => "thread_fn",
        KwExport => "export",
        KwSimd => "simd",
        KwRecursive => "recursive",
        KwInline => "inline",
        KwCheckfree => "checkfree",
        KwLet => "let",
        KwVar => "var",
        KwExtern => "extern",
        KwConst => "const",
        KwPad => "pad",
        KwReusable => "reusable",
        KwIf => "if",
        KwElse => "else",
        KwWhile => "while",
        KwFor => "for",
        KwIn => "in",
        KwLoop => "loop",
        KwBlock => "block",
        KwGuard => "guard",
        KwDefer => "defer",
        KwMatch => "match",
        KwReturn => "return",
        KwFrom => "from",
        KwBreak => "break",
        KwContinue => "continue",
        KwAs => "as",
        KwTrue => "true",
        KwFalse => "false",
        KwNull => "null",
        KwSelf => "self",
        KwBool => "bool",
        KwVarint => "varint",
        KwI8 => "i8",
        KwI16 => "i16",
        KwI32 => "i32",
        KwI64 => "i64",
        KwU8 => "u8",
        KwU16 => "u16",
        KwU32 => "u32",
        KwU64 => "u64",
        KwF32 => "f32",
        KwF64 => "f64",
        LParen => "(",
        RParen => ")",
        LBrace => "{",
        RBrace => "}",
        LBracket => "[",
        RBracket => "]",
        Comma => ",",
        Semi => ";",
        Colon => ":",
        ColonColon => "::",
        Dot => ".",
        DotDot => "..",
        Arrow => "->",
        FatArrow => "=>",
        Question => "?",
        Plus => "+",
        Minus => "-",
        Star => "*",
        Slash => "/",
        Percent => "%",
        Amp => "&",
        Pipe => "|",
        Caret => "^",
        Tilde => "~",
        Bang => "!",
        Shl => "<<",
        Shr => ">>",
        EqEq => "==",
        BangEq => "!=",
        DotEqEq => ".==",
        DotBangEq => ".!=",
        Lt => "<",
        Le => "<=",
        Gt => ">",
        Ge => ">=",
        AmpAmp => "&&",
        PipePipe => "||",
        Eq => "=",
        DotEq => ".=",
        PlusEq => "+=",
        MinusEq => "-=",
        StarEq => "*=",
        SlashEq => "/=",
        PercentEq => "%=",
        AmpEq => "&=",
        PipeEq => "|=",
        CaretEq => "^=",
        ShlEq => "<<=",
        ShrEq => ">>=",
        PlusPlus => "++",
        MinusMinus => "--",
    };
}

fn lookup_keyword(word: const u8[:]) -> TokenKind {
    if word == "fn" { return TokenKind.KwFn; }
    if word == "let" { return TokenKind.KwLet; }
    if word == "var" { return TokenKind.KwVar; }
    if word == "const" { return TokenKind.KwConst; }
    if word == "if" { return TokenKind.KwIf; }
    if word == "else" { return TokenKind.KwElse; }
    if word == "while" { return TokenKind.KwWhile; }
    if word == "for" { return TokenKind.KwFor; }
    if word == "in" { return TokenKind.KwIn; }
    if word == "loop" { return TokenKind.KwLoop; }
    if word == "block" { return TokenKind.KwBlock; }
    if word == "guard" { return TokenKind.KwGuard; }
    if word == "defer" { return TokenKind.KwDefer; }
    if word == "match" { return TokenKind.KwMatch; }
    if word == "return" { return TokenKind.KwReturn; }
    if word == "from" { return TokenKind.KwFrom; }
    if word == "break" { return TokenKind.KwBreak; }
    if word == "continue" { return TokenKind.KwContinue; }
    if word == "as" { return TokenKind.KwAs; }
    if word == "true" { return TokenKind.KwTrue; }
    if word == "false" { return TokenKind.KwFalse; }
    if word == "null" { return TokenKind.KwNull; }
    if word == "self" { return TokenKind.KwSelf; }
    if word == "export" { return TokenKind.KwExport; }
    if word == "extern" { return TokenKind.KwExtern; }
    if word == "inline" { return TokenKind.KwInline; }
    if word == "recursive" { return TokenKind.KwRecursive; }
    if word == "checkfree" { return TokenKind.KwCheckfree; }
    if word == "simd" { return TokenKind.KwSimd; }
    if word == "thread_fn" { return TokenKind.KwThreadFn; }
    if word == "struct" { return TokenKind.KwStruct; }
    if word == "enum" { return TokenKind.KwEnum; }
    if word == "type" { return TokenKind.KwType; }
    if word == "namespace" { return TokenKind.KwNamespace; }
    if word == "import" { return TokenKind.KwImport; }
    if word == "pad" { return TokenKind.KwPad; }
    if word == "reusable" { return TokenKind.KwReusable; }
    if word == "bool" { return TokenKind.KwBool; }
    if word == "varint" { return TokenKind.KwVarint; }
    if word == "i8" { return TokenKind.KwI8; }
    if word == "i16" { return TokenKind.KwI16; }
    if word == "i32" { return TokenKind.KwI32; }
    if word == "i64" { return TokenKind.KwI64; }
    if word == "u8" { return TokenKind.KwU8; }
    if word == "u16" { return TokenKind.KwU16; }
    if word == "u32" { return TokenKind.KwU32; }
    if word == "u64" { return TokenKind.KwU64; }
    if word == "f32" { return TokenKind.KwF32; }
    if word == "f64" { return TokenKind.KwF64; }
    return TokenKind.Ident;
}
