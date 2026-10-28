// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Zero-allocation streaming lexer for the Goose programming language.
// Strictly conforms to Goose Language Specification v4 Section 1 & 2.
namespace gosling;

import std;
import core from "..";
import compiler.tokens;

struct Lexer {
    src: const u8[:] = "",
    cursor: i64 = 0,
    line: u32 = 1,
    col: u32 = 1,
}

fn new_lexer(src: const u8[:]) -> Lexer {
    var l = Lexer {
        src: src,
        cursor: 0,
        line: 1,
        col: 1,
    };
    // Skip UTF-8 byte order mark (BOM) if present (0xEF, 0xBB, 0xBF)
    if l.src.len >= 3 && l.src[0] == 0xEF && l.src[1] == 0xBB && l.src[2] == 0xBF {
        l.cursor = 3;
    }
    return l;
}

inline fn is_eof(l: const Lexer&) -> bool {
    return l.cursor >= l.src.len;
}

inline fn peek_byte(l: const Lexer&, offset: i64 = 0) -> u8 {
    let pos = l.cursor + offset;
    guard pos >= 0 && pos < l.src.len else { return 0; }
    return l.src[pos];
}

inline fn advance_byte(l: Lexer&) -> u8 {
    guard l.cursor < l.src.len else { return 0; }
    let b = l.src[l.cursor];
    l.cursor += 1;
    if b == '\n' {
        l.line += 1;
        l.col = 1;
    } else {
        l.col += 1;
    }
    return b;
}

fn skip_whitespace_and_comments(l: Lexer&) {
    while !is_eof(l) {
        let b = peek_byte(l);
        if b == ' ' || b == '\t' || b == '\r' || b == '\n' {
            advance_byte(l);
        } else if b == '/' && peek_byte(l, 1) == '/' {
            // Line comment: skip to end of line
            advance_byte(l);
            advance_byte(l);
            while !is_eof(l) && peek_byte(l) != '\n' {
                advance_byte(l);
            }
        } else if b == '/' && peek_byte(l, 1) == '*' {
            // Block comment: supports nesting per Goose Spec Section 1
            advance_byte(l);
            advance_byte(l);
            var depth: i64 = 1;
            while !is_eof(l) && depth > 0 {
                let c = peek_byte(l);
                if c == '/' && peek_byte(l, 1) == '*' {
                    advance_byte(l);
                    advance_byte(l);
                    depth += 1;
                } else if c == '*' && peek_byte(l, 1) == '/' {
                    advance_byte(l);
                    advance_byte(l);
                    depth -= 1;
                } else {
                    advance_byte(l);
                }
            }
        } else {
            break;
        }
    }
}

fn is_ident_start(b: u8) -> bool {
    return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_';
}

fn is_ident_part(b: u8) -> bool {
    return is_ident_start(b) || (b >= '0' && b <= '9');
}

fn is_hex_digit(b: u8) -> bool {
    return (b >= '0' && b <= '9') || (b >= 'a' && b <= 'f') || (b >= 'A' && b <= 'F');
}

fn hex_val(b: u8) -> u8 {
    if b >= '0' && b <= '9' { return b - '0'; }
    if b >= 'a' && b <= 'f' { return b - 'a' + 10; }
    if b >= 'A' && b <= 'F' { return b - 'A' + 10; }
    return 0;
}

// Scans an escape sequence inside a string or character literal
fn scan_escape_byte(l: Lexer&) -> u8 {
    guard !is_eof(l) else { return 0; }
    let esc = advance_byte(l);
    if esc == 'n' { return '\n'; }
    if esc == 't' { return '\t'; }
    if esc == 'r' { return '\r'; }
    if esc == '0' { return 0; }
    if esc == '\\' { return '\\'; }
    if esc == '\"' { return '\"'; }
    if esc == '\'' { return '\''; }
    if esc == 'x' {
        // \xNN hex escape
        let h1 = if !is_eof(l) && is_hex_digit(peek_byte(l)) { hex_val(advance_byte(l)) } else { 0 };
        let h2 = if !is_eof(l) && is_hex_digit(peek_byte(l)) { hex_val(advance_byte(l)) } else { 0 };
        return (h1 << 4) | h2;
    }
    return esc;
}

fn next_token(l: Lexer&) -> Token {
    skip_whitespace_and_comments(l);

    if is_eof(l) {
        return Token {
            kind: TokenKind.Eof,
            lexeme: "",
            line: l.line,
            col: l.col,
        };
    }

    let tok_line = l.line;
    let tok_col = l.col;
    let start_pos = l.cursor;
    let b = advance_byte(l);

    // 1. Identifiers and keywords
    if is_ident_start(b) {
        while !is_eof(l) && is_ident_part(peek_byte(l)) {
            advance_byte(l);
        }
        let lexeme = l.src[start_pos..l.cursor];
        let kw = lookup_keyword(lexeme);
        return Token {
            kind: kw,
            lexeme: lexeme,
            line: tok_line,
            col: tok_col,
        };
    }

    // 2. Numeric literals (integer or float)
    if b >= '0' && b <= '9' {
        var is_hex = false;
        if b == '0' && !is_eof(l) && (peek_byte(l) == 'x' || peek_byte(l) == 'X') {
            advance_byte(l); // consume 'x'
            is_hex = true;
            while !is_eof(l) && is_hex_digit(peek_byte(l)) {
                advance_byte(l);
            }
        } else {
            while !is_eof(l) && (peek_byte(l) >= '0' && peek_byte(l) <= '9') {
                advance_byte(l);
            }
        }

        // Float check: a '.' begins fraction only when a digit follows (Spec §1: 1..2 is range)
        var is_float = false;
        let next_c = peek_byte(l, 1);
        let valid_frac = if is_hex { is_hex_digit(next_c) } else { next_c >= '0' && next_c <= '9' };
        if !is_eof(l) && peek_byte(l) == '.' && valid_frac && next_c != '.' {
            is_float = true;
            advance_byte(l); // consume '.'
            while !is_eof(l) && (if is_hex { is_hex_digit(peek_byte(l)) } else { peek_byte(l) >= '0' && peek_byte(l) <= '9' }) {
                advance_byte(l);
            }
        }

        // Exponent check: 'e'/'E' for decimal or 'p'/'P' for hex float
        if !is_eof(l) {
            let exp_c = peek_byte(l);
            if (!is_hex && (exp_c == 'e' || exp_c == 'E')) || (is_hex && (exp_c == 'p' || exp_c == 'P')) {
                is_float = true;
                advance_byte(l); // consume exp char
                if !is_eof(l) && (peek_byte(l) == '+' || peek_byte(l) == '-') {
                    advance_byte(l);
                }
                while !is_eof(l) && (peek_byte(l) >= '0' && peek_byte(l) <= '9') {
                    advance_byte(l);
                }
            }
        }

        let lexeme = l.src[start_pos..l.cursor];
        if is_float {
            let f_val, _ = parse_flt(lexeme);
            return Token {
                kind: TokenKind.FloatLit,
                lexeme: lexeme,
                line: tok_line,
                col: tok_col,
                float_val: f_val,
            };
        } else {
            if is_hex {
                let u_val, _ = core::parse_u64_hex(lexeme);
                let is_u64 = u_val > 9223372036854775807;
                return Token {
                    kind: TokenKind.IntLit,
                    lexeme: lexeme,
                    line: tok_line,
                    col: tok_col,
                    int_val: u_val as! i64,
                    uint_val: u_val,
                    is_u64_lit: is_u64,
                };
            } else {
                let u_val, _ = core::parse_u64_dec(lexeme);
                let is_u64 = u_val > 9223372036854775807;
                return Token {
                    kind: TokenKind.IntLit,
                    lexeme: lexeme,
                    line: tok_line,
                    col: tok_col,
                    int_val: u_val as! i64,
                    uint_val: u_val,
                    is_u64_lit: is_u64,
                };
            }
        }
    }

    // 3. Character literal 'c'
    if b == '\'' {
        var char_val: u8 = 0;
        if !is_eof(l) {
            let cb = peek_byte(l);
            if cb == '\\' {
                advance_byte(l);
                char_val = scan_escape_byte(l);
            } else {
                char_val = advance_byte(l);
            }
        }
        if !is_eof(l) && peek_byte(l) == '\'' {
            advance_byte(l); // consume closing '\''
        }
        let lexeme = l.src[start_pos..l.cursor];
        return Token {
            kind: TokenKind.CharLit,
            lexeme: lexeme,
            line: tok_line,
            col: tok_col,
            int_val: char_val,
            uint_val: char_val,
        };
    }

    // 4. String literal (raw """...""" or regular "...")
    if b == '\"' {
        if !is_eof(l) && peek_byte(l) == '\"' && peek_byte(l, 1) == '\"' {
            // Raw string """..."""
            advance_byte(l);
            advance_byte(l);
            while !is_eof(l) {
                if peek_byte(l) == '\"' && peek_byte(l, 1) == '\"' && peek_byte(l, 2) == '\"' {
                    advance_byte(l);
                    advance_byte(l);
                    advance_byte(l);
                    break;
                }
                advance_byte(l);
            }
            let lexeme = l.src[start_pos..l.cursor];
            return Token {
                kind: TokenKind.StringLit,
                lexeme: lexeme,
                line: tok_line,
                col: tok_col,
            };
        } else {
            // Standard "..." string
            while !is_eof(l) {
                let sb = advance_byte(l);
                if sb == '\"' {
                    break;
                }
                if sb == '\\' && !is_eof(l) {
                    advance_byte(l); // skip escaped character
                }
            }
            let lexeme = l.src[start_pos..l.cursor];
            return Token {
                kind: TokenKind.StringLit,
                lexeme: lexeme,
                line: tok_line,
                col: tok_col,
            };
        }
    }

    // 5. Delimiters and operators
    if b == '(' { return Token { kind: TokenKind.LParen, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == ')' { return Token { kind: TokenKind.RParen, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == '{' { return Token { kind: TokenKind.LBrace, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == '}' { return Token { kind: TokenKind.RBrace, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == '[' { return Token { kind: TokenKind.LBracket, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == ']' { return Token { kind: TokenKind.RBracket, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == ',' { return Token { kind: TokenKind.Comma, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == ';' { return Token { kind: TokenKind.Semi, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == '?' { return Token { kind: TokenKind.Question, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }
    if b == '~' { return Token { kind: TokenKind.Tilde, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col }; }

    // Multi-char operators
    if b == ':' {
        if !is_eof(l) && peek_byte(l) == ':' {
            advance_byte(l);
            return Token { kind: TokenKind.ColonColon, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Colon, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '.' {
        if !is_eof(l) && peek_byte(l) == '.' {
            advance_byte(l);
            return Token { kind: TokenKind.DotDot, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            if !is_eof(l) && peek_byte(l) == '=' {
                advance_byte(l);
                return Token { kind: TokenKind.DotEqEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
            }
            return Token { kind: TokenKind.DotEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '!' && peek_byte(l, 1) == '=' {
            advance_byte(l);
            advance_byte(l);
            return Token { kind: TokenKind.DotBangEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Dot, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '-' {
        if !is_eof(l) && peek_byte(l) == '>' {
            advance_byte(l);
            return Token { kind: TokenKind.Arrow, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '-' {
            advance_byte(l);
            return Token { kind: TokenKind.MinusMinus, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.MinusEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Minus, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '+' {
        if !is_eof(l) && peek_byte(l) == '+' {
            advance_byte(l);
            return Token { kind: TokenKind.PlusPlus, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.PlusEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Plus, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '=' {
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.EqEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '>' {
            advance_byte(l);
            return Token { kind: TokenKind.FatArrow, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Eq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '!' {
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.BangEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Bang, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '<' {
        if !is_eof(l) && peek_byte(l) == '<' {
            advance_byte(l);
            if !is_eof(l) && peek_byte(l) == '=' {
                advance_byte(l);
                return Token { kind: TokenKind.ShlEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
            }
            return Token { kind: TokenKind.Shl, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.Le, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Lt, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '>' {
        if !is_eof(l) && peek_byte(l) == '>' {
            advance_byte(l);
            if !is_eof(l) && peek_byte(l) == '=' {
                advance_byte(l);
                return Token { kind: TokenKind.ShrEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
            }
            return Token { kind: TokenKind.Shr, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.Ge, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Gt, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '&' {
        if !is_eof(l) && peek_byte(l) == '&' {
            advance_byte(l);
            return Token { kind: TokenKind.AmpAmp, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.AmpEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Amp, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '|' {
        if !is_eof(l) && peek_byte(l) == '|' {
            advance_byte(l);
            return Token { kind: TokenKind.PipePipe, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.PipeEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Pipe, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '^' {
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.CaretEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Caret, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '*' {
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.StarEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Star, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '/' {
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.SlashEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Slash, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    if b == '%' {
        if !is_eof(l) && peek_byte(l) == '=' {
            advance_byte(l);
            return Token { kind: TokenKind.PercentEq, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
        }
        return Token { kind: TokenKind.Percent, lexeme: l.src[start_pos..l.cursor], line: tok_line, col: tok_col };
    }

    return Token {
        kind: TokenKind.Invalid,
        lexeme: l.src[start_pos..l.cursor],
        line: tok_line,
        col: tok_col,
    };
}
