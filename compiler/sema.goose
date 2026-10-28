// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Semantic analysis, symbol resolution, and local index layout.
// Conforms to Goose Language Specification v4 Section 2, 3, 4 & 7.
namespace gosling;

import std;
import wasm.types;
import compiler.tokens;
import compiler.ast;

struct Symbol {
    name: u8[..64] = [],
    typ: GooseType = GooseType.I64,
    is_mut: bool = false,
    local_idx: u32 = 0,
    is_param: bool = false,
    is_global: bool = false,
    global_idx: u32 = 0,
}

struct Scope {
    symbols: Symbol[..64] = [],
    parent: i32 = -1,
}

struct SymbolTable {
    scopes: Scope[..32] = [],
    curr_scope: i32 = 0,
    next_local_idx: u32 = 0,
    local_types: GooseType[..64] = [],
}

fn new_symbol_table() -> SymbolTable {
    var st = SymbolTable {
        scopes: [],
        curr_scope: 0,
        next_local_idx: 0,
        local_types: [],
    };
    st.scopes.push(Scope { symbols: [], parent: -1 });
    return st;
}

fn enter_scope(st: SymbolTable&) {
    let p = st.curr_scope;
    guard st.scopes.len < st.scopes.cap else { return; }
    st.scopes.push(Scope { symbols: [], parent: p });
    st.curr_scope = (st.scopes.len - 1) as! i32;
}

fn exit_scope(st: SymbolTable&) {
    if st.curr_scope > 0 {
        let p = st.scopes[st.curr_scope].parent;
        st.curr_scope = p;
    }
}

fn add_param(st: SymbolTable&, name: const u8[:], typ: GooseType) -> u32 {
    let idx = st.next_local_idx;
    st.next_local_idx += 1;

    var s_name: u8[..64] = [];
    for b in name { if s_name.len < s_name.cap { s_name.push(b); } }

    var sym = Symbol {
        name: s_name,
        typ: typ,
        is_mut: false,
        local_idx: idx,
        is_param: true,
        is_global: false,
        global_idx: 0,
    };
    if st.scopes[st.curr_scope].symbols.len < st.scopes[st.curr_scope].symbols.cap {
        st.scopes[st.curr_scope].symbols.push(sym);
    }
    return idx;
}

fn add_local(st: SymbolTable&, name: const u8[:], typ: GooseType, is_mut: bool) -> u32 {
    let idx = st.next_local_idx;
    st.next_local_idx += 1;

    if st.local_types.len < st.local_types.cap {
        st.local_types.push(typ);
    }

    var s_name: u8[..64] = [];
    for b in name { if s_name.len < s_name.cap { s_name.push(b); } }

    var sym = Symbol {
        name: s_name,
        typ: typ,
        is_mut: is_mut,
        local_idx: idx,
        is_param: false,
        is_global: false,
        global_idx: 0,
    };
    if st.scopes[st.curr_scope].symbols.len < st.scopes[st.curr_scope].symbols.cap {
        st.scopes[st.curr_scope].symbols.push(sym);
    }
    return idx;
}

fn add_global(st: SymbolTable&, name: const u8[:], typ: GooseType, is_mut: bool, g_idx: u32) -> u32 {
    var s_name: u8[..64] = [];
    for b in name { if s_name.len < s_name.cap { s_name.push(b); } }

    var sym = Symbol {
        name: s_name,
        typ: typ,
        is_mut: is_mut,
        local_idx: 0,
        is_param: false,
        is_global: true,
        global_idx: g_idx,
    };
    if st.scopes[0].symbols.len < st.scopes[0].symbols.cap {
        st.scopes[0].symbols.push(sym);
    }
    return g_idx;
}

fn lookup_symbol(st: const SymbolTable&, name: const u8[:]) -> Symbol, bool {
    var scope_idx = st.curr_scope;
    while scope_idx >= 0 && scope_idx < st.scopes.len {
        let scope = st.scopes[scope_idx];
        for i in scope.symbols.len {
            let sym = scope.symbols[i];
            if sym.name[..] == name {
                return sym, true;
            }
        }
        scope_idx = scope.parent;
    }
    return Symbol { .. }, false;
}
