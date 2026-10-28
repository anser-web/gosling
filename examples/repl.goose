// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// examples/repl.goose - Standalone Interactive REPL for the Goose Programming Language.
// Powered by Gosling's in-memory Wasm compiler, 128-bit SIMD VM, and x86_64 JIT engine.
import std;
import core from "..";
import gosling from "..";

fn main() {
    var s = gosling::new_repl_session();
    gosling::run_repl(s);
}
