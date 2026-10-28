// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// gosling - Zero-Allocation WebAssembly Systems Runtime for Goose.
// Implements W3C WebAssembly 1.0/2.0 Core Specification and WASI Preview 1.
namespace gosling;

import std;

// ---- core systems library --------------------------------------------------

import core from ".";

// ---- wasm subsystems -------------------------------------------------------

import wasm.types;
import wasm.leb128;
import wasm.opcodes;
import wasm.memory;
import wasm.table;
import wasm.stack;
import wasm.module;
import wasm.wasi;
import wasm.interp;
import wasm.instance;
import wasm.jit_x64;

// ---- compiler subsystems ---------------------------------------------------

import compiler.tokens;
import compiler.ast;
import compiler.lexer;
import compiler.parser;
import compiler.sema;
import compiler.codegen;
import compiler.emitter;
import compiler.repl;
