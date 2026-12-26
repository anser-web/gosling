// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// gosling - Sandboxed WebAssembly Runtime for Goose.
// Implements W3C WebAssembly 1.0/2.0/3.0 Core Specification and WASI Preview 1.
namespace gosling;

import std;

// ---- internal core primitives ----------------------------------------------

import core.bytes;
import core.math;
import core.time;

// ---- wasm subsystems -------------------------------------------------------

import wasm.types;
import wasm.leb128;
import wasm.opcodes;
import wasm.ir;
import wasm.memory;
import wasm.table;
import wasm.stack;
import wasm.module;
import wasm.decode;
import wasm.ir_builder;
import wasm.compile_ctrl;
import wasm.compile_numeric;
import wasm.compile_simd;
import wasm.compile_atomics;
import wasm.compile_ops;
import wasm.validate;
import wasm.wasi;
import wasm.state;
import wasm.vfs;
import wasm.simd_exec;
import wasm.interp_cold;
import wasm.atomics;
import wasm.interp;
import wasm.exec;
import wasm.scalar_ops;
import wasm.instance;
import wasm.host;
import wasm.snapshot;
import wasm.jit_x64;
import wasm.jit_regcache;
import wasm.jit_emit;
import wasm.jit_loop;
import wasm.jit_branch;
import wasm.jit_ops;
import wasm.jit_simd;
import wasm.jit;
import wasm.streaming;
import wasm.linker;
