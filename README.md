# gosling

[![Goose Language](https://img.shields.io/badge/lang-goose-blue.svg?style=flat-square)](https://github.com/Lemon4ksan/goose)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey.svg?style=flat-square)](LICENSE)
[![Standards](https://img.shields.io/badge/spec-W3C%20WebAssembly%201.0%20%7C%202.0-brightgreen.svg?style=flat-square)](#overview)

Zero-allocation WebAssembly (Wasm) virtual machine and WASI runtime for Goose

Current project status: Feature-Complete Alpha. Expect breaking changes.

## Overview

`gosling` is a zero-allocation WebAssembly virtual machine, binary module decoder, and WASI Preview 1 runtime written in [Goose](https://github.com/Lemon4ksan/goose). It executes W3C WebAssembly bytecode without runtime garbage collection. The interpreter uses bounded inline buffers, fixed-capacity value and control stacks, and deterministic state machines.

## Subsystems

| Subsystem | Standards and capabilities |
| :--- | :--- |
| Binary module decoder (`wasm/module.goose`) | Validates `\0asm` magic and version 1. Ingests all 11 standard W3C sections (type, import, func, table, memory, global, export, start, element, code, data). Zero-allocation bounded arrays. |
| LEB128 codec (`wasm/leb128.goose`) | Little-Endian Base 128 integer codecs for 32-bit and 64-bit signed and unsigned integers (RFC / W3C Core Spec §5.2.2). Overlong and overflow protection. |
| Linear memory (`wasm/memory.goose`) | Fixed 64 KB page allocator with upper page limits, bounds-checked loads and stores (`u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64`, `i64`, `f32`, `f64`), and bulk memory operations (`memory.copy`, `memory.fill`, `memory.init`). |
| Function table (`wasm/table.goose`) | `funcref` table storage with dynamic bounds checking, `table.grow`, `table.get`, `table.set`, and `table.init` bulk element segment initialization. |
| Value and control stacks (`wasm/stack.goose`) | 2048-slot value stack (`Val[2048]`), 256-slot call stack (`CallFrame[256]`), 256-slot control stack (`ControlFrame[256]`), and 512-slot local variable storage pool (`Val[512]`). |
| Bytecode interpreter (`wasm/interp.goose`) | Instruction evaluation loop for arithmetic, bitwise (`clz`, `ctz`, `popcnt`, `rotl`, `rotr`), comparisons, structured control flow (`block`, `loop`, `if`, `br`, `br_if`, `br_table`), function calls, and indirect dispatch. |
| Module instance (`wasm/instance.goose`) | Segment initialization, memory data placement, table element binding, start function execution, and typed export invocation (`gosling::call`). |
| WASI Preview 1 (`wasm/wasi.goose`) | Host system call implementations for `fd_write` (scattered `iovec` stdout and stderr), `proc_exit`, `clock_time_get` (monotonic and realtime clocks), `random_get`, `environ_sizes_get`, and `args_sizes_get`. |
| Core library (`core.goose`) | Zero-allocation byte search, ASCII case folding, integer formatting, monotonic time, and unified test assertion runner. |
| Platform shims (`shim/simd.c`) | C11 SIMD byte scanners, integer serializers, and IEEE 754 float bitcast primitives. |

## Quick start

### 1. Factorial module invocation

```goose
import std;
import core from "..";
import gosling from "..";

fn main() {
    // Handcrafted or loaded WebAssembly binary bytecode
    let wasm_bytes: const u8[:] = "...";

    let mod, parse_err = gosling::parse_module(wasm_bytes);
    guard parse_err == gosling::WasmError.Ok else {
        print("Failed to parse WebAssembly binary.\n");
        return;
    }

    var inst, inst_err = gosling::instantiate(mod);
    guard inst_err == gosling::TrapCode.None else {
        print("Failed to instantiate module.\n");
        return;
    }

    // Call exported "factorial(10) -> i32"
    let args: gosling::Val[1] = [gosling::val_i32(10)];
    let results, call_err = gosling::call(inst, "factorial", args[..]);
    guard call_err == gosling::TrapCode.None else {
        print("Execution trapped!\n");
        return;
    }

    print("10! = ", gosling::as_i32(results[0]), "\n");
}
```

### 2. WASI Preview 1 host execution

```goose
import std;
import gosling from "..";

fn main() {
    let wasm_bytes: const u8[:] = "...";

    let mod, _ = gosling::parse_module(wasm_bytes);
    var inst, _ = gosling::instantiate(mod);

    // Invoke _start() with WASI host bindings
    let empty_args: gosling::Val[..1] = [];
    let _, err = gosling::call(inst, "_start", empty_args[..]);
    guard err == gosling::TrapCode.None else {
        print("WASI execution trapped!\n");
        return;
    }
}
```

## Running tests

Run the verification test suite:

```powershell
# Typecheck only
powershell -ExecutionPolicy Bypass -File .\scripts\test_all.ps1 -CheckOnly

# Compile and run all suites
powershell -ExecutionPolicy Bypass -File .\scripts\test_all.ps1
```

Run specific verification suites:

```powershell
powershell -ExecutionPolicy Bypass -File .\scripts\test_all.ps1 -Pattern "interp_test.goose"
powershell -ExecutionPolicy Bypass -File .\scripts\test_all.ps1 -Pattern "module_test.goose"
```

## License

Apache-2.0. Copyright (c) 2026 Lemon4ksan.
