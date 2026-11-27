# gosling

[![Goose
Language](https://img.shields.io/badge/lang-goose-blue.svg?style=flat-square)](https://github.com/Lemon4ksan/goose)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey.svg?style=flat-square)](LICENSE)
[![Standards](https://img.shields.io/badge/spec-W3C%20WebAssembly%201.0%20%7C%202.0-brightgreen.svg?style=flat-square)](#overview)

Sandboxed WebAssembly (Wasm) runtime and WASI Preview 1 host written in Goose.

Project status: Alpha. Expect breaking changes.

## Overview

`gosling` is a WebAssembly 1.0 and 2.0 binary decoder, bytecode validator,
stackless interpreter, and WASI Preview 1 host written in
[Goose](https://github.com/Lemon4ksan/goose). It runs untrusted Wasm modules
without a heap allocator, garbage collector, or runtime RWX JIT pages. Modules
and instances live in Goose `root struct` data-stack arenas bounded by explicit
`SandboxLimits`.

## Subsystems

| Subsystem | Responsibilities |
| --- | --- |
| Core types and limits (`wasm/types.goose`) | Value types (`ValType`), tagged values (`Val`), compact `FuncType` spans, `JumpEntry`, `SandboxLimits`, `TrapCode`, and `WasmError`. |
| LEB128 codec (`wasm/leb128.goose`) | Signed and unsigned 32-bit and 64-bit LEB128 encoders and decoders with overlong and sign-bit rejection. |
| Binary decoder (`wasm/module.goose`) | Validates `\0asm` header, strict section ordering (sections 1 to 12 including Wasm 2.0 `DataCount`), UTF-8 names, unique exports, and active/passive/declarative segments into `root struct Module`. |
| Bytecode validator (`wasm/validate.goose`) | Single-pass validator that checks opcodes, immediates, alignments, indices, global mutability, and block balance, and builds a sorted `jump_table`. |
| Linear memory (`wasm/memory.goose`) | Page-bounded linear memory (`64 KiB` pages, default cap 256 pages = 16 MiB, up to 4 GiB) with 64-bit effective address checks and bulk memory ops. |
| Function table (`wasm/table.goose`) | Bounds-checked `funcref` and `externref` table storage with `table.get`, `table.set`, `table.grow`, `table.init`, `table.copy`, and `table.fill`. |
| Execution stacks (`wasm/stack.goose`) | Limit-bounded `ValueStack`, `ControlStack`, `CallStack`, and `LocalStorage` arenas. |
| Interpreter (`wasm/interp.goose`) | Stackless interpreter with fuel metering (`TrapCode.OutOfFuel`), `O(log K)` precomputed jump targets, truncated-toward-zero signed division/remainder, full `f32`/`f64` IEEE-754 ops, multi-value blocks, references, bulk memory/table ops, and 128-bit SIMD. |
| Instance lifecycle (`wasm/instance.goose`) | Instantiates an immutable `Module` into a mutable `Instance`, initializes active segments once, runs `start`, and dispatches typed exports via `gosling::call`. |
| WASI Preview 1 (`wasm/wasi.goose`) | Sandboxed `fd_read`, `fd_write`, `fd_fdstat_get`, `fd_close`, `fd_seek`, `clock_time_get`, OS CSPRNG `random_get` (plus optional deterministic WyRand mode), `args_*`, `environ_*`, and `proc_exit`. Unimplemented socket and poll calls return `NOSYS`. |
| Minimal core (`core.goose`) | UTF-8 validation (`core/bytes/utf8.goose`), endian/bit-rotation codecs and WyRand (`core/math/*`), and wall/monotonic clocks (`core/time/clock.goose`). |
| C11 platform shim (`shim/simd.c`) | Bounds-checked memory helpers, exact IEEE-754 float ops, trapping and saturating float-to-int conversions, and OS CSPRNG (`BCryptGenRandom`, `arc4random_buf`, `getrandom`). |

## Quick start

### 1. Call an exported function

```goose
import std;
import gosling from "..";

fn main() {
    let wasm_bytes: const u8[:] = "...";

    var mod = gosling::Module { .. };
    let parse_err = gosling::parse_module(mod, wasm_bytes);
    guard parse_err == gosling::WasmError.Ok else {
        print("Parse error: ", gosling::wasm_error_name(parse_err), "\n");
        return;
    }

    var inst = gosling::Instance { .. };
    let inst_err = gosling::instantiate(inst, mod);
    guard inst_err == gosling::TrapCode.None else {
        print("Instantiate error: ", gosling::trap_code_name(inst_err), "\n");
        return;
    }

    let args: gosling::Val[1] = [gosling::val_i32(10)];
    let results, call_err = gosling::call(inst, mod, "factorial", args[..]);
    guard call_err == gosling::TrapCode.None else {
        print("Trap: ", gosling::trap_code_name(call_err), "\n");
        return;
    }

    print("10! = ", gosling::as_i32(results[0]), "\n");
}
```

### 2. Run a WASI Preview 1 module

```goose
import std;
import gosling from "..";

fn main() {
    let wasm_bytes: const u8[:] = "...";

    var mod = gosling::Module { .. };
    guard gosling::parse_module(mod, wasm_bytes) == gosling::WasmError.Ok else { return; }

    var inst = gosling::Instance { .. };
    let _ = gosling::wasi_add_arg(inst.wasi, "guest");
    let _ = gosling::wasi_add_env(inst.wasi, "MODE=sandbox");
    guard gosling::instantiate(inst, mod) == gosling::TrapCode.None else { return; }

    let empty_args: gosling::Val[..1] = [];
    let _, err = gosling::call(inst, mod, "_start", empty_args[..]);
    guard err == gosling::TrapCode.None else {
        print("WASI trap: ", gosling::trap_code_name(err), "\n");
        return;
    }

    print(gosling::captured_stdout(inst));
}
```

## Running tests

Tests import `github.com/Lemon4ksan/goose-lit@v0.1.0` and run with `goose-lit`
or `just`:

```bash
# Typecheck core, gosling, examples, and all tests
goose-lit check .

# Build and run all test suites
goose-lit tests

# Run a single test suite
goose-lit tests/sandbox_spec_test.goose

# Check formatting, licensing, and C shim compilation
just fmt-check
just license-check
just shims
```

## License

Apache-2.0. Copyright (c) 2026 Lemon4ksan.
