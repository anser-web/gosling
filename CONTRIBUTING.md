# Contributing to gosling

This document covers architectural invariants, repository layout, and testing workflows for `gosling`.

## Architectural invariants

`gosling` is a zero-allocation WebAssembly virtual machine written in [Goose](https://github.com/Lemon4ksan/goose). Contributions must follow these invariants:

1. Do not use dynamic heap allocations (`[>..]`) on parsing, decoding, or execution hot paths. Use stack-allocated bounded arrays (`u8[..N]`, `Val[2048]`, `CallFrame[256]`) with compile-time capacities, and parse bytecode from borrowed byte slices (`const u8[:]`).
2. Return error status enums (`WasmError`) or execution trap codes (`TrapCode`) on invalid bytecode or runtime faults. Never panic on untrusted WebAssembly binaries. Parsers must reject overlong LEB128 encodings, malformed section headers, and out-of-bounds jumps.
3. Write mutating APIs as free functions that take the target struct by reference as the first parameter (`fn store_u32_le(mem: Memory&, addr: u32, val: u32) -> TrapCode`) so callers can chain methods with Uniform Function Call Syntax (UFCS).
4. Mark recursive functions with `recursive fn` (Goose §7.8).
5. Declare platform externs using the trailing symbol syntax: `extern fn name(...) = "symbol";` (Goose §7.10).

## Prerequisites

- Goose compiler `v2026.3+` on `PATH`.
- GCC 14+ (MinGW-w64 on Windows, native GCC on Linux) or Clang 18+.
- Python 3.10+ for `tools/test_runner.py` and `tools/licensing.py`.
- `just` (optional) for running recipes from `Justfile`.

## Repository layout

```text
gosling/
├── core/             # Foundational utilities (bytes, math, time, IO, test runner)
├── docs/             # Architecture and design documentation
├── examples/         # Sample programs (factorial, WASI hello world)
├── scripts/          # PowerShell and batch scripts for testing and license checks
├── shim/             # C11 platform shims and SIMD acceleration
├── tests/            # Verification test suites
├── tools/            # Python test runner, licensing tool, and compiler wrappers
└── wasm/             # WebAssembly types, opcodes, memory, table, stacks, module, and interpreter
```

## Development and testing workflow

### 1. Parallel typechecking

Run the type checker across the core library, gosling namespace, and test suites:

```powershell
powershell -ExecutionPolicy Bypass -File .\scripts\test_all.ps1 -CheckOnly
```

### 2. Running test suites

Execute all verification test suites:

```powershell
powershell -ExecutionPolicy Bypass -File .\scripts\test_all.ps1
```

### 3. Formatting code

Format all `.goose` files before committing:

```bash
goose format .
goose format --check .
```

### 4. License compliance

Verify that all source files include Apache-2.0 SPDX identifiers:

```bash
python tools/licensing.py --check
```
