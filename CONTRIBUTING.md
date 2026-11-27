# Contributing to gosling

This document covers architectural invariants, repository layout, and testing
workflows for `gosling`.

## Architectural invariants

`gosling` is a sandboxed WebAssembly runtime written in
[Goose](https://github.com/Lemon4ksan/goose). Contributions must preserve these
invariants:

1. Keep module and instance arenas inside `root struct` owners (`Module` and
   `Instance`) bounded by `SandboxLimits`. Never allocate dynamic arrays
   (`u8[>..]`) inside hot interpreter dispatch loops.
2. Return `WasmError` or `TrapCode` on malformed binaries or runtime traps.
   Never panic on untrusted WebAssembly input.
3. Compute all linear memory effective addresses in 64-bit unsigned arithmetic
   (`(base as u64) + offset`) so 32-bit wraparound cannot bypass bounds checks.
4. Keep `Module` immutable after `parse_module`. Store all mutable runtime state
   (including `data.drop` and `elem.drop` flags) on `Instance`.
5. Write mutating APIs as free functions that take the target struct by
   reference as the first parameter
   (`fn store_u32_le(mem: Memory&, addr: u64, val: u32) -> TrapCode`) so callers
   can use Uniform Function Call Syntax (UFCS).
6. Declare C externs using trailing symbol syntax:
   `extern fn name(...) -> ret = "symbol";` (Goose §7.10).

## Prerequisites

- Goose compiler `v2026.3+` (with `root struct` and statement `defer` support)
  on `PATH`.
- `goose-lit` on `PATH` for parallel typechecking and test execution.
- GCC 14+ (MinGW-w64 on Windows, native GCC on Linux) or Clang 18+.
- Python 3.10+ for `tools/licensing.py` and `tools/test_runner.py`.
- `just` (optional) for running recipes from `Justfile`.

## Repository layout

```text
gosling/
├── core/             # Minimal shared utilities (UTF-8, bitwise/endian, WyRand, clocks)
├── docs/             # Architecture and design notes
├── examples/         # Sample programs (factorial, WASI hello world)
├── shim/             # C11 platform shim (memory ops, IEEE-754 floats, OS CSPRNG)
├── tests/            # goose-lit verification test suites
├── tools/            # Python licensing tool, fallback runner, and compiler wrappers
└── wasm/             # WebAssembly decoder, validator, memory, table, stacks, WASI, interpreter
```

## Development and testing workflow

### 1. Parallel typechecking

Check `core`, `gosling`, examples, and all test suites:

```bash
goose-lit check .
```

### 2. Running test suites

Build and run all verification suites:

```bash
goose-lit tests
```

Run a single suite:

```bash
goose-lit tests/sandbox_spec_test.goose
```

### 3. Formatting code

Format all `.goose` files before committing:

```bash
just fmt
just fmt-check
```

### 4. C shim and license checks

Verify strict C11 compilation and Apache-2.0 SPDX headers:

```bash
just shims
python tools/licensing.py --check
ruff check tools/
```
