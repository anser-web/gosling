# gosling

[![Goose
Language](https://img.shields.io/badge/lang-goose-blue.svg?style=flat-square)](https://github.com/Lemon4ksan/goose)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey.svg?style=flat-square)](LICENSE)
[![Standards](https://img.shields.io/badge/spec-W3C%20Wasm%201.0%20%7C%202.0%20%7C%203.0%20(zero--GC)-brightgreen.svg?style=flat-square)](#conformance-and-platform-support)

Sandboxed WebAssembly (Wasm) runtime, multi-module linker, x86-64 baseline JIT,
and Sans-IO WASI Preview 1 host written in Goose.

Project status: Alpha. Expect breaking changes.

## Overview

`gosling` is a WebAssembly 1.0, 2.0, and 3.0 (zero-GC proposals) binary decoder,
strict W3C Section 3 type-checking validator, multi-module `Linker`, 8-byte
register-IR interpreter, strict W^X x86-64 baseline JIT, and Sans-IO / WASI
Preview 1 host written in [Goose](https://github.com/Lemon4ksan/goose). It runs
untrusted Wasm modules without a heap allocator, garbage collector, global
signal handlers (`SIGSEGV`/`longjmp`), or RWX pages. Modules, linkers, and
instances live in caller-owned Goose `root struct` data-stack arenas bounded by
explicit `SandboxLimits`.

See [docs/api.md](docs/api.md) for the public embedder API reference,
[ARCHITECTURE.md](ARCHITECTURE.md) for the internal pipeline and JIT design, and
[SECURITY.md](SECURITY.md) for the security boundary and baseline JIT threat
model.

## Conformance and platform support

- **W3C WebAssembly 1.0 & 2.0 Core Specification**: **217/217 binary suites
  passed, 71,717/71,717 assertions passed, 0 failed, `parity_diffs=0`** across
  both the register-IR interpreter and x86-64 baseline JIT (the 4 skipped suites
  out of 221 are pure WAT text-lexer tests: `v1`/`v2` `comments` and `token`).
  Covers all 58 `simd_*.wast` suites (all 236 Fixed-Width 128-bit SIMD opcodes)
  and all 15 multi-module linking and named-module suites.
- **Wasm 3.0 zero-GC proposals** (verified in `tests/wasm23_features_test.goose`
  and `tests/wasm3_proposals_test.goose` across both interpreter and JIT):
  - Tail Calls (`return_call`, `return_call_indirect`)
  - Multi-Memory (bit-6 `0x40` memarg, up to 16 memories, cross-memory
    `memory.copy`)
  - Wide Arithmetic (`i64.add128`, `i64.sub128`, `i64.mul_wide_s/u`)
  - Extended Constant Expressions (`i32/i64` `add`/`sub`/`mul` + runtime
    `global.get`)
  - Relaxed SIMD (all 20 opcodes `0xFD 0x100..0x113`)
  - Memory64 (`limits` `0x04`/`0x05`, 64-bit addressing, `memory.size`/`grow`/
    `fill`/`copy`/`init`, SIMD loads/stores, overflow-checked `base + offset`)
  - Exception Handling (`try_table`, `throw`, `throw_ref`, `exnref`, Section 13
    `Tag`, cross-frame unwinding, cross-module `Linker` tag catch)
  - Typed Function References (`call_ref`, `return_call_ref`, `ref.as_non_null`,
    `br_on_null`, `br_on_non_null`, `(ref [null] $t)`)
  - **Non-goal**: WasmGC (`struct`/`array`/`i31` managed heap objects) is
    intentionally out of scope for a zero-GC runtime.
- **CPU / OS support**:
  - **Windows x86-64 (Win64 ABI)** and **Linux x86-64 (System V AMD64 ABI)**:
    both verified on the full 217-suite W3C testsuite (`71,717/71,717`
    assertions, `parity_diffs=0`) and all native JIT/Linker/Wasm 3.0 tests.
  - **ARM64 and other architectures**: `gosling_jit_is_supported()` returns `0`
    and execution falls back transparently to the register-IR interpreter.

## Subsystems

| Subsystem | Responsibilities |
| --- | --- |
| Core types and limits (`wasm/types.goose`) | Value types (`ValType` including `V128` and `ExnRef`), tagged values (`Val`), compact `FuncType` spans, 32-bit/64-bit `Limits`, `SandboxLimits`, `TrapCode`, and `WasmError`. |
| LEB128 codec (`wasm/leb128.goose`) | Signed and unsigned 32-bit and 64-bit LEB128 encoders and decoders with overlong and sign-bit rejection. |
| Binary decoder (`wasm/module.goose`, `wasm/decode.goose`) | Validates `\0asm` header, strict section ordering (sections 1 to 13 including `DataCount` and `Tag`), UTF-8 names, zero-copy exports, extended constant expressions, Memory64 limits, and segment metadata into `root struct Module`. |
| Validator and IR compiler (`wasm/validate.goose`, `wasm/ir_builder.goose`, `wasm/compile_ctrl.goose`, `wasm/compile_numeric.goose`, `wasm/compile_ops.goose`, `wasm/compile_simd.goose`) | Single-pass W3C Section 3 type-checking validator (including polymorphic unreachable stacks) lowering bytecode into 8-byte register IR (`wasm/ir.goose`) with branch fusion, zero-cost `try_table` handler tables, tail calls, typed funcrefs, multi-memory, Memory64, all 256 SIMD + Relaxed SIMD ops, wide arithmetic, and extended-frame (>192 locals) support. |
| Multi-memory & tables (`wasm/memory.goose`, `wasm/table.goose`, `wasm/state.goose`) | Up to 16 page-bounded linear memories (`mem0..mem3` inline + 12 `ext_mems`, Memory64 overflow-checked addressing, `memory.copy/fill/init`), up to 256 reference tables (`tbl0..tbl3` inline + 252 `ext_tbls`), runtime `ExnObject` storage, and a generational host `ExternRefTable`. |
| Multi-module linker (`wasm/linker.goose`) | Caller-owned `Linker` merging validated modules over `(Module, Instance, JitModule)` with zero-copy shared memories, tables, mutable globals, exception tags, and direct cross-module calls in both interpreter and JIT. |
| Sans-IO register VM (`wasm/interp.goose`, `wasm/exec.goose`, `wasm/interp_cold.goose`, `wasm/simd_exec.goose`) | Hot 8-byte register-IR loop plus resumable `ExecState` / `step()` API yielding `HostCall`, `OutOfFuel`, and `MemoryGrow` events, supporting custom imports, cooperative fuel slicing, cross-frame exception unwinding, and re-entrant `Wasm -> Host -> Wasm` calls. |
| Baseline x86-64 JIT (`wasm/jit_x64.goose`, `wasm/jit_regcache.goose`, `wasm/jit_loop.goose`, `wasm/jit_emit.goose`, `wasm/jit_ops.goose`, `wasm/jit_branch.goose`, `wasm/jit.goose`, `shim/jit.c`) | Opt-in strict W^X (`RW -> RX`) x86-64 SSE2/SSE4.1/POPCNT/AVX compiler (Win64 and Linux SysV ABI) with runtime CPUID detection, non-destructive 3-operand VEX scalar FP, native `sqrt`/`abs`/`neg`/`round`/`copysign`/`popcnt`, sentinel branch-free RSB `call`/`ret`, 6-GPR + 8-XMM register caching, inner-loop promotion, and preheader bounds hoisting (`jit_compile_module`, `jit_step`, `jit_call`) with bit-exact interpreter parity. |
| Host embedding & snapshots (`wasm/host.goose`, `wasm/snapshot.goose`, `wasm/instance.goose`) | Pre-resolved O(1) `HostRouter` / `HostBindingTable` dispatch, `checkfree` guest memory helpers, and O(1)-amortized `InstanceSnapshot` (`snapshot_instance`, `restore_instance`, `fork_instance`) for fast serverless/edge request resets. |
| WASI Preview 1 & Sans-IO VFS (`wasm/wasi.goose`, `wasm/vfs.goose`) | Sandboxed stdio, clocks, OS CSPRNG `random_get` (plus deterministic WyRand), args/env, `proc_exit`, plus an in-memory 11-syscall Sans-IO virtual filesystem (`WasiVfs`) with path-traversal and byte-quota enforcement. |
| CLI & real-world demos (`examples/gosling_cli.goose`, `examples/proxy_wasm_edge.goose`) | Standalone `gosling` CLI (`inspect` / `run --jit --fuel --dir`) and a zero-alloc-per-request Proxy-Wasm HTTP edge filter running real `clang -O2` and `rustc wasm32-wasip1` `.wasm` workloads. |
| Minimal core & C11 shim (`core.goose`, `shim/simd.c`) | SWAR UTF-8 validation, endian/rotation codecs, WyRand, monotonic/wall clocks, exact IEEE-754 unary/min/max/conversion helpers, and OS CSPRNG bindings. |

## Quick start

### 1. Call an exported function (Interpreter or JIT)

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

    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    let _ = gosling::jit_compile_module(jit, mod);

    var inst = gosling::Instance { .. };
    let inst_err = gosling::instantiate(inst, mod);
    guard inst_err == gosling::TrapCode.None else {
        print("Instantiate error: ", gosling::trap_code_name(inst_err), "\n");
        return;
    }

    let args: gosling::Val[1] = [gosling::val_i32(10)];
    let results, call_err = gosling::jit_call(inst, mod, jit, "factorial", args[..]);
    guard call_err == gosling::TrapCode.None else {
        print("Trap: ", gosling::trap_code_name(call_err), "\n");
        return;
    }

    print("10! = ", gosling::as_i32(results[0]), "\n");
}
```

### 2. Run a WASI Preview 1 module or CLI

```bash
# Build and run the standalone CLI
goose build -O2 -o gosling_cli examples/gosling_cli.goose
./gosling_cli inspect examples/workloads/wasi_cli.wasm
./gosling_cli run examples/workloads/wasi_cli.wasm --jit --fuel 2000000 -- --mode=edge
```

## Benchmarks

Median execution latency on Windows x86-64
(`python bench/run_all.py --with-bun`, identical checksums verified across all
runtimes, 608 KB `gosling` binary, 0 kept compile-time BCE checks across all 45
library files):

| Runtime | `fib_rec` | `sieve` | `mandelbrot` | `arx_mem` | `cold_start` | Peak RSS | Binary |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `gosling` (interp) | 8.72 ms | 759.3 us | 3.61 ms | 2.40 ms | **29.4 us** | 6.1 MB | 608 KB |
| `gosling-fuel` | 8.68 ms | 752.4 us | 3.88 ms | 2.52 ms | 31.5 us | 6.1 MB | 608 KB |
| `gosling-jit` | 1.19 ms | **92.6 us** | 918.4 us | **289.9 us** | 61.1 us | 6.2 MB | 608 KB |
| `gosling-jit-fl` | 1.79 ms | 137.8 us | 995.1 us | 301.7 us | 56.3 us | 6.2 MB | 608 KB |
| `wasm3` | 9.70 ms | 920.2 us | 3.70 ms | 2.05 ms | 356.0 us | 7.0 MB | 471 KB |
| `wasm3-gas` | 11.68 ms | 1.11 ms | 4.47 ms | 2.24 ms | 371.6 us | 7.0 MB | 471 KB |
| `wamr-fast` | 9.08 ms | 1.14 ms | 5.11 ms | 2.81 ms | 52.4 us | 5.0 MB | 499 KB |
| `wazero-interp` | 67.79 ms | 11.87 ms | 56.07 ms | 30.31 ms | 234.7 us | 18.2 MB | 7.4 MB |
| `wazero-jit` | **1.09 ms** | <0.5 ms\* | 1.07 ms | 520.0 us | 870.6 us | 17.0 MB | 7.4 MB |
| `bun-jsc-jit`\*\* | 1.31 ms | 97.3 us | **870.9 us** | 299.1 us | 358.6 us | 27.1 MB | n/a |

\* `wazero-jit` reports `0.0 us` on `sieve` because Go's Windows timer tick is
coarser than the run duration.

\*\* `bun-jsc-jit` uses JavaScriptCore's multi-tier Wasm compiler (LLInt ->
BBQ -> OMG); short microbenchmarks include tier-up warmup overhead, whereas an
optimizing tier (OMG/Cranelift/LLVM) wins on longer-running hot loops compared
to a single-pass baseline JIT like `gosling-jit` or `wazero-jit`.

## Running tests, W3C spec suite, fuzzing, and benchmarks

Tests import `github.com/Lemon4ksan/goose-lit@v0.1.0` and run with `goose-lit`,
Python, or `just`:

```bash
# Typecheck core, gosling, examples, and all tests (26 entrypoints)
goose-lit check .

# Build and run all 18 unit, integration, JIT, Linker, Wasm 2.0/3.0, and constant-memory suites
goose-lit tests

# Run the official W3C WebAssembly 1.0/2.0 spec testsuite (217 binary suites, 71,717 assertions)
python tools/run_spec_tests.py --mode both --summary

# Verify reproducible clang/rustc .wasm workloads
python tools/build_workloads.py --check

# Run SanCov coverage-guided fuzzer with O(n) complexity & constant-RAM gate
goose-lit fuzz tests/fuzz/gosling_fuzz.goose --runs 20000 --check-complexity --corpus tests/fuzz/corpus

# Run cross-runtime benchmark suite (gosling interp/JIT vs wasm3/wamr/wazero/bun)
python bench/run_all.py --with-bun

# Check formatting, licensing, smells, and C shim compilation
just fmt-check
just license-check
just shims
just lint
```

## License

`gosling` uses the Apache License, Version 2.0. See [LICENSE](LICENSE) for
details.

Copyright (c) 2026 Lemon4ksan (Komolov Arsenii).
