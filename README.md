# gosling

[![Goose
Language](https://img.shields.io/badge/lang-goose-blue.svg?style=flat-square)](https://github.com/Lemon4ksan/goose)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey.svg?style=flat-square)](LICENSE)
[![Standards](https://img.shields.io/badge/spec-W3C%20WebAssembly%201.0%20%7C%202.0%20%7C%203.0-brightgreen.svg?style=flat-square)](#overview)

Sandboxed WebAssembly (Wasm) runtime, x86-64 baseline JIT, and Sans-IO WASI
Preview 1 host written in Goose.

Project status: Alpha. Expect breaking changes.

## Overview

`gosling` is a WebAssembly 1.0, 2.0, and 3.0 (tail calls, multi-memory, wide
arithmetic) binary decoder, strict W3C Section 3 type-checking validator,
8-byte register-IR interpreter, strict W^X x86-64 baseline JIT, and Sans-IO /
WASI Preview 1 host written in [Goose](https://github.com/Lemon4ksan/goose). It
runs untrusted Wasm modules without a heap allocator, garbage collector, global
signal handlers (`SIGSEGV`/`longjmp`), or RWX pages. Modules and instances live
in Goose `root struct` data-stack arenas bounded by explicit `SandboxLimits`.

See [docs/api.md](docs/api.md) for the public embedder API reference and
[ARCHITECTURE.md](ARCHITECTURE.md) for the internal pipeline and JIT design.

## Subsystems

| Subsystem | Responsibilities |
| --- | --- |
| Core types and limits (`wasm/types.goose`) | Value types (`ValType`), tagged values (`Val`), compact `FuncType` spans, `SandboxLimits`, `TrapCode`, and `WasmError`. |
| LEB128 codec (`wasm/leb128.goose`) | Signed and unsigned 32-bit and 64-bit LEB128 encoders and decoders with overlong and sign-bit rejection. |
| Binary decoder (`wasm/module.goose`, `wasm/decode.goose`) | Validates `\0asm` header, strict section ordering (sections 1 to 13 including `DataCount` and `Tag`), UTF-8 names, zero-copy exports, and multi-memory/table/segment metadata into `root struct Module`. |
| Validator and IR compiler (`wasm/validate.goose`, `wasm/ir_builder.goose`, `wasm/compile_ctrl.goose`, `wasm/compile_numeric.goose`, `wasm/compile_ops.goose`, `wasm/compile_simd.goose`) | Single-pass W3C Section 3 type-checking validator (including polymorphic unreachable stacks) lowering bytecode into 8-byte register IR (`wasm/ir.goose`) with branch fusion, tail calls, multi-memory, 128-bit SIMD, wide arithmetic, and extended-frame (>192 locals) support. |
| Multi-memory & tables (`wasm/memory.goose`, `wasm/table.goose`, `wasm/state.goose`) | Up to four page-bounded linear memories (`mem0..mem3`, bit 6 `0x40` memarg, `memory.copy/fill/init`), up to four `funcref`/`externref` tables, and a generational host `ExternRefTable`. |
| Sans-IO register VM (`wasm/interp.goose`, `wasm/exec.goose`, `wasm/interp_cold.goose`, `wasm/simd_exec.goose`) | Hot 8-byte register-IR loop plus resumable `ExecState` / `step()` API yielding `HostCall`, `OutOfFuel`, and `MemoryGrow` events, supporting custom imports, cooperative fuel slicing, and re-entrant `Wasm -> Host -> Wasm` calls. |
| Baseline x86-64 JIT (`wasm/jit_x64.goose`, `wasm/jit_regcache.goose`, `wasm/jit_loop.goose`, `wasm/jit_emit.goose`, `wasm/jit_ops.goose`, `wasm/jit_branch.goose`, `wasm/jit.goose`, `shim/jit.c`) | Opt-in strict W^X (`RW -> RX`) x86-64 SSE2/SSE4.1/POPCNT/AVX compiler with runtime CPUID detection, non-destructive 3-operand VEX scalar FP, native `sqrt`/`abs`/`neg`/`round`/`copysign`/`popcnt`, sentinel branch-free RSB `call`/`ret`, 6-GPR + 8-XMM register caching, inner-loop promotion, and preheader bounds hoisting (`jit_compile_module`, `jit_step`, `jit_call`) with full Sans-IO and bit-exact interpreter parity. |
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
runtimes, 531 KB `gosling` binary, 0 kept compile-time BCE checks across all 47
library files):

| Runtime | `fib_rec` | `sieve` | `mandelbrot` | `arx_mem` | `cold_start` | Peak RSS | Binary |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `gosling` (interp) | 9.66 ms | 883.9 us | 4.04 ms | 2.56 ms | **32.5 us** | 6.0 MB | 531 KB |
| `gosling-fuel` | 9.78 ms | 809.5 us | 3.83 ms | 2.64 ms | **33.9 us** | 6.0 MB | 531 KB |
| `gosling-jit` | 1.33 ms | 104.3 us | 1.02 ms | 318.7 us | **59.7 us** | 6.2 MB | 531 KB |
| `gosling-jit-fl` | **1.29 ms** | **101.8 us** | **1.00 ms** | **316.1 us** | 56.1 us | 6.2 MB | 531 KB |
| `wasm3` | 10.46 ms | 1.01 ms | 4.28 ms | 2.22 ms | 375.9 us | 7.0 MB | 471 KB |
| `wasm3-gas` | 15.28 ms | 1.19 ms | 4.77 ms | 2.41 ms | 381.3 us | 7.0 MB | 471 KB |
| `wamr-fast` | 9.92 ms | 1.12 ms | 5.40 ms | 3.65 ms | 79.1 us | 5.0 MB | 499 KB |
| `wazero-interp` | 77.45 ms | 14.10 ms | 64.09 ms | 36.64 ms | 387.4 us | 41.0 MB | 7.4 MB |
| `wazero-jit` | 1.55 ms | <0.5 ms* | 1.42 ms | 512.3 us | 1.07 ms | 16.7 MB | 7.4 MB |
| `bun-jsc-jit` | 2.09 ms | 313.2 us | 1.94 ms | 496.6 us | 366.7 us | 27.9 MB | n/a |

\* `wazero-jit` reports `0.0 us` on `sieve` because Go's Windows timer tick is
coarser than the run duration.

## Running tests, W3C spec suite, fuzzing, and benchmarks

Tests import `github.com/Lemon4ksan/goose-lit@v0.1.0` and run with `goose-lit`,
Python, or `just`:

```bash
# Typecheck core, gosling, examples, and all tests
goose-lit check .

# Build and run all 16 unit, integration, JIT, Wasm 2.0/3.0, and constant-memory suites
goose-lit tests

# Run the official W3C WebAssembly 1.0/2.0 spec testsuite (requires local W3C JSON corpus via --spec-dir or vendor/)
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
```

## License

`gosling` uses the Apache License, Version 2.0. See [LICENSE](LICENSE) for
details.

Copyright (c) 2026 Lemon4ksan (Komolov Arsenii).
