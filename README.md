# gosling

[![Goose](https://img.shields.io/badge/lang-goose-blue.svg?style=flat-square)](https://github.com/aardappel/goose)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey.svg?style=flat-square)](LICENSE)
[![CI](https://img.shields.io/github/actions/workflow/status/anser-web/gosling/ci.yml?branch=main&style=flat-square)](https://github.com/anser-web/gosling/actions/workflows/ci.yml)
[![Standards](https://img.shields.io/badge/spec-W3C%20Wasm%201.0%20%7C%202.0%20%7C%203.0%20(zero--GC)-brightgreen.svg?style=flat-square)](#conformance-and-platform-support)
[![anser-web](https://img.shields.io/badge/org-anser--web-1f2328.svg?style=flat-square)](https://github.com/anser-web)

Sandboxed WebAssembly (Wasm) runtime, multi-module linker, x86-64 baseline JIT,
and Sans-IO WASI Preview 1 host written in Goose.

Project status: Alpha. Expect breaking changes.

## Overview

`gosling` is a WebAssembly 1.0, 2.0, and 3.0 (zero-GC proposals) binary decoder,
strict W3C Section 3 type-checking validator, multi-module `Linker`, 8-byte
register-IR interpreter, strict W^X x86-64 baseline JIT, and Sans-IO / WASI
Preview 1 host written in [Goose](https://github.com/aardappel/goose). It runs
untrusted Wasm modules without a heap allocator, garbage collector, global
signal handlers (`SIGSEGV`/`longjmp`), or RWX pages. Modules, linkers, and
instances live in caller-owned Goose `root struct` data-stack arenas bounded by
explicit `SandboxLimits`.

See [ROADMAP.md](ROADMAP.md) for upcoming runtime and JIT milestones,
[docs/api.md](docs/api.md) for the public embedder API reference,
[ARCHITECTURE.md](ARCHITECTURE.md) for the internal pipeline and JIT design, and
[SECURITY.md](SECURITY.md) for the security boundary and baseline JIT threat
model.

## Conformance and platform support

- **302/302 official W3C WebAssembly binary suites passed (`81,673/81,673`
  assertions, `0 failed`, `parity_diffs=0` across interpreter and x86-64 JIT)**:
  - **W3C WebAssembly 1.0 & 2.0 Core Specification**: **217/217 binary suites
    passed, 71,717/71,717 assertions passed, 0 failed, `parity_diffs=0`** (the 4
    skipped suites out of 221 are pure WAT text-lexer tests: `v1`/`v2`
    `comments` and `token`). Covers all 58 `simd_*.wast` suites (all 236
    Fixed-Width 128-bit SIMD opcodes) and all 15 multi-module linking and
    named-module suites.
  - **W3C WebAssembly 3.0 zero-GC proposals**: **85/85 official W3C Wasm 3.0
    zero-GC binary suites passed, 9,956/9,956 assertions passed, 0 failed,
    `parity_diffs=0`** (plus targeted regression suites in
    `tests/wasm23_features_test.goose`, `tests/wasm3_proposals_test.goose`, and
    `tests/security_audit_test.goose`):
    - Tail Calls (`return_call`, `return_call_indirect`)
    - Multi-Memory (bit-6 `0x40` memarg, up to 16 memories, cross-memory
      `memory.copy`)
    - Wide Arithmetic (`i64.add128`, `i64.sub128`, `i64.mul_wide_s/u`)
    - Extended Constant Expressions (`i32/i64` `add`/`sub`/`mul` + runtime
      `global.get`)
    - Relaxed SIMD (all 20 opcodes `0xFD 0x100..0x113`)
    - Memory64 & Table64 (`limits` `0x04`/`0x05`, 64-bit memory and table
      indexing, `memory.size`/`grow`/`fill`/`copy`/`init`, `table.size`/`grow`/
      `get`/`set`/`init`/`copy`/`fill`/`call_indirect`, `offset64` active
      segments, SIMD loads/stores, overflow-checked `base + offset`)
    - Exception Handling (`try_table`, `throw`, `throw_ref`, `exnref`, Section
      13 `Tag`, cross-frame unwinding, cross-module `Linker` tag catch)
    - Typed Function References, `rec` groups & `sub` types (`call_ref`,
      `return_call_ref`, `ref.as_non_null`, `br_on_null`, `br_on_non_null`,
      `(ref [null] $t)` strict nullability and concrete index subtyping,
      `0x40 0x00` table init expressions, lexical local definite assignment up
      to 4096 locals, `0x4E` iso-recursive `rec` group equivalence, and
      `0x4F`/`0x50` single-inheritance `sub`/`sub final` nominal subtyping)
    - **Non-goal**: WasmGC (`struct`/`array`/`i31`/`anyref`/`nullref` managed
      heap objects, including WasmGC-only spec files like `ref_null.wast`) is
      intentionally out of scope for a zero-GC runtime.
- **CPU / OS support & CI**:
  - **Windows x86-64 (Win64 ABI)** and **Linux x86-64 (System V AMD64 ABI)**:
    both verified on the official W3C spec suites (`parity_diffs=0`) and all 19
    native JIT, Linker, WASI, security, and Wasm 3.0 test suites. GitHub Actions
    CI (`.github/workflows/ci.yml`) builds and runs the full `goose-linux-x64`
    format, 0-kept-library-BCE, `goose-lit check .`, and SysV JIT test matrix on
    `ubuntu-latest` using released `aardappel/goose v2026.4` and
    `Lemon4ksan/goose-lit v0.1.0`, alongside Windows/Linux C11 shim checks.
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
| CLI & real-world demos (`examples/gosling_cli.goose`, `examples/proxy_wasm_edge.goose`) | Standalone `gosling` CLI (`inspect` / `run --jit --fuel --export -- args...`) and a zero-alloc-per-request Proxy-Wasm HTTP edge filter running real `clang -O2` and `rustc wasm32-wasip1` `.wasm` workloads. |
| Minimal core & C11 shim (`core/`, `shim/simd.c`) | SWAR UTF-8 validation, endian/rotation codecs, WyRand, monotonic/wall clocks, exact IEEE-754 unary/min/max/conversion helpers, and OS CSPRNG bindings (all under unified `namespace gosling`). |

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
runtimes, 675 KB `gosling` binary, 0 kept compile-time BCE checks across all 44
library files):

| Runtime | `fib_rec` | `sieve` | `mandelbrot` | `arx_mem` | `cold_start` | Peak RSS | Binary |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `gosling` (interp) | 8.65 ms | 773.9 us | 4.08 ms | 2.59 ms | **32.7 us** | 6.1 MB | 675 KB |
| `gosling-fuel` | 8.94 ms | 786.0 us | 4.16 ms | 2.62 ms | 33.5 us | 6.1 MB | 675 KB |
| `gosling-jit` | **999.7 us** | **92.6 us** | 900.4 us | **287.5 us** | 64.8 us | 6.2 MB | 675 KB |
| `gosling-jit-fl` | 1.01 ms | 104.0 us | 904.2 us | 287.6 us | 67.2 us | 6.2 MB | 675 KB |
| `wasm3` | 9.78 ms | 962.5 us | 3.88 ms | 2.22 ms | 334.3 us | 7.0 MB | 471 KB |
| `wasm3-gas` | 11.91 ms | 1.13 ms | 4.86 ms | 2.26 ms | 415.9 us | 7.0 MB | 471 KB |
| `wamr-fast` | 8.94 ms | 1.02 ms | 5.02 ms | 2.69 ms | 60.8 us | 5.0 MB | 499 KB |
| `wazero-interp` | 71.63 ms | 12.35 ms | 58.11 ms | 30.50 ms | 254.2 us | 15.9 MB | 7.4 MB |
| `wazero-jit` | 1.08 ms | <0.5 ms\* | 1.09 ms | 512.8 us | 857.9 us | 16.9 MB | 7.4 MB |
| `bun-jsc-jit`\*\* | 1.30 ms | 97.2 us | **881.4 us** | 310.3 us | 342.4 us | 27.0 MB | n/a |

\* `wazero-jit` reports `0.0 us` on `sieve` because Go's Windows timer tick is
coarser than the run duration.

\*\* `bun-jsc-jit` uses JavaScriptCore's multi-tier Wasm compiler (LLInt -> BBQ
-> OMG); short microbenchmarks include tier-up warmup overhead, whereas an
optimizing tier (OMG/Cranelift/LLVM) wins on longer-running hot loops compared
to a single-pass baseline JIT like `gosling-jit` or `wazero-jit`.

## Running tests, W3C spec suite, fuzzing, and benchmarks

Tests import `github.com/Lemon4ksan/goose-lit@v0.1.0` and run with `goose-lit`,
Python, or `just`:

```bash
# Typecheck gosling, examples, tools, and all test entrypoints
goose-lit check .

# Build and run all 19 unit, integration, JIT, Linker, Wasm 2.0/3.0, security, and constant-memory suites
goose-lit tests

# Run the permanent black-box security, Wasm 3.0 soundness, VFS/Snapshot/Linker & differential fuzz bench
just audit

# Run the official W3C WebAssembly 1.0/2.0 spec testsuite (217 binary suites, 71,717 assertions)
python tools/run_spec_tests.py --mode both --summary

# Run the official W3C WebAssembly 3.0 zero-GC spec testsuite (85 binary suites, 9,956 assertions)
python tools/run_spec_tests.py --spec-dir vendor/wasm3_spec_json --mode both --summary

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

## Formal verification

`lean/` contains Lean 4 (`v4.37.1`) proofs over 29 Goose modules translated with
[`hiss v0.4.1`](https://github.com/Lemon4ksan/hiss) (`--strict`, plus
`--bounded-loops` on `core/bytes/utf8.goose` and `wasm/vfs.goose`). The generated
models under `lean/GoslingProofs/Gen/` cover 309 unique functions (371
parameterized `def` declarations including 62 shared helpers across imports).
Fifteen proof modules under `lean/GoslingProofs/` (`BitLemmas.lean` plus fourteen
`*Props.lean` files) establish 404 public theorems and 109 private helper
theorems (513 total). The Lean sources contain zero `sorry`, `axiom`,
`native_decide`, `admit`, `unsafe`, `implemented_by`, `extern`, or `Mathlib`
imports. No runtime `.goose` files changed.

| Proof module | Generated models | Properties proved |
| :--- | :--- | :--- |
| `ArithmeticProps.lean` | `Arithmetic` | Saturating `add`/`sub`/`mul`/`shl`, checked `add`, Euclidean `div`/`rem` (`div_zero`, range, identity), `fast_mod_reduce_i32` |
| `BitLemmas.lean` | `Hiss` bridge | `BitVec` shift, mask, and cast lemmas shared across proofs |
| `BitsRandomProps.lean` | `Bits`, `Random`, `Bytes` | Rotate roundtrips and mod bounds, `is_pow2`, `bswap` involutions and byte extraction, `splitmix64` seed step, nonzero `xoroshiro64` seeds, `next_star_u32` output/zero/nonzero invariants, Lemire `fast_range_biased_u32`, `find_crlf` base cases and bounded-loop pair match |
| `CodecProps.lean` | `Leb128`, `Bits`, `Bytes`, `Decode`, `Types`, `Random` | LEB128 bounds and overflow vectors, LE/BE `bswap` and 24-bit bounds, general `next_pow2_u32`/`next_pow2_u64` specs plus clamping and boundary values, `is_pure_ascii`/`validate_utf8` empty base cases, section order, valtype decoding, `new_wyrand` nonzero seed |
| `CtProps.lean` | `Ct` | Constant-time zero/eq/lt/gt checks, masks, selects, `min`/`max`, `ct_abs_i64`, `clamp` bounds |
| `InterpProps.lean` | `Interp`, `InterpCold`, `IrBuilder`, `Jit`, `Linker`, `Types` | `interp_const64` fast path and OOB zero, `charge_bulk_fuel` branches, `fail_exec` trap deactivation, `map_u32`, `jit_is_leader`/`jit_is_loop_head` defaults and agreement, `as_i32`/`u32`/`i64`/`u64` roundtrips, `func_type_equals`, `decode_memarg` validation and Memory64 flag |
| `JitMetaProps.lean` | `IrBuilder`, `CompileSimd`, `Linker`, `Jit`, `JitLoop`, `JitRegcache`, `JitX64` | Natural alignment and IR fuel byte bounds, SIMD mem align/lanes, `mem0` load/store kind injectivity, JIT op predicates, register-cache GPR bit/phys and `rc_pick_slot` invariants, `x64_align_nops` and `x64_popcnt` helpers |
| `JitX64Props.lean` | `JitX64`, `JitEmit`, `JitRegcache` | Little-endian emitters, REX/ModRM/SIB/VEX encoding, `mov`/`xmm_mov`/`vzeroupper`/`alu_ri`, branch displacement offsets, fast-CSP/frame/jmp-pc emitters, `jit_callee_zero_mask` conservative `0xFF` fallbacks, register-cache offsets and XMM bit invariants |
| `Leb128RoundtripProps.lean` | `Leb128` | `encode_{u64,u32,i64,i32}_leb` length bounds, universal `decode_encode_u64_leb_roundtrip` and `decode_encode_u32_leb_roundtrip`, signed `i32`/`i64` boundary roundtrips |
| `MemoryTableProps.lean` | `Memory`, `Table`, `Stack`, `Snapshot`, `Exec` | `memory_size`, `check_bounds` no-wrap, OOB load/store traps, `store_u8`/`load_u8` roundtrip and disjointness, `mem_load_by_kind` invalid trap, table bounds and `table_set`/`table_get` roundtrips, uninit trap, stack init, snapshot limit clamping, `jit_code_to_trap` |
| `SimdProps.lean` | `SimdExec` | `v128` pack/get/set roundtrips, `i8`/`i16` saturation, lane8 ops, `all_true`/`bitmask`, `swizzle`/`shuffle`, unary and binary lane ops |
| `VfsProps.lean` | `Vfs`, `Bytes` | `vfs_validate_rel_path` empty/length/slash/backslash guards, traversal/control-byte/invalid-UTF-8 rejections, valid path vectors, `is_pure_ascii`, `find_crlf`, and `validate_utf8` overlong/surrogate/4-byte/truncation checks |
| `WasmRuntimeProps.lean` | `Types`, `State`, `Linker`, `Host`, `Module`, `Wasi` | Value/ref encoding roundtrips, signed Wasm `div`/`rem` trap and overflow specs, `trunc_status_to_trap`, fuel charging, `remap_ref_qual`, export/host hash domain separation, WASI `fd_close`/`fd_seek`/`poll_oneoff`/`sock_*` specs |
| `Wave3JitBitsProps.lean` | `Bits`, `State`, `JitRegcache`, `JitLoop`, `Wasi` | `write_be`/`write_le` `u16`/`u32` and `write_be_u16_at` read roundtrips, `ExternRefTable` null/zero rejection and use-after-free/double-free prevention, `rc_invalidate_mchk`, `rc_pin`/`rc_find_gpr` roundtrip, `rc_clear_no_flush`, `jit_plan_has_pinned_gpr`, `new_wasi_context`, `wasi_proc_exit`, nonzero deterministic RNG |
| `Wave3RuntimeProps.lean` | `Arithmetic`, `Random`, `Module`, `Decode`, `Host`, `Vfs`, `IrBuilder` | `mul_wide_u64` exactness/commutativity, `wymum` commutativity, `next_u64`/`w1rand_next` state advance, `fast_range_{biased,unbiased}_u64`, `parse_limits` rollback and Memory64/min>max guards, `decode_val_type_ext` rollback and concrete typing, `parse_global_type`, `host_lookup_handler`, `vfs_check_iovs`, `ctrl_branch_arity` |

```bash
# Regenerate Lean 4 models from Goose kernels via hiss
just lean-gen

# Verify committed Gen/*.lean files match hiss v0.4.1
just lean-gen-check

# Build all Lean 4 proofs (or run: cd lean && lake build GoslingProofs)
just lean-proofs
```

`tools/verify_lean.py` checks `HISS_BIN`, a local `bin/hiss`, or downloads the
pinned `hiss v0.4.1` release archive after SHA-256 verification. In `--check`
mode, it also rejects unexpected extra `*.lean` files in
`lean/GoslingProofs/Gen/`. CI runs `python tools/verify_lean.py --check` and
`leanprover/lean-action@v1` in `.github/workflows/lean.yml`.

Scope limits in `hiss v0.4.1`: `core/bytes/utf8.goose` and `wasm/vfs.goose`
translate with `--bounded-loops` and no `partial` loops. The decrementing
`while` loop in `x64_align_nops` (`wasm/jit_x64.goose`) still lowers to
`Lean.Loop.forIn`, so its proofs cover the non-power-of-two, `0`, `1`, and `3`
alignment cases. `wasm/stack.goose:peek` is skipped because of same-arity
overloading, and `.cap` calls on growable buffers remain skipped in
`wasm/wasi.goose` and `wasm/linker.goose`. Remaining deferred modules include
`wasm/validate.goose` (two mutable `Struct&` parameters), aliasing subslice
writes (`write_le_*_at` in `wasm/memory.goose`), `f32`/`f64`, and the rest of
the compiler, execution, instance, and scalar-op files. No bugs turned up in the
translated kernels.

## License

`gosling` uses the Apache License, Version 2.0. See [LICENSE](LICENSE) for
details.

Copyright (c) 2026 The Anser Contributors. Originally created by Lemon4ksan (Komolov Arsenii).
