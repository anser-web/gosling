<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset=".github/assets/anser-mark-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset=".github/assets/anser-mark-light.svg">
    <img alt="gosling" src=".github/assets/anser-mark-light.svg" width="56">
  </picture>
</p>
<h1 align="center">gosling</h1>
<p align="center">
  Sandboxed WebAssembly 1.0, 2.0, and 3.0 (zero-GC) runtime with strict <code>W^X</code> x86-64 JIT<br>
  and Sans-IO WASI Preview 1 host written in <a href="https://github.com/aardappel/goose">Goose</a>.
</p>
<p align="center">
  <a href="https://github.com/anser-web/gosling/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/anser-web/gosling/ci.yml?branch=main&style=flat-square" alt="CI"></a>
  <a href="https://github.com/anser-web/gosling/releases"><img src="https://img.shields.io/github/v/release/anser-web/gosling?style=flat-square" alt="Release"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache%202.0-lightgrey.svg?style=flat-square" alt="License"></a>
  <a href="#conformance"><img src="https://img.shields.io/badge/wasm-1.0%20%7C%202.0%20%7C%203.0-1f2328.svg?style=flat-square" alt="Wasm 1.0-3.0"></a>
</p>
<p align="center">
  <a href="#quick-start">Quick start</a> ·
  <a href="#conformance">Conformance</a> ·
  <a href="#formal-verification">Lean 4 proofs</a> ·
  <a href="docs/api.md">API docs</a> ·
  <a href="ARCHITECTURE.md">Architecture</a>
</p>

> [!IMPORTANT]
> Alpha release (`v0.1.0`). Expect breaking API changes. WasmGC is intentionally out of scope for a zero-GC runtime.

`gosling` runs untrusted WebAssembly modules in caller-owned Goose `root struct` arenas bounded by `SandboxLimits`, with zero heap allocator, zero garbage collector, zero global signal handlers (`SIGSEGV`/`longjmp`), and zero `RWX` pages.

## Quick start

### 1. Call an exported function (interpreter or JIT)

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

    let args: gosling::Val[2] = [gosling::val_i32(20), gosling::val_i32(22)];
    var out: gosling::Val[1] = [gosling::val_i32(0); 1];
    let rc = gosling::jit_call(jit, mod, inst, "add", args[..], out[..]);
    if rc == gosling::TrapCode.None {
        print("add(20, 22) = ", gosling::as_i32(out[0]), "\n");
    }
}
```

### 2. Run a WASI Preview 1 module from the CLI

See `examples/gosling_cli.goose` for `inspect` and `run --jit --fuel --export -- args...`, and `examples/proxy_wasm_edge.goose` for a zero-alloc Proxy-Wasm HTTP edge filter running `clang -O2` and `rustc wasm32-wasip1` modules.

## Conformance

**302 / 302 official W3C WebAssembly binary suites passed (`81,673 / 81,673` assertions, `0 failed`, `parity_diffs=0` between interpreter and x86-64 JIT).**

- W3C WebAssembly 1.0 & 2.0 Core: `217 / 217` binary suites, `71,717 / 71,717` assertions (`4` pure WAT text-lexer tests skipped: `v1`/`v2` `comments`, `token`).
- W3C WebAssembly 3.0 zero-GC proposals: `85 / 85` binary suites, `9,956 / 9,956` assertions.
- Platforms: Windows x86-64 (Win64 ABI) and Linux x86-64 (System V AMD64 ABI) run the JIT; ARM64 and other targets fall back transparently to the register-IR interpreter (`gosling_jit_is_supported() == 0`).

<details>
<summary>Full Wasm 3.0 proposal checklist</summary>

- Tail Calls (`return_call`, `return_call_indirect`)
- Multi-Memory (`0x40` memarg, up to 16 memories, cross-memory `memory.copy`)
- Wide Arithmetic (`i64.add128`, `i64.sub128`, `i64.mul_wide_s/u`)
- Extended Constant Expressions (`i32/i64` `add`/`sub`/`mul` + `global.get`)
- Relaxed SIMD (all 20 opcodes `0xFD 0x100..0x113`)
- Memory64 & Table64 (`limits` `0x04`/`0x05`, overflow-checked `base + offset`)
- Exception Handling (`try_table`, `throw`, `throw_ref`, `exnref`, Section 13 `Tag`)
- Typed Function References, `rec` groups, and `sub` / `sub final` nominal subtyping
- Non-goal: WasmGC (`struct`/`array`/`i31`/`anyref`/`nullref`) is out of scope.

</details>

## Subsystems

| Subsystem | Files | Scope |
| --- | --- | --- |
| Types & LEB128 | `wasm/types.goose`, `wasm/leb128.goose` | Value types (`V128`, `ExnRef`), `SandboxLimits`, `TrapCode`, checked LEB128. |
| Decoder | `wasm/module.goose`, `wasm/decode.goose` | Sections 1-13, Memory64 limits, zero-copy exports into `Module`. |
| Validator & IR | `wasm/validate.goose`, `wasm/compile_*.goose` | Single-pass W3C Section 3 validator lowering to 8-byte register IR. |
| Memory & Tables | `wasm/memory.goose`, `wasm/table.goose`, `wasm/state.goose` | Up to 16 linear memories, 256 tables, `ExnObject`, generational `ExternRefTable`. |
| Linker | `wasm/linker.goose` | Cross-module shared memories, tables, globals, tags, and calls (interp + JIT). |
| Register VM | `wasm/interp*.goose`, `wasm/simd_exec.goose` | Resumable Sans-IO `step()` loop yielding `HostCall`, `OutOfFuel`, `MemoryGrow`. |
| x86-64 JIT | `wasm/jit*.goose`, `shim/jit.c` | Strict `W^X` SSE2/SSE4.1/POPCNT/AVX JIT with RSB `call`/`ret` and loop reg caching. |
| Host & Snapshots | `wasm/host.goose`, `wasm/snapshot.goose` | O(1) `HostRouter`, `snapshot_instance` / `restore_instance` / `fork_instance`. |
| WASI & VFS | `wasm/wasi.goose`, `wasm/vfs.goose` | WASI Preview 1 host and in-memory 11-syscall Sans-IO virtual filesystem. |
| Core & C11 shim | `core/`, `shim/simd.c` | SWAR UTF-8, endian/bit helpers, WyRand, clocks, CSPRNG, exact IEEE-754 helpers. |

## Formal verification

`lean/` holds Lean 4 (`v4.37.1`) proofs over 24 Goose modules translated with [`hiss v0.3.1`](https://github.com/Lemon4ksan/hiss) (`--strict`, plus `--bounded-loops` on `core/bytes/utf8.goose` and `wasm/vfs.goose`): 240 unique functions (276 parameterized `def`s), 11 proof modules, **383 theorems** (321 public, 62 private), zero `sorry`/`axiom`/`Mathlib`.

```bash
just lean-gen        # regenerate lean/GoslingProofs/Gen/*.lean
just lean-gen-check  # verify committed Gen/*.lean match hiss v0.3.1
just lean-proofs     # build GoslingProofs via lake
```

<details>
<summary>Proof modules and scope limits</summary>

| Proof module | Generated models | Properties proved |
| :--- | :--- | :--- |
| `ArithmeticProps.lean` | `Arithmetic` | Saturating ops, checked `add`, Euclidean `div`/`rem`, `fast_mod_reduce_i32` |
| `BitLemmas.lean` | `Hiss` bridge | Shared `BitVec` shift, mask, and cast lemmas |
| `BitsRandomProps.lean` | `Bits`, `Random`, `Bytes` | Rotates, `is_pow2`, `bswap`, `splitmix64`, `xoroshiro64`, `fast_range_biased_u32`, `find_crlf` |
| `CodecProps.lean` | `Leb128`, `Bits`, `Bytes`, `Decode`, `Types`, `Random` | LEB128 bounds, `next_pow2_u32`/`u64`, section order, valtype decoding, `new_wyrand` |
| `CtProps.lean` | `Ct` | Constant-time comparisons, masks, selects, `min`/`max`, `ct_abs_i64`, `clamp` |
| `InterpProps.lean` | `Interp`, `InterpCold`, `IrBuilder`, `Jit`, `Linker`, `Types` | `interp_const64`, `charge_bulk_fuel`, `fail_exec`, `func_type_equals`, `decode_memarg` |
| `JitMetaProps.lean` | `IrBuilder`, `CompileSimd`, `Linker`, `Jit*` | Alignment/fuel bounds, SIMD lanes, register-cache picking, `x64_align_nops`, `x64_popcnt` |
| `JitX64Props.lean` | `JitX64`, `JitEmit`, `JitRegcache` | REX/ModRM/SIB/VEX encoding, branch offsets, `jit_callee_zero_mask` |
| `SimdProps.lean` | `SimdExec` | `v128` roundtrips, saturation, `swizzle`/`shuffle`, unary and binary lane ops |
| `VfsProps.lean` | `Vfs`, `Bytes` | Path traversal/UTF-8 rejection, `is_pure_ascii`, `find_crlf`, `validate_utf8` |
| `WasmRuntimeProps.lean` | `Types`, `State`, `Linker`, `Host`, `Module`, `Wasi` | Ref roundtrips, Wasm `div`/`rem` traps, fuel, hash separation, WASI syscall specs |

Fourteen remaining `wasm/*.goose` files wait on `hiss v0.4.0` features (mutable `Struct&` with slice/arena fields, mutable `u8[:]` writes, generic `<B>` append, `defer`, floating point, `mul_wide_u64`). No bugs turned up in the translated kernels. CI runs `python tools/verify_lean.py --check` and `leanprover/lean-action@v1` in `.github/workflows/lean.yml`.

</details>

## Verification and benchmarks

See [ROADMAP.md](ROADMAP.md), [docs/api.md](docs/api.md), [ARCHITECTURE.md](ARCHITECTURE.md), and [SECURITY.md](SECURITY.md).

```bash
just check
just test
just fmt-check
just license-check
```

## License

Apache License 2.0. See [LICENSE](LICENSE).

Copyright (c) 2026 The Anser Contributors. Originally created by Lemon4ksan (Komolov Arsenii).
