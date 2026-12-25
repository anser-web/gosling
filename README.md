<p align="center">
  <img src=".github/assets/anser-mark-dark.svg#gh-dark-mode-only" alt="gosling" width="56">
  <img src=".github/assets/anser-mark-light.svg#gh-light-mode-only" alt="gosling" width="56">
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

`lean/` holds Lean 4 (`v4.37.1`) proofs over 29 Goose modules translated with [`hiss v0.4.1`](https://github.com/Lemon4ksan/hiss) (`--strict`, plus `--bounded-loops` on `core/bytes/utf8.goose` and `wasm/vfs.goose`): 309 unique functions (371 parameterized `def` declarations including 62 shared helpers across imports), 15 proof modules (`BitLemmas.lean` plus 14 `*Props.lean` files), and 513 theorems (404 public, 109 private), with zero `sorry`, `axiom`, `native_decide`, `admit`, `unsafe`, `implemented_by`, `extern`, or `Mathlib` imports.

```bash
just lean-gen        # regenerate lean/GoslingProofs/Gen/*.lean
just lean-gen-check  # verify committed Gen/*.lean match hiss v0.4.1
just lean-proofs     # build GoslingProofs via lake
```

<details>
<summary>Proof modules and scope limits</summary>

| Proof module | Generated models | Properties proved |
| :--- | :--- | :--- |
| `ArithmeticProps.lean` | `Arithmetic` | Saturating `add`/`sub`/`mul`/`shl`, checked `add`, Euclidean `div`/`rem` (`div_zero`, range, identity), `fast_mod_reduce_i32` |
| `BitLemmas.lean` | `Hiss` bridge | `BitVec` shift, mask, and cast lemmas shared across proofs |
| `BitsRandomProps.lean` | `Bits`, `Random`, `Bytes` | Rotate roundtrips and mod bounds, `is_pow2`, `bswap` involutions and byte extraction, `splitmix64` seed step, nonzero `xoroshiro64` seeds, `next_star_u32` invariants, Lemire `fast_range_biased_u32`, `find_crlf` base cases and bounded-loop pair match |
| `CodecProps.lean` | `Leb128`, `Bits`, `Bytes`, `Decode`, `Types`, `Random` | LEB128 bounds and overflow vectors, LE/BE `bswap` and 24-bit bounds, general `next_pow2_u32`/`next_pow2_u64` specs and clamping, `is_pure_ascii`/`validate_utf8` empty base cases, section order, valtype decoding, `new_wyrand` nonzero seed |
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

`tools/verify_lean.py` checks `HISS_BIN`, a local `bin/hiss`, or downloads the pinned `hiss v0.4.1` release archive after SHA-256 verification. In `--check` mode, it also rejects unexpected extra `*.lean` files in `lean/GoslingProofs/Gen/`. CI runs `python tools/verify_lean.py --check` and `leanprover/lean-action@v1` in `.github/workflows/lean.yml`.

Scope limits in `hiss v0.4.1`: `core/bytes/utf8.goose` and `wasm/vfs.goose` translate with `--bounded-loops` and no `partial` loops. The decrementing `while` loop in `x64_align_nops` (`wasm/jit_x64.goose`) still lowers to `Lean.Loop.forIn`, so its proofs cover the non-power-of-two, `0`, `1`, and `3` alignment cases. `wasm/stack.goose:peek` is skipped because of same-arity overloading, and `.cap` calls on growable buffers remain skipped in `wasm/wasi.goose` and `wasm/linker.goose`. Remaining deferred modules include `wasm/validate.goose` (two mutable `Struct&` parameters), aliasing subslice writes (`write_le_*_at` in `wasm/memory.goose`), `f32`/`f64`, and the rest of the compiler, execution, instance, and scalar-op files. No bugs turned up in the translated kernels.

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
