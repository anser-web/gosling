# Agent rules and repository architecture (Part 1 of 2)

This file (`AGENTS.md`) and [`.agents/AGENTS.md`](file:///.agents/AGENTS.md)
form the two-part rulebook for `gosling`. Both are loaded into `<user_rules>`;
keep each under 13.5 KB so neither is truncated.

- **Part 1 (`AGENTS.md`)**: Repository map, acyclic import DAG, Goose-First
  Design Gate, Goose-Native pattern catalog, canonical `gosling::` APIs, and
  verified compiler idioms.
- **Part 2 ([`.agents/AGENTS.md`](file:///.agents/AGENTS.md))**: CI,
  `goose-lit`, sandbox and code-clarity invariants, specification fidelity,
  code geometry, `goosemarklint`, and communication rules.

## Repository architecture and module map

`gosling` is a sandboxed W3C WebAssembly 1.0/2.0/3.0 runtime, strict W^X x86-64
baseline JIT, and Sans-IO WASI Preview 1 host written in Goose with C11 shims.
It exposes a single top-level namespace (`namespace gosling`) so it composes
cleanly alongside `goose-wing` (`core::`), `anser`, and `kiln`:

- `core/` (`namespace gosling`): Minimal shared primitives
  (`core/bytes/utf8.goose`, `core/math/{ct,bits,arithmetic,random}`,
  `core/time/clock.goose`). Keep `core/` minimal.
- [`gosling.goose`](file:///gosling.goose) (`namespace gosling`): WebAssembly
  runtime assembled in strict acyclic import order:
  - [`wasm/types.goose`](file:///wasm/types.goose),
    [`wasm/leb128.goose`](file:///wasm/leb128.goose),
    [`wasm/opcodes.goose`](file:///wasm/opcodes.goose),
    [`wasm/ir.goose`](file:///wasm/ir.goose): core types, `SandboxLimits`,
    LEB128 codecs, Wasm 1.0/2.0/3.0 opcodes, 8-byte `IrInstr`, 12-byte
    `FastCallFrame`.
  - [`wasm/memory.goose`](file:///wasm/memory.goose),
    [`wasm/table.goose`](file:///wasm/table.goose),
    [`wasm/stack.goose`](file:///wasm/stack.goose): page-bounded linear memory,
    reference tables, and stack bridge.
  - [`wasm/module.goose`](file:///wasm/module.goose),
    [`wasm/decode.goose`](file:///wasm/decode.goose): `root struct Module`,
    zero-copy `export_name_slice`, binary section decoders (sections 1..13).
  - [`wasm/ir_builder.goose`](file:///wasm/ir_builder.goose),
    [`wasm/compile_ctrl.goose`](file:///wasm/compile_ctrl.goose),
    [`wasm/compile_numeric.goose`](file:///wasm/compile_numeric.goose),
    [`wasm/compile_ops.goose`](file:///wasm/compile_ops.goose),
    [`wasm/compile_simd.goose`](file:///wasm/compile_simd.goose),
    [`wasm/validate.goose`](file:///wasm/validate.goose): single-pass W3C
    Section 3 validator and 8-byte register-IR compiler (tail calls,
    multi-memory, 128-bit SIMD, wide arithmetic, extended >192-local frames).
  - [`wasm/wasi.goose`](file:///wasm/wasi.goose),
    [`wasm/vfs.goose`](file:///wasm/vfs.goose): WASI Preview 1 stdio/clocks/
    OS CSPRNG/args/env + 11-syscall Sans-IO in-memory `WasiVfs`.
  - [`wasm/state.goose`](file:///wasm/state.goose),
    [`wasm/simd_exec.goose`](file:///wasm/simd_exec.goose),
    [`wasm/interp_cold.goose`](file:///wasm/interp_cold.goose),
    [`wasm/interp.goose`](file:///wasm/interp.goose),
    [`wasm/exec.goose`](file:///wasm/exec.goose): `root struct Instance`
    (`mem..mem3`, `tbl..tbl3`), `ExecState`, hot `run_ir_loop`, cold handlers,
    and Sans-IO `step()` / `step_exec()`.
  - [`wasm/jit_x64.goose`](file:///wasm/jit_x64.goose),
    [`wasm/jit_regcache.goose`](file:///wasm/jit_regcache.goose),
    [`wasm/jit_loop.goose`](file:///wasm/jit_loop.goose),
    [`wasm/jit_emit.goose`](file:///wasm/jit_emit.goose),
    [`wasm/jit_ops.goose`](file:///wasm/jit_ops.goose),
    [`wasm/jit_branch.goose`](file:///wasm/jit_branch.goose),
    [`wasm/jit.goose`](file:///wasm/jit.goose): O(N) strict W^X x86-64
    SSE2/SSE4.1/POPCNT/AVX JIT (`JitModule`, RSB `call`/`ret`, GPR/XMM
    regcache, inner-loop promotion).
  - [`wasm/instance.goose`](file:///wasm/instance.goose),
    [`wasm/host.goose`](file:///wasm/host.goose),
    [`wasm/snapshot.goose`](file:///wasm/snapshot.goose): instantiation,
    `HostRouter` O(1) import dispatch, `InstanceSnapshot` fork/restore.
- [`shim/simd.c`](file:///shim/simd.c) & [`shim/jit.c`](file:///shim/jit.c):
  C11 IEEE-754/memory/CSPRNG helpers and strict W^X (`RW -> RX`) allocator +
  x86-64 Win64/SysV ABI trampoline.

### Acyclic import rules (strict)

- Inside `gosling.goose` and `wasm/*.goose`: import internal primitives via
  `import core.bytes;`, `import core.math;`, `import core.time;` and sibling
  modules via `import .types;`, `import .memory;`, etc.
- Inside `tests/*_test.goose`: import `std`, `gosling from ".."`, and
  `lit from "github.com/Lemon4ksan/goose-lit@v0.1.0"`.

## Goose-First Design Gate (mandatory before performance or data-structure work)

Never port C/Rust/Go idioms (heap pointers, hash maps, dynamic scratch vectors,
branchy multi-pass ASTs) blindly into Goose. Before editing hot code or adding
a new data structure, run `python tools/goose_evolve.py analyze` (or
`goose check --stats --bce-lines --stacks`) and answer these 6 questions:

1. **BCE by construction (`checkfree fn`)**: Can the data layout make bounds
   provable statically (power-of-two windows like `regs[fp..fp+256]` indexed by
   `u8`, `u32 in arr` / `i64 upto slice`, `for i in n` instead of `u64` loops)?
2. **Zero extra data stacks**: Every local `T[>..]` reserves a 2 GB virtual
   data stack and lowers `hardware_threads()`. Can scratch buffers be fixed
   `T[..N]` on the call stack, or hoisted into a caller-owned `root struct`?
3. **Compile-time LUTs and bitmasks over giant `match`**: Can 30-100 arm enum
   classifiers or 6-element linear searches become a `u64[4]` bitset
   (`(MASK[op >> 6] >> (op & 63)) & 1`), `u8` bitmasks + `ctz()`, or a flat
   `u8[256]` reverse map?
4. **C-backend friendliness**: Are there `u64_loop` / `while_len` smells,
   short-circuit `&&`/`||` blocking if-conversion/SIMD, or accidental copies of
   fixed structs (`for x in xs` instead of `for &x in xs`, `=` instead of `.=`)?
5. **Single-pass fusion**: Can two passes over the same slice be merged into
   one pass with intrusive `u32` fixups and `defer`-based rollback?
6. **Avoid `root struct` ABI explosion**: Goose expands every field of a
   `root struct&` parameter into separate C function arguments (e.g. `Module&`
   passes 42 pointers on the stack). Never pass a large `root struct&` into
   hot non-inline helpers; pass narrow slices, a plain `struct` slice view
   (1 pointer), or convert scratch containers into plain `struct` with at most
   one trailing `T[>..]` field.

### Anti-pattern -> Goose-Native pattern catalog

| C/Rust/Go default | Goose-Native replacement |
| :--- | :--- |
| Passing `root struct&` to hot non-inline fn | Pass narrow slices, plain `struct` view (1 ptr), or `inline fn` wrapper |
| Linear scan over 4-8 cache slots | `u8` bitmasks (`valid`/`dirty`/`pinned`) + `ctz()` + `u8[256]` slot map |
| 30-100 arm `match` predicate on `enum` | Static `u64[4]` bitset LUT (`(LUT[tag >> 6] >> (tag & 63)) & 1`) |
| Local `var tmp: T[>..] = []` in fn | Stack `var tmp: T[..N] = []` or intrusive fixups in output `imm` slots |
| Graph/list with pointers or handles | `root struct` SoA arrays + `u32` intrusive index chains |
| `while i < s.len` or `u64` loop index | `for &x, i in s` / `i64` index + entry `guard` + `checkfree fn` |
| Runtime closure / function pointer | Compile-time `<T, F>` trailing block or flat `step() -> StepEvent` |
| Byte-by-byte `buf.push(b)` in hot emitter | `inline fn` emitters so Goose caches `stk->top`/`hdr->len` per op |
| Checking bounds inside inner loop | Hoist invariant bound proof before loop (host `guard` or JIT preheader) |
| Reassigning `var s = a[p..p+256]` in loop | Immutable `let s = a[p..p+256]` per frame so BCE keeps `len == 256` |

Use the `goose-evolve` skill (`.agents/skills/goose-evolve/SKILL.md`)
and `python tools/goose_evolve.py` to evaluate every candidate on the Pareto
frontier (`jit_geo_us`, `cold_start_us`, `bce_kept`, `main_stacks`, `smells`).

## Canonical `gosling::` primitives

Reuse existing primitives (all inside `namespace gosling`); never re-implement
UTF-8, endian, rotations, PRNG, clocks, LEB128, or IEEE-754 edge cases:

- `core/bytes/utf8.goose`: `validate_utf8`, `is_pure_ascii`.
- `core/math/bits.goose`: `read_le_u16/u24/u32/u64`, `read_be_*`,
  `write_le_*`, `write_be_*`, `rotl32/rotr32/rotl64/rotr64`, `bswap16/32/64`.
- `core/math/{ct,arithmetic,random}.goose`: `mul_wide_u64`, `add_sat_*`,
  `sub_sat_*`, `mul_sat_*`, `shl_sat_u64`, `WyRand`, `new_wyrand`, `next_u32`,
  `next_u64`.
- `core/time/clock.goose`: `monotonic_now().nanos`, `wall_now_ns()`.
- Public runtime lifecycle: `parse_module`, `jit_compile_module`, `jit_free`,
  `instantiate`, `instantiate_with_globals`, `begin_export_call`, `step`,
  `jit_step`, `finish_export_call`, `call`, `jit_call`, `snapshot_instance`,
  `restore_instance`, `fork_instance`, `host_router_register`,
  `host_router_register_typed`, `host_router_resolve`, `bind_module_imports`,
  `vfs_add_preopen_dir`, `vfs_add_file`.

## Verified Goose language rules and compiler idioms

- **Data stacks & size classes**: Fixed (`T[k]`, `T[..k]`, `T&`, `T[:]`),
  Variable (`T[]`, `T[..]`), Resizable (`T[>..]`, `T[>..<]`). Ordinary structs
  allow at most one resizable field as their **final field**; multi-array
  owners (`Module`, `Instance`, `JitModule`, `InstanceSnapshot`, `WasiVfs`)
  must be `root struct`, passed by reference (`&`).
- **References & copies**: Use `.=` to bind/rebind references and `for &x in xs`
  to avoid copying fixed structs. Non-fixed values alias on `=`; use `copy(a)`
  for explicit copies.
- **Arithmetic & Euclidean `%`**: No integer suffixes (`1u64`) or `usize`/
  `isize`. Signed overflow aborts in `--debug`. Goose `%` is Euclidean
  (`-7 % 3 == 2`); route signed Wasm `div_s`/`rem_s` through
  `wasm_div_rem_i32_s` / `wasm_div_rem_i64_s`.
- **`clz(u32)` width quirk**: `clz` returns 64-bit leading zeros, so 32-bit
  Wasm `i32.clz(u)` computes `if u == 0 { 32 } else { (clz(u) - 32) as! u32 }`.
- **Slice caret (`^k`)**: Valid only in slice bounds (`s[..^1]`), not element
  indexing (`s[s.len - 1]`).
- **Extern syntax**: `extern fn native_os_random(dst: u8[:]) -> i32 = "gosling_os_random";`.
- **Transactional rollback**: Guard cursor/buffer mutations with
  `var committed = false; defer if !committed { ... };`.
- **`print` spacing**: `print(a, b)` concatenates without spaces; pass explicit
  `" "` separators.

## Logbook, known traps, and scope rules

- **NO-SLICE repo**: flat 8B IR (`wasm/ir.goose`) and caller-owned Sans-IO
  `ExecState` / `step()` / `jit_step()` already exist. Do not add a parallel
  slice or rename public APIs without approval.
- **Build/config boundaries**: `gosling.build` compiles `shim/simd.c`,
  `shim/jit.c` (`c_flags_cc_windows = ["-mstackrealign", "-Wl,--stack,4194304"]`)
  and excludes `scratch, vendor, tools, bench`. `.litconfig` excludes
  `vendor/, tools/, bench/, .gemini/, tests/fuzz/`. `clutch.toml` leaves
  `default_profile` unset (`max_shard_mb = 4`, `lto = "none"`).
- **Logbook contract**: run `just logbook` / `just logbook-check`
  (`python tools/logbook.py --check`, CI job `lint-and-licensing`). Tags:
  `// Defense(<class>):`, `// Invariant(<ref>):`, `// Quirk(<peer/OS>):` with
  reason >= 15 chars and `Cost:` >= 15 chars; ASCII diagrams in lines 1-80 only;
  zero `if/else` narration, zero AI buzzwords.
- **Licensing & Ruff**: `tools/licensing.py` scans `git ls-files` and requires
  `Copyright (c) 2026 The Anser Contributors` (stage new files before checking).
  `ruff check tools/` enforces `py312` `UP`/`SIM` rules from `pyproject.toml`.
- **Known latent traps (do not fix silently)**:
  - `tools/test_runner.py:122` uses `os.environ.setdefault("GOOSE_CC", ...)`
    (preserves `""`; `tools/audit_bench.py:44-48` already checks `not env.get`).
  - `tools/gcc_noavx.cmd:5,11` uses `enabledelayedexpansion` over `%*` and omits
    `-mno-avx -Wl,--stack,4194304` when invoking `clutch.exe`.
  - `docs/design/coroutines_wasm.md` (`execute_coro`) is unimplemented.
  - `ROADMAP.md` notes external `anser/ROADMAP.md` is not stored in this repo.
- **Scope rules**: do NOT delete old tests until consolidated suites pass
  (`docs/test_consolidation_plan.md`); do NOT silence `SKIP`s; do NOT modify
  unrelated files.

See [`.agents/AGENTS.md`](file:///.agents/AGENTS.md) for Part 2.
