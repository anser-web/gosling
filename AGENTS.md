# Agent rules and repository architecture (Part 1 of 2)

This file (`AGENTS.md`) and [`.agents/AGENTS.md`](file:///.agents/AGENTS.md)
form the two-part rulebook for `gosling`. Both are loaded into `<user_rules>`;
keep each under 13.5 KB so neither is truncated.

- **Part 1 (`AGENTS.md`)**: Repository map, acyclic import DAG, canonical
  `core::` and `gosling::` API catalog, C shim bindings, Goose memory model,
  and verified compiler idioms.
- **Part 2 ([`.agents/AGENTS.md`](file:///.agents/AGENTS.md))**: CI,
  `goose-lit`, sandbox and code-clarity invariants, specification fidelity,
  code geometry, `goosemarklint`, and communication rules.

## Repository architecture and module map

`gosling` is a sandboxed W3C WebAssembly 1.0/2.0 runtime and WASI Preview 1
host written in Goose with a C11 platform shim. It exposes two namespaces:

- [`core.goose`](file:///core.goose) (`namespace core`): Minimal shared
  primitives (`core/bytes/utf8.goose`, `core/math/{ct,bits,arithmetic,random}`,
  `core/time/clock.goose`). Keep `core/` minimal; do not re-import unused I/O,
  calendar, HTTP-date, or custom test-runner modules.
- [`gosling.goose`](file:///gosling.goose) (`namespace gosling`): WebAssembly
  runtime subsystems assembled in strict acyclic import order:
  - [`wasm/types.goose`](file:///wasm/types.goose): `ValType`, `Val`,
    `SandboxLimits`, `Limits`, `MemoryType`, `TableType`, `GlobalType`,
    compact `FuncType` spans + `func_type_equals`, `JumpEntry`, `TrapCode`,
    `WasmError`, `REF_NULL_BITS`, and C shim `extern fn` bindings.
  - [`wasm/leb128.goose`](file:///wasm/leb128.goose): 32/64-bit signed and
    unsigned LEB128 codecs (`decode_*_leb`, `encode_*_leb`) with overlong and
    final-byte sign-extension checks (W3C Wasm Core Spec Section 5.2.2).
  - [`wasm/opcodes.goose`](file:///wasm/opcodes.goose): Named opcode constants
    for Core 1.0/2.0, `0xFC` (saturating trunc + bulk memory/table), and `0xFD`
    (128-bit fixed-width SIMD).
  - [`wasm/memory.goose`](file:///wasm/memory.goose): `Memory` (`64 KiB` pages,
    trailing `bytes: u8[>..]`), fail-closed `init_memory`, `memory_grow`,
    overflow-free 64-bit `check_bounds(mem, offset: u64, size: u64)`, scalar
    `load_*`/`store_*`, and bulk `memory_copy`/`memory_fill`/`memory_init`.
  - [`wasm/table.goose`](file:///wasm/table.goose): `Table` (`funcref` /
    `externref`, trailing `elements: u32[>..]`), fail-closed `init_table`,
    `table_get_raw`, `table_get`, `table_set`, `table_grow`, `table_init`,
    `table_copy`, `table_fill`.
  - [`wasm/stack.goose`](file:///wasm/stack.goose): Limit-bounded resizable
    `ValueStack`, `ControlStack`, `CallStack`, and `LocalStorage`.
  - [`wasm/module.goose`](file:///wasm/module.goose): Immutable blueprint
    `root struct Module`, `decode_module` (sections 1 to 12 including Wasm 2.0
    `DataCount`, exact section consumption, UTF-8 names, duplicate export
    rejection), `func_code_slice`, `data_segment_slice`, `find_export`,
    `parse_limits`, and `evaluate_constant_expr`.
  - [`wasm/validate.goose`](file:///wasm/validate.goose): Single-pass bytecode
    validator (`validate_module`, `validate_function`), `parse_block_type`,
    ascending `JumpEntry` table builder, binary-search `find_jump_entry`, and
    public `parse_module(mod, raw_bytes, limits)`.
  - [`wasm/wasi.goose`](file:///wasm/wasi.goose): Sandboxed WASI Preview 1
    host (`WasiContext`), strict stdio-only FD checks (`0..2`), atomic `defer`
    rollback on `fd_read`/`fd_write` faults, `fd_fdstat_get` (`fs_flags` at
    `+2`), OS CSPRNG `random_get` + optional deterministic WyRand, real
    `args_*`/`environ_*` serialization, and fail-closed `NOSYS` for sockets and
    `poll_oneoff`.
  - [`wasm/interp.goose`](file:///wasm/interp.goose): Mutable sandbox state
    `root struct Instance`, `execute_function` stackless trampoline with fuel
    metering (`TrapCode.OutOfFuel`), `O(1)` structured branches, truncated
    signed `wasm_div_rem_i32_s`/`i64_s`, full IEEE-754 `f32`/`f64`, reference
    ops, bulk ops, and 128-bit SIMD.
  - [`wasm/instance.goose`](file:///wasm/instance.goose): `instantiate`
    (single-pass active data/elem init, per-instance `data_dropped`/
    `elem_dropped`, `start` execution), `set_fuel`, `remaining_fuel`, typed
    `call`, `get_export_global`, `get_memory_slice`, `captured_stdout`,
    `captured_stderr`.
- [`shim/simd.c`](file:///shim/simd.c): C11 bounds-checked `gosling_mem_*` and
  `gosling_read/write_u*_le`, exact IEEE-754 unary and min/max float helpers,
  trapping and saturating float-to-int conversions, and OS CSPRNG
  `gosling_os_random` (`BCryptGenRandom` via dynamic `bcrypt.dll` load on
  Windows, `arc4random_buf` on macOS, `getrandom`/`/dev/urandom` on POSIX).
- [`tests/`](file:///tests/) & [`examples/`](file:///examples/): `goose-lit`
  verification suites importing `github.com/Lemon4ksan/goose-lit@v0.1.0` and
  standalone examples (`fibonacci.goose`, `wasi_hello.goose`).

### Acyclic import graph (strict)

```text
types -> leb128, opcodes -> memory, table, stack -> module -> validate -> wasi -> interp -> instance
```

- Inside `gosling.goose` and `wasm/*.goose`: import `core` as `import core;`
  (never `import core from ".";` or `import core from "..";`, which creates a
  duplicate package root error or compiler crash).
- Inside `wasm/*.goose`: import sibling modules via `import .types;`,
  `import .memory;`, etc. (never `import wasm.types;`).
- Inside `tests/*_test.goose`: import only `import std;`,
  `import gosling from "..";`, and
  `import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";`. Do not add a
  separate `import core from "..";`.

## Canonical `core::` and `gosling::` primitives catalog

Do not re-implement UTF-8 validators, endian codecs, bit rotations, PRNGs,
clocks, LEB128 decoders, or IEEE-754 edge-case math. Reuse:

1. **UTF-8 (`core/bytes/utf8.goose`)**: `core::validate_utf8(data)`,
   `core::is_pure_ascii(data)`.
2. **Endian and bitwise (`core/math/bits.goose`)**:
   `core::read_le_u16/u24/u32/u64(data, off)`,
   `core::read_be_u16/u24/u32/u64(data, off)`,
   `core::write_le_u16/u32/u64`, `core::write_be_u16/u32/u64`,
   `core::rotl32/rotr32/rotl64/rotr64`, `core::bswap16/32/64`.
3. **Math and PRNG (`core/math/{ct,arithmetic,random}.goose`)**:
   `core::mul_wide_u64`, `core::add_sat_u32/u64/i64`,
   `core::sub_sat_u32/u64/i64`, `core::mul_sat_u32/u64`, `core::shl_sat_u64`,
   `core::WyRand`, `core::new_wyrand(seed)`, `core::next_u32(rng)`,
   `core::next_u64(rng)`.
4. **Clocks (`core/time/clock.goose`)**: `core::monotonic_now().nanos`,
   `core::wall_now_ns()`.
5. **Public runtime lifecycle (`wasm/{validate,instance,wasi}.goose`)**:
   - `var mod = gosling::Module { .. };`
   - `let err = gosling::parse_module(mod, raw_wasm, limits);`
   - `var inst = gosling::Instance { .. };`
   - `gosling::wasi_set_stdin` / `wasi_add_arg` / `wasi_add_env` /
     `wasi_set_deterministic_rng` (preserved across `instantiate`)
   - `let trap = gosling::instantiate(inst, mod, limits);`
   - `let results, trap = gosling::call(inst, mod, "export", args[..]);`
   - `gosling::set_fuel(inst, n)`, `gosling::remaining_fuel(inst)`,
     `gosling::captured_stdout(inst)`, `gosling::captured_stderr(inst)`.

## Goose language rules and compiler idioms

### 1. Data-stack memory model and size classes

- Goose has no heap allocator, GC, reference counting, destructors, or lifetime
  annotations. Memory lives on the native call stack, static data, and
  compile-time **data stacks**.
- Three size classes:
  - **Fixed** (compile-time size): scalars, `T[k]`, `T[..k]`, fixed structs,
    `T&`, `T[:]`, fixed enums.
  - **Variable** (construction-time size, frozen): `T[]`, `T[varint]`, `T[..]`.
  - **Resizable** (growable on a data stack): `T[>..]` (grow-only; references
    into it remain valid across pushes) and `T[>..<]` (grow-shrink). Ordinary
    structs may have at most one resizable field as their **final field**
    (`Memory`, `Table`, `ValueStack`, `ControlStack`, `CallStack`,
    `LocalStorage`).
- **Root owners (`root struct`)**: Structs owning multiple independently
  growable fields (`Module`, `Instance`) must be `root struct`. They live only
  in local or global variables and are passed by reference (`Module&`,
  `const Module&`, `Instance&`). Never return a `root struct` by value.

### 2. References, copies, arithmetic, and `checkfree fn`

- References (`T&`) and nullable references (`T?`, narrowed via `if x`,
  `guard x`, `while x`, `assert(x)`) are transparent. Use `.=` to bind or
  rebind a reference and `.==` / `.!=` for identity.
- Fixed-size values copy implicitly on `=` and in `for x in xs`. Use
  `for &x in xs` to mutate elements or borrow slices that outlive an iteration.
  Non-fixed values (`T[>..]`) alias on `var b = a;`; write `copy(a)` to copy.
- Arithmetic has no implicit cross-width promotion. Unsigned overflow wraps;
  **signed overflow aborts in `--debug` builds**.
- **Goose `%` is Euclidean (`-7 % 3 == 2`)**: Never use Goose `/` or `%`
  directly for Wasm `i32/i64.div_s` or `rem_s` (which truncate toward zero:
  `-7 rem_s 3 == -1`). Always route signed Wasm division/remainder through
  unsigned magnitude arithmetic (`wasm_div_rem_i32_s`, `wasm_div_rem_i64_s`).
- Narrowing and bit-reinterpretation require `as` (checked in debug) or `as!`
  (unchecked). Use `as!` for two's-complement narrowing (`0xFF as! i8`), and
  omit redundant widening casts (`u32` -> `u64` / `i64` widens implicitly in
  many positions; keep `goose check` at 0 warnings).
- `checkfree fn` turns any uneliminated bounds check into a compile error
  (`goose check --stats` / `--bce-lines`).
- Extern syntax (Goose §7.10):
  `extern fn native_os_random(dst: u8[:]) -> i32 = "gosling_os_random";`
  (never deprecated prefix `extern "sym" fn`).

### 3. Verified Goose compiler idioms and anti-hallucination rules

- **Zero integer suffixes or `usize`/`isize`**: `1u64`, `0xFFu32`, `usize`, and
  `isize` do not exist. Slice `.len` and indexing use `i64`.
- **Built-in `min(a, b)` and `max(a, b)`**: Use `min` and `max` from `std`
  instead of ternary clamping to keep `EffCC` and `G-CRAP` low.
- **`clz(u32)` width quirk**: Goose built-in `clz` returns a 64-bit leading-zero
  count, so 32-bit Wasm `i32.clz(u)` must compute
  `if u == 0 { 32 } else { (clz(u) - 32) as! u32 }`.
- **Generic trailing blocks (`<T, F>`)**: Function values are compile-time only;
  pass callbacks as a generic parameter `F`.
- **Slice caret (`^k`) vs element indexing**: `^k` (`len - k`) works only in
  slice bounds (`s[..^1]`). Single-element end indexing uses `s[s.len - 1]`.
- **Transactional rollback (`defer` pattern)**: Protect cursor mutations and
  WASI output buffers with a `committed` guard:
  ```goose
  let saved_cursor = cursor;
  var committed = false;
  defer if !committed { cursor = saved_cursor; };
  // ... early failure paths roll back automatically ...
  committed = true;
  return true;
  ```
- **`print` spacing**: `print(a, b)` concatenates arguments without spaces;
  pass explicit `" "` separators (`print("n = ", n, "\n")`).

See [`.agents/AGENTS.md`](file:///.agents/AGENTS.md) for Part 2.
