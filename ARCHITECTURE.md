# Architecture

`gosling` is a sandboxed WebAssembly virtual machine and WASI Preview 1 runtime
written in Goose with a C11 math and OS entropy shim. It defines two top-level
namespaces: `core` (`core.goose`) and `gosling` (`gosling.goose`).

## Memory and execution model

`gosling` separates immutable module blueprints from mutable sandbox state using
two `root struct` owners:

- `Module` (`wasm/module.goose`) stores the raw binary, type signatures,
  function descriptors, local declarations, precomputed `jump_table`, imports,
  exports, and segment metadata in resizable data-stack arrays (`T[>..]`).
- `Instance` (`wasm/interp.goose`) owns mutable linear memory (`Memory`), the
  reference table (`Table`), runtime globals, per-instance segment drop flags,
  WASI state (`WasiContext`), and the four execution stacks (`ValueStack`,
  `ControlStack`, `CallStack`, `LocalStorage`).

Every growth operation checks explicit ceilings configured in `SandboxLimits`
(memory pages, table size, call depth, stack depth, local slots, and instruction
fuel). Exceeding a limit returns a `WasmError` during parsing or a `TrapCode`
during execution rather than silently truncating or panicking.

Raw WebAssembly bytes pass through two ingress gates before execution:

1. `decode_module` validates magic, version, monotonic section order (sections 1
   to 12 including Wasm 2.0 `DataCount`), exact section sizes, UTF-8 names, and
   unique export names.
2. `validate_module` scans every function body once, rejects unknown opcodes,
   out-of-range indices, immutable global writes, excessive load/store
   alignments, and unbalanced control blocks, and populates `Module.jump_table`
   in ascending `src_ip` order.

## Module layout

`core.goose` provides minimal shared utilities:

- `core/bytes/utf8.goose`: RFC 3629 UTF-8 validator with SWAR ASCII fast paths.
- `core/math/`: constant-time bit helpers, endian readers, bit rotations
  (`rotl`, `rotr`), and WyRand PRNG for optional deterministic WASI randomness.
- `core/time/clock.goose`: monotonic and wall-clock nanosecond timestamps.

`gosling.goose` assembles the WebAssembly runtime:

- `wasm/types.goose`: value types (`ValType`), runtime values (`Val`),
  `SandboxLimits`, `FuncType`, `JumpEntry`, `TrapCode`, `WasmError`, and C shim
  extern declarations.
- `wasm/opcodes.goose`: W3C WebAssembly 1.0 and 2.0 opcode constants (core,
  `0xFC`, and `0xFD` SIMD).
- `wasm/leb128.goose`: 32-bit and 64-bit signed and unsigned LEB128 codecs with
  canonical overflow and sign-extension checks.
- `wasm/memory.goose`: page-bounded linear memory with 64-bit effective address
  checks (`(base as u64) + offset`), little-endian loads and stores, and bulk
  memory operations.
- `wasm/table.goose`: function and extern reference table storage with
  `table.get`, `table.set`, `table.grow`, `table.init`, `table.copy`, and
  `table.fill`.
- `wasm/stack.goose`: limit-bounded `ValueStack`, `ControlStack`, `CallStack`,
  and `LocalStorage`.
- `wasm/module.goose`: binary module decoder and `root struct Module`.
- `wasm/validate.goose`: single-pass bytecode validator, `JumpEntry` table
  builder, binary search lookup (`find_jump_entry`), and public `parse_module`.
- `wasm/wasi.goose`: sandboxed WASI Preview 1 host calls with strict file
  descriptor validation, atomic `defer` rollback on `fd_read`/`fd_write` faults,
  OS CSPRNG `random_get`, real `args_get`/`environ_get` serialization, and
  fail-closed `NOSYS` for sockets and `poll_oneoff`.
- `wasm/interp.goose`: stackless bytecode interpreter (`root struct Instance`),
  fuel metering, `O(1)` structured branches via `ControlFrame` jump targets,
  truncated-toward-zero signed `div_s` and `rem_s`, full IEEE-754 `f32`/`f64`
  operations, reference ops, bulk ops, and 128-bit SIMD.
- `wasm/instance.goose`: `instantiate`, fuel helpers (`set_fuel`,
  `remaining_fuel`), typed export invocation (`call`), and memory/output
  inspection helpers.
- `shim/simd.c`: C11 memory copy/fill/init helpers, unaligned little-endian
  readers/writers, exact IEEE-754 unary and min/max operations, trapping and
  saturating float-to-int conversions, and OS CSPRNG bindings.

## Data flow and instruction execution

Instantiating a validated module via `gosling::instantiate(inst, mod, limits)`:

1. Verifies `mod.validated` and resets execution stacks, fuel counters, and
   captured stdout/stderr while preserving host-configured stdin, args, env, and
   RNG mode on `inst.wasi`.
2. Allocates linear memory and table storage under `limits`, failing closed if
   the module minimum exceeds `limits`.
3. Resolves constant and `global.get` initializers for globals.
4. Copies active data and element segments once with bounds checks and marks
   active/declarative segments as dropped on `inst` without mutating `mod`.
5. Executes the module `start` function when present.

Calling an exported function via `gosling::call(inst, mod, export_name, args)`:

1. Resolves the export and checks argument count and `ValType` against
   `mod.types`.
2. Saves the initial `ValueStack` height with a `defer` rollback guard and
   pushes arguments.
3. Enters `execute_function`, which decrements `inst.fuel_remaining` on each
   instruction step when fuel is enabled and traps with `TrapCode.OutOfFuel` at
   zero.
4. Handles structured blocks (`block`, `loop`, `if`, `else`, `br`, `br_if`,
   `br_table`) with precomputed `else_ip` and `end_ip` offsets from
   `mod.jump_table`.
5. On any trap, `unwind_instance_to_depth` restores `call_stack`, `cs`, `vs`,
   and `locals` cleanly so subsequent calls on the same `Instance` remain safe.
6. On normal return, pops the declared result count into the caller's bounded
   `Val[..8]` buffer.
