# Architecture

`gosling` is a sandboxed WebAssembly 1.0/2.0 virtual machine and WASI Preview 1
runtime written in Goose with a C11 math and OS entropy shim. It defines two
top-level namespaces: `core` (`core.goose`) and `gosling` (`gosling.goose`).

## Memory and execution model

`gosling` separates immutable compiled module blueprints from mutable sandbox
state using `root struct` owners:

- `Module` (`wasm/module.goose`) stores the raw binary, type signatures,
  function descriptors, local declarations, compiled 8-byte register IR
  (`IrInstr[>..<]`), deduplicated 64-bit constants (`const64`), `br_table`
  target spans, imports, exports, and segment metadata in resizable data-stack
  arrays.
- `Instance` (`wasm/state.goose`) owns mutable linear memory (`Memory`), up to
  four reference tables (`tbl`, `tbl1`, `tbl2`, `tbl3`), runtime globals, the
  flat register file (`regs: u64[>..]`, plus lazy `v128_hi: u64[>..]` only when
  a module uses SIMD), compact call frames (`FastCallFrame[>..]`), per-instance
  segment drop flags, and WASI state (`WasiContext`).
- `ExternRefTable` (`wasm/state.goose`) is an optional host-side generational
  handle table mapping opaque `u32` Wasm `externref` handles (`(gen << 16) |
  idx`, never colliding with `0` or `REF_NULL_BITS`) to 64-bit host tags.

Every growth operation checks explicit ceilings configured in `SandboxLimits`
(memory pages, table size, call depth, stack depth, local slots, and instruction
fuel). Exceeding a limit returns a `WasmError` during parsing/validation or a
`TrapCode` during execution rather than silently truncating or panicking.

## Ingress pipeline: decode, validate, and lower to register IR

Raw WebAssembly bytes pass through two ingress gates before execution:

1. `decode_module` (`wasm/decode.goose`) validates `\0asm` magic, version `1`,
   monotonic section order (sections 1 to 12 including Wasm 2.0 `DataCount`),
   exact section sizes, UTF-8 names, and unique export names into `Module`
   (`wasm/module.goose`).
2. `validate_module` (`wasm/validate.goose`, `wasm/ir_builder.goose`,
   `wasm/compile_ctrl.goose`, `wasm/compile_numeric.goose`,
   `wasm/compile_ops.goose`) runs a single-pass W3C Section 3 type-checking
   validator and register-machine IR compiler over every function body:
   - Enforces concrete `ValType` matching across all numeric, memory, control,
     call, reference, bulk (`0xFC`), and SIMD (`0xFD`) instructions, including
     polymorphic unreachable stacks and exact frame heights at `else` and `end`.
   - Compiles Wasm stack bytecode into fixed 8-byte `IrInstr` instructions
     (`imm: u32`, `op: IrOp`, `r0/r1/r2: u8`) with constant folding,
     compare-and-branch fusion, loop counter superinstructions, and basic-block
     fuel aggregation.
   - Functions with `<= 192` locals keep all locals and expression temporaries
     inside a 256-slot frame slice (`regs[fp..fp + 256]`) so Goose BCE elides
     register bounds checks at compile time. Functions with `> 192` locals (up
     to `SandboxLimits.max_locals_per_fn`) transparently switch to `ext_locals`
     mode, placing temporaries in `0..255` and locals at `fp + 256 + idx` via
     cold `LocalGetExt`, `LocalSetExt`, and `CallExt` instructions without
     adding overhead to the hot loop.

## Caller-controlled Sans-IO execution

Execution is decoupled from WASI and host policies via `ExecState` and
`gosling::step(inst, mod, exec) -> StepEvent`:

- `run_ir_loop` (`wasm/interp.goose`) executes hot scalar, branch, memory, and
  internal call IR instructions in a tight register-machine loop and exits cleanly
  to `step()` on completion, traps, out-of-fuel, frame growth, or cold
  instructions.
- `step()` (`wasm/exec.goose`) handles cold instructions (`CallImport`,
  `CallIndirect`, `CallExt`, `LocalGetExt`, `LocalSetExt`, `MemoryGrow`,
  `TableGet`, `TableSet`, `BulkOp`, `ConvCold`, float unary/min/max, and v128
  SIMD) and yields control back to the caller as a `StepEvent`:
  - `StepKind.Done` / `StepKind.Trap`: execution finished or trapped.
  - `StepKind.HostCall`: pauses on any imported function (`import_idx`,
    `args_base`), allowing arbitrary custom host bindings (DOM, WebGPU, WASI,
    or RPC) without modifying the VM.
  - `StepKind.OutOfFuel`: pauses at an exact resumable `pc`; the caller can
    refill `exec.fuel` and call `step()` again for cooperative scheduling.
  - `StepKind.MemoryGrow`: when `intercept_grow` is enabled, lets the host
    approve, cap, or deny linear memory growth before resuming.
- `begin_export_call` and `finish_export_call` (`wasm/instance.goose`) accept
  explicit `base_fp` and `base_csp` offsets so host callbacks can run re-entrant
  `Wasm -> Host -> Wasm` calls on the same `Instance`.
- `gosling::call` is a thin default WASI Preview 1 driver built directly on
  `begin_export_call` + `step` + `dispatch_import_regs` + `finish_export_call`.

## Module layout

`core.goose` provides minimal shared utilities:

- `core/bytes/utf8.goose`: RFC 3629 UTF-8 validator with SWAR ASCII fast paths.
- `core/math/`: constant-time bit helpers, endian readers, bit rotations
  (`rotl`, `rotr`), and WyRand PRNG for optional deterministic WASI randomness.
- `core/time/clock.goose`: monotonic and wall-clock nanosecond timestamps.

`gosling.goose` assembles the WebAssembly runtime:

- `wasm/types.goose`: value types (`ValType`), runtime values (`Val`),
  `SandboxLimits`, `FuncType`, `TrapCode`, `WasmError`, and C shim extern
  declarations.
- `wasm/opcodes.goose`: W3C WebAssembly 1.0 and 2.0 opcode constants (core,
  `0xFC`, and `0xFD` SIMD).
- `wasm/ir.goose`: 8-byte `IrInstr`, `IrOp` enum, `FastCallFrame`, and
  `BrTableDesc`.
- `wasm/leb128.goose`: 32-bit and 64-bit signed and unsigned LEB128 codecs with
  canonical overflow and sign-extension checks.
- `wasm/memory.goose`: page-bounded linear memory with 64-bit effective address
  checks (`(base as u64) + offset`), little-endian loads and stores, and bulk
  memory operations.
- `wasm/table.goose`: function and extern reference table storage with
  `table.get`, `table.set`, `table.grow`, `table.init`, `table.copy`, and
  `table.fill`.
- `wasm/stack.goose`: limit-bounded `ValueStack` bridge for stack-style tests.
- `wasm/module.goose`: `root struct Module`, item descriptors, and export
  lookup.
- `wasm/decode.goose`: Wasm 1.0/2.0 binary section decoders and `decode_module`.
- `wasm/ir_builder.goose`: `CompState`, native resizable operand/control stacks
  (`VSlot[>..<]`, `CompCtrl[>..<]`), polymorphic unreachable validation, and
  O(1) intrusive jump fixups.
- `wasm/compile_ctrl.goose`: structured control-flow lowering (`block`, `loop`,
  `if`/`else`/`end`, `br`, `br_if`, `br_table`) and compare-branch / loop
  superinstruction fusion.
- `wasm/compile_numeric.goose`: strictly-typed scalar `i32`/`i64`/`f32`/`f64`
  arithmetic, comparisons, constant folding, and conversions.
- `wasm/compile_ops.goose`: calls, locals, globals, tables, refs, memory, `0xFC`
  bulk memory/table, and `0xFD` SIMD lowering.
- `wasm/validate.goose`: top-level single-pass `validate_function`,
  `validate_module`, and `parse_module` driver.
- `wasm/state.goose`: `Instance`, `ExecState`, `StepEvent`, `ExternRefTable`,
  multi-table dispatch (`inst_table_*`), and signed truncation/div helpers.
- `wasm/interp_cold.goose`: WASI Preview 1 register dispatch, extended-frame
  initialization, float unary/min/max, saturating/trapping conversions, bulk
  memory/table execution, and 128-bit SIMD kernels.
- `wasm/interp.goose`: hot `run_ir_loop` register-machine interpreter kernel.
- `wasm/exec.goose`: Sans-IO `begin_call` / `step` / `step_exec`, JIT/interp
  bridge, cold call/table/ext-local handlers, `execute_ir_entry`, and
  `execute_function`.
- `wasm/jit_x64.goose`, `wasm/jit_emit.goose`, `wasm/jit_ops.goose`,
  `wasm/jit_branch.goose`, `wasm/jit.goose`: opt-in x86-64 SSE2 baseline JIT
  compiler (`JitModule`, `jit_compile_module`, `jit_step`, `jit_call`,
  `jit_free`) lowering `Module.ir` into strict W^X RX native code with
  `RUN_COLD` / `OutOfFuel` / `HostCall` bailout to `step_exec`.
- `wasm/instance.goose`: `instantiate`, `instantiate_with_globals`, fuel
  helpers, `begin_export_call`, `finish_export_call`, `call`, and
  memory/global/output inspection helpers.
- `wasm/wasi.goose`: sandboxed WASI Preview 1 host calls with strict file
  descriptor validation, atomic `defer` rollback on `fd_read`/`fd_write` faults,
  OS CSPRNG `random_get`, `args_get`/`environ_get` serialization, and
  fail-closed `NOSYS` for sockets and `poll_oneoff`.
- `shim/simd.c`: C11 memory copy/fill/init helpers, exact IEEE-754 unary and
  min/max operations, trapping and saturating float-to-int conversions, and OS
  CSPRNG bindings.
- `shim/jit.c`: strict W^X (`RW -> RX`) executable page allocator
  (`VirtualAlloc`/`VirtualProtect` on Windows, `mmap`/`mprotect` on POSIX) and
  x86-64 Win64/SysV ABI trampoline.

## Data flow and instantiation

Instantiating a validated module via `gosling::instantiate` or
`gosling::instantiate_with_globals`:

1. Verifies `mod.validated` and resets fuel counters and captured stdout/stderr
   while preserving host-configured stdin, args, env, and RNG mode on
   `inst.wasi`.
2. Allocates linear memory and up to four tables (`0..3`) under `limits`,
   failing closed if any module minimum exceeds `limits`.
3. Binds host-provided values for imported globals (validating `ValType` match)
   and resolves constant and `global.get` initializers for internal globals.
4. Copies active data and element segments (targeting `seg.table_idx`) once with
   bounds checks and marks active/declarative segments as dropped on `inst`
   without mutating `mod`.
5. Executes the module `start` function when present.
