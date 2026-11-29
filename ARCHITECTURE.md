# Architecture

`gosling` is a sandboxed WebAssembly 1.0, 2.0, and 3.0 (zero-GC proposals)
virtual machine, multi-module linker, baseline x86-64 JIT compiler, and Sans-IO
WASI Preview 1 runtime written in Goose with C11 math, OS entropy, and strict
W^X shims. It exposes a single top-level namespace: `gosling` (`gosling.goose`),
keeping internal `core/` utilities inside `namespace gosling` so it composes
without namespace collisions alongside sibling Goose libraries.

**Scope boundary (zero-GC)**: `gosling` implements the full W3C WebAssembly 1.0
and 2.0 core specifications (217/217 binary suites, 71,717/71,717 assertions,
including all 236 Fixed-Width 128-bit SIMD opcodes and multi-module linking)
plus all Wasm 3.0 zero-GC proposals (85/85 official W3C zero-GC binary suites,
9,956/9,956 assertions): Tail Calls, Multi-Memory, Wide Arithmetic, Extended
Constant Expressions, Relaxed SIMD (all 20 opcodes), Memory64 & Table64,
Exception Handling (`try_table`/`throw`/`throw_ref`/`exnref`/Section 13 `Tag`),
and Typed Function References (`call_ref`/`return_call_ref`/`ref.as_non_null`/
`br_on_null`/`br_on_non_null`, strict `(ref [null] $t)` subtyping, lexical
local definite assignment, and `0x4E` `rec` groups). WasmGC
(`struct`/`array`/`i31`/`anyref`/`nullref` managed heap types) is an explicit
non-goal for a zero-GC, data-stack-allocated runtime.

## Memory and execution model

`gosling` separates immutable compiled module blueprints and immutable RX JIT
buffers from mutable sandbox state using `root struct` owners (zero dynamic
heap allocation, zero GC, zero global signal handlers or `SIGSEGV`/`longjmp`
traps):

- `Module` (`wasm/module.goose`) stores the raw binary, type signatures,
  function descriptors, local declarations, exception tags (`TagItem[>..]`),
  zero-cost exception handler tables (`ExnHandler[>..]`), compiled 8-byte
  register IR (`IrInstr[>..<]`), deduplicated 64-bit constants (`const64`),
  `br_table` target spans, imports, zero-copy export name spans
  (`export_name_slice`), and segment metadata in resizable data-stack arrays.
- `JitModule` (`wasm/jit.goose`) owns an immutable strict W^X (`RW -> RX`)
  native x86-64 machine code buffer and PC-to-offset table compiled in O(N)
  linear time from a validated `Module`, safe to share across multiple
  `Instance` sandboxes.
- `Instance` (`wasm/state.goose`) owns up to 16 mutable linear memories (4 fast
  inline memories `mem..mem3` plus 12 extended descriptors in `ext_mems` backed
  by `ext_mem_bytes`), up to 256 reference tables (4 fast inline tables
  `tbl..tbl3` plus 252 extended descriptors in `ext_tbls` backed by
  `ext_tbl_elems`), runtime exception objects (`exn_objs`, `exn_vals`,
  `exn_vals_hi`), runtime globals, the flat register file (`regs: u64[>..]`,
  plus lazy `v128_hi: u64[>..]` only when a module uses SIMD), 12-byte call
  frames (`FastCallFrame[>..]`), per-instance segment drop flags, WASI context
  (`WasiContext`), and Sans-IO VFS (`WasiVfs`).
- `Linker` (`wasm/linker.goose`) links multiple validated modules over a
  caller-owned `(Module, Instance, JitModule)` store with zero-copy shared
  memories, tables, mutable globals, exception tags, and direct cross-module
  calls across both interpreter and JIT.
- `InstanceSnapshot` (`wasm/snapshot.goose`) captures a deep, reusable copy of
  all mutable instance state (all memories, all tables, exception objects,
  globals, segment drop flags, fuel, WASI metadata, and VFS state) for
  O(1)-amortized `restore_instance` and `fork_instance` without re-parsing or
  re-running `start`.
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
   monotonic section order (sections 1 to 13 including Wasm 2.0 `DataCount` and
   Wasm 3.0 `Tag`), exact section sizes, UTF-8 names (including custom section
   names), unique export names, Memory64 `limits` flags (`0x04`/`0x05`),
   extended constant expressions (`i32/i64` `add/sub/mul` + `global.get`), and
   multi-memory/multi-table metadata into `Module` (`wasm/module.goose`).
2. `validate_module` (`wasm/validate.goose`, `wasm/ir_builder.goose`,
   `wasm/compile_ctrl.goose`, `wasm/compile_numeric.goose`,
   `wasm/compile_ops.goose`, `wasm/compile_simd.goose`) runs a single-pass W3C
   Section 3 type-checking validator and register-machine IR compiler over every
   function body:
   - Enforces concrete `ValType` matching across all numeric, multi-memory
     (bit 6 `0x40` memarg + LEB128 `memidx`), Memory64 (`i64` offsets, loads,
     stores, `memory.size`/`grow`/`fill`/`copy`/`init`), structured control,
     exception handling (`try_table`, `throw`, `throw_ref`, `exnref`), tail
     calls (`return_call`, `return_call_indirect`, `return_call_ref`), typed
     function references (`call_ref`, `ref.as_non_null`, `br_on_null`,
     `br_on_non_null`), `0xFC` bulk memory/table and wide arithmetic
     (`i64.add128`, `sub128`, `mul_wide_s/u`), and `0xFD` SIMD (all 236 Wasm
     2.0 Fixed-Width SIMD opcodes plus all 20 Wasm 3.0 Relaxed SIMD opcodes),
     including polymorphic unreachable stacks and exact frame heights at `else`
     and `end`.
   - Emits zero-cost static `ExnHandler` intervals (`[start_pc, end_pc)`,
     `target_pc`, `tag_idx`, `dst_slot`, `kind`, nesting `depth`) for
     `try_table` so non-throwing paths execute zero extra instructions.
   - Compiles Wasm stack bytecode into fixed 8-byte `IrInstr` instructions
     (`imm: u32`, `op: IrOp`, `r0/r1/r2: u8`) with constant folding,
     compare-and-branch fusion, loop counter superinstructions, and basic-block
     fuel aggregation.
   - Functions with `<= 192` locals keep all locals and expression temporaries
     inside a 256-slot frame slice (`regs[fp..fp + 256]`) so Goose BCE elides
     register bounds checks at compile time (`0` kept library BCE checks).
     Functions with `> 192` locals (up to `SandboxLimits.max_locals_per_fn`)
     transparently switch to `ext_locals` mode via cold `LocalGetExt`,
     `LocalSetExt`, and `CallExt` instructions.

## Baseline x86-64 JIT backend

`jit_compile_module` (`wasm/jit.goose`) lowers validated `Module.ir` in a single
O(N) pass into strict W^X (`RW -> RX`) x86-64 machine code with runtime CPUID
feature detection (`SSE4.1`, `POPCNT`, and OS-enabled `AVX` via `OSXSAVE` +
`XGETBV` in `shim/jit.c`). Both **Windows x86-64 (Win64 ABI)** and **Linux
x86-64 (System V AMD64 ABI)** are verified against the official W3C spec suites
(**302/302 binary suites, 81,673/81,673 assertions**, `parity_diffs=0`).
Non-x86-64 targets (such as ARM64) report `gosling_jit_is_supported() == 0` and
fall back transparently to the register-IR interpreter.

- **Native hardware RSB call/ret and inline branch-to-return fast path**
  (`wasm/jit_emit.goose`, `wasm/jit_branch.goose`): internal Wasm calls execute
  native `call rel32` / `ret` with a single-compare combined call-stack and
  native-depth guard (`min(frames_len, base_csp + 512)`). The prologue pushes a
  `&slow_ret1` sentinel return address (`rsp % 16 == 0` on both Win64 and
  SysV), making `Ret1` and `RetI32Add` branch-free. Conditional branches
  targeting `Ret1`/`RetI32Add` emit inline tail-duplicated returns directly
  from cached registers (avoiding dirty-register flushes and store-to-load
  forwarding stalls while preserving bit-exact `OutOfFuel` semantics). Deeper
  recursion or any `RUN_COLD`/`OutOfFuel` exit (including `Throw`/`ThrowRef`)
  lazily materializes native frames into `Instance.fast_frames` via
  `flush_native_stub`.
- **Exception handler leader marking** (`wasm/jit.goose`): `jit_build_leader_bits`
  marks every `ExnHandler.target_pc` as a basic-block leader so register caches
  flush cleanly and catch resume targets can be entered directly after
  cross-frame unwinding.
- **Basic-block GPR/XMM register cache** (`wasm/jit_regcache.goose`): O(1)
  bitmask LRU cache across 6 GPRs (`rsi`, `rdi`, `r8..r11`) and 8 XMMs
  (`xmm2..xmm9`, with Win64 `xmm6..xmm9` saved and restored in the prologue and
  epilogue) eliminating redundant `[r12 + vreg*8]` traffic and preserving exact
  cache flushing on every branch, leader, and post-cold resume PC.
- **Non-destructive AVX scalar FP and native unary/bitcount ops**
  (`wasm/jit_x64.goose`, `wasm/jit_ops.goose`, `wasm/jit_branch.goose`): emits
  3-operand VEX-128 scalar FP (`vaddsd`/`vsubsd`/`vmulsd`/`vdivsd`/`vsqrtsd`,
  `vucomisd`, plus `vzeroupper` at entry/exit) while keeping exact two-rounding
  IEEE-754 semantics (no hardware FMA). Also emits native `popcnt` (CPUID
  `POPCNT`), `abs`/`neg`/`sqrt`/`copysign` (SSE2/AVX), and
  `ceil`/`floor`/`trunc`/`nearest` (`roundss`/`roundsd`, CPUID `SSE4.1`).
- **Single-entry inner-loop promotion, 32-byte alignment, and bounds hoisting**
  (`wasm/jit_loop.goose`, `wasm/jit_x64.goose`): O(N) loop detector that pins
  hot loop-resident GPR and XMM registers in a preheader, aligns promoted loop
  headers (`hot_off`) to 32-byte boundaries with canonical Intel SDM multi-byte
  NOPs, hoists monotonic linear-memory bounds checks out of counted loops,
  emits out-of-line loop exit stubs, and branches directly to `hot_off` on
  back-edges.
- **Full Sans-IO parity**: `jit_step` shares `step_exec` (`wasm/exec.goose`)
  with the interpreter, yielding identical `HostCall`, `OutOfFuel`,
  `MemoryGrow`, `Trap`, and `Done` events with bit-exact result and fuel parity.

## Caller-controlled Sans-IO execution and host embedding

Execution is decoupled from WASI, OS filesystems, and host policies via
`ExecState` and `step()` / `jit_step() -> StepEvent`:

- `run_ir_loop` (`wasm/interp.goose`) executes hot scalar, branch, memory, and
  internal call IR instructions in a tight register-machine loop and exits
  cleanly to `step_exec()` on completion, traps, out-of-fuel, frame growth, or
  cold instructions.
- `step_exec()` (`wasm/exec.goose`) dispatches cold instructions (`CallImport`,
  `CallIndirect`, `ReturnCall`, `ReturnCallIndirect`, `CallRef`,
  `ReturnCallRef`, `RefAsNonNull`, `Throw`, `ThrowRef`, `CallExt`,
  `LocalGetExt`/`LocalSetExt`, `MemoryGrow`, `MemoryGrow64`, multi-memory
  `MemLoadIdx`/`MemStoreIdx`/`MemorySizeIdx`/`MemoryGrowIdx`, Memory64
  `MemLoad64`/`MemStore64`, `TableGet`/`TableSet`, `BulkOp`, `WideArith`,
  `ConvCold`, float unary/min/max, and `v128` SIMD/Relaxed SIMD) and yields
  `StepEvent`:
  - `StepKind.Done` / `StepKind.Trap`: execution finished or trapped.
  - `StepKind.HostCall`: pauses on any imported function (`import_idx`,
    `args_base`), enabling custom host bindings without modifying the VM.
  - `StepKind.OutOfFuel`: pauses at an exact resumable `pc` for cooperative
    scheduling.
  - `StepKind.MemoryGrow`: when `intercept_grow` is enabled, lets the host
    approve, cap, or deny linear memory growth on any memory index before
    resuming.
- `HostRouter` & `HostBindingTable` (`wasm/host.goose`): pre-resolves module
  imports to integer host handler IDs at instantiation time (O(1) array lookup
  per `HostCall`, zero per-call string scanning) with `checkfree` typed
  argument/return and guest memory helpers.
- `WasiVfs` (`wasm/vfs.goose`): 100% Sans-IO in-memory preopened directory and
  file descriptor table implementing 11 WASI Preview 1 filesystem syscalls
  (`fd_prestat_get`, `fd_prestat_dir_name`, `path_open`, `fd_read`, `fd_write`,
  `fd_seek`, `fd_tell`, `fd_close`, `fd_filestat_get`, `path_filestat_get`,
  `fd_readdir`) with strict path-traversal rejection, read-only mount guards,
  and per-VFS byte quotas.
- `begin_export_call` and `finish_export_call` (`wasm/instance.goose`) accept
  explicit `base_fp` and `base_csp` offsets so host callbacks can run re-entrant
  `Wasm -> Host -> Wasm` calls on the same `Instance`.

## Module layout

`core/` provides minimal shared utilities inside `namespace gosling`:

- `core/bytes/utf8.goose`: RFC 3629 UTF-8 validator with SWAR ASCII fast paths.
- `core/math/`: constant-time bit helpers, endian readers, bit rotations
  (`rotl`, `rotr`), and WyRand PRNG for optional deterministic WASI randomness.
- `core/time/clock.goose`: monotonic and wall-clock nanosecond timestamps.

`gosling.goose` assembles `core/` and the WebAssembly runtime:

- `wasm/types.goose`: value types (`ValType` including `V128` and `ExnRef`),
  runtime values (`Val`), `SandboxLimits`, `Limits` (32-bit and Memory64),
  `FuncType`, `TrapCode`, `WasmError`, and C shim extern declarations.
- `wasm/opcodes.goose`: W3C WebAssembly 1.0, 2.0, and 3.0 opcode constants
  (core, exception handling, typed funcrefs, tail calls, `0xFC` bulk + wide
  arithmetic, and `0xFD` Fixed-Width + Relaxed SIMD).
- `wasm/ir.goose`: 8-byte `IrInstr`, `IrOp` enum, 12-byte `FastCallFrame`, and
  `BrTableDesc`.
- `wasm/leb128.goose`: 32-bit and 64-bit signed and unsigned LEB128 codecs with
  canonical overflow and sign-extension checks.
- `wasm/memory.goose`: page-bounded linear memory with 64-bit effective address
  checks (`(base as u64) + offset`), little-endian loads and stores, and bulk
  memory operations.
- `wasm/table.goose`: function, extern, and exception reference table storage
  with `table.get`, `table.set`, `table.grow`, `table.init`, `table.copy`, and
  `table.fill`.
- `wasm/stack.goose`: limit-bounded `ValueStack` bridge for stack-style tests.
- `wasm/module.goose`: `root struct Module`, item descriptors (`TagItem`,
  `ExnHandler`), extended constant expression evaluator, and zero-copy export
  lookup (`export_name_slice`).
- `wasm/decode.goose`: Wasm 1.0/2.0/3.0 binary section decoders (sections 1 to
  13) and `decode_module`.
- `wasm/ir_builder.goose`: `CompState`, native resizable operand/control stacks
  (`VSlot[..256]`, `CompCtrl[>..<]`), polymorphic unreachable validation,
  Memory64 memarg decoding, and O(1) intrusive jump and catch fixups.
- `wasm/compile_ctrl.goose`: structured control-flow lowering (`block`, `loop`,
  `if`/`else`/`end`, `try_table`, `br`, `br_if`, `br_table`, `br_on_null`,
  `br_on_non_null`) and compare-branch / loop superinstruction fusion.
- `wasm/compile_numeric.goose`: strictly-typed scalar `i32`/`i64`/`f32`/`f64`
  arithmetic, comparisons, constant folding, and conversions.
- `wasm/compile_ops.goose`: calls, tail calls (`return_call*`), typed function
  references (`call_ref`, `return_call_ref`, `ref.as_non_null`), exceptions
  (`throw`, `throw_ref`), locals, globals, tables, refs, multi-memory, and
  Memory64 lowering.
- `wasm/compile_simd.goose`: `0xFC` bulk/table/wide-arithmetic and `0xFD`
  Fixed-Width (236 ops) + Relaxed SIMD (20 ops) decoder, validator, and IR
  lowering.
- `wasm/validate.goose`: top-level single-pass `validate_function`,
  `validate_module`, and `parse_module` driver.
- `wasm/state.goose`: `Instance`, `ExecState`, `StepEvent`, `ExternRefTable`,
  `ExnObject`, multi-memory (`inst_memory_*`, 16 memories) and multi-table
  (`inst_table_*`, 256 tables) dispatch, and signed truncation/div helpers.
- `wasm/simd_exec.goose`: 128-bit `v128` execution kernels covering all 236
  Wasm 2.0 Fixed-Width SIMD opcodes and all 20 Wasm 3.0 Relaxed SIMD opcodes.
- `wasm/interp_cold.goose`: WASI Preview 1 register dispatch, tail-call frame
  reuse, multi-memory and Memory64 cold ops, float unary/min/max, conversions,
  bulk ops, and 128-bit wide arithmetic.
- `wasm/interp.goose`: hot `run_ir_loop` register-machine interpreter kernel.
- `wasm/exec.goose`: Sans-IO `begin_call` / `step` / `step_exec`, JIT/interp
  bridge, cold call/call_ref/throw/table/ext-local handlers, `execute_ir_entry`,
  and `execute_function`.
- `wasm/jit_x64.goose`, `wasm/jit_regcache.goose`, `wasm/jit_loop.goose`,
  `wasm/jit_emit.goose`, `wasm/jit_ops.goose`, `wasm/jit_branch.goose`,
  `wasm/jit.goose`: baseline x86-64 SSE2/SSE4.1/POPCNT/AVX JIT compiler
  (`JitModule`, `jit_compile_module`, `jit_step`, `jit_call`, `jit_free`).
- `wasm/linker.goose`: multi-module `Linker` merging validated modules over a
  unified `(Module, Instance, JitModule)` store with cross-module function,
  memory, table, global, and exception tag linking.
- `wasm/instance.goose`: `instantiate`, `instantiate_with_globals`, fuel
  helpers, `begin_export_call`, `finish_export_call`, `call`, and
  memory/global/output inspection helpers.
- `wasm/host.goose`: `HostRouter`, `HostBindingTable`, and `checkfree` host
  argument, result, and guest memory helpers.
- `wasm/snapshot.goose`: `InstanceSnapshot`, `snapshot_instance`,
  `restore_instance`, and `fork_instance` across all memories, tables,
  exception objects, globals, WASI, and VFS state.
- `wasm/wasi.goose` & `wasm/vfs.goose`: sandboxed WASI Preview 1 host calls
  (stdio, clocks, OS CSPRNG, args, env, `proc_exit`) plus Sans-IO in-memory
  virtual filesystem (`WasiVfs`).
- `shim/simd.c`: C11 memory copy/fill/init helpers, exact IEEE-754 unary and
  min/max operations, trapping and saturating float-to-int conversions, and OS
  CSPRNG bindings.
- `shim/jit.c`: strict W^X (`RW -> RX`) executable page allocator
  (`VirtualAlloc`/`VirtualProtect` on Windows, `mmap`/`mprotect` on POSIX) and
  x86-64 Win64/SysV ABI trampoline.

## Examples, CLI, and conformance tooling

- `examples/gosling_cli.goose`: standalone CLI (`inspect`, `run`, `--jit`,
  `--fuel`, `--max-pages`, `--arg`, `--env`, `--dir`, `--func`).
- `examples/proxy_wasm_edge.goose`: zero-allocation-per-request Proxy-Wasm HTTP
  edge filter host running a real `clang -O2` `.wasm` module with `HostRouter`,
  `MemoryGrow` interception, and `OutOfFuel` DoS isolation.
- `tools/run_spec_tests.py` + `tests/spec_runner.goose`: official W3C
  WebAssembly 1.0, 2.0, and 3.0 (zero-GC) JSON+Wasm conformance harness running
  all 302 binary suites (217 Wasm 1.0+2.0 + 85 Wasm 3.0 zero-GC, including all
  58 SIMD suites and all 15 multi-module linking suites) in both Interpreter
  and JIT with bit-exact parity checking.
- `tools/build_workloads.py`: reproducible C (`clang --target=wasm32 -O2`) and
  Rust (`rustc --target wasm32-wasip1`) workload builder embedded in
  `examples/workloads_data.goose`.
