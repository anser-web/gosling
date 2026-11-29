# Public embedder API

All public symbols live in `namespace gosling` (`import gosling`). Internal
compiler, IR, and x86-64 codegen modules under `wasm/` are implementation
details and are not part of the embedder contract.

All arenas (`Module`, `JitModule`, `Instance`, `InstanceSnapshot`, `Linker`,
`ExternRefTable`) are caller-owned `root struct` values. Callers allocate them
on the local stack or inside a parent `root struct` and pass them by reference.

## 1. Values, limits, and errors (`wasm/types.goose`)

- `SandboxLimits`: resource ceilings enforced at parse and execution time
  (`max_memory_pages`, `max_table_elements`, `max_functions`, `max_call_depth`,
  `max_value_stack`, `max_locals_per_fn`, `initial_fuel`, `enable_fuel`).
- `ValType`: `I32`, `I64`, `F32`, `F64`, `V128`, `FuncRef`, `ExternRef`,
  `ExnRef`.
- `Val` constructors and extractors:
  - `val_i32(v: i32)`, `val_u32(v: u32)`, `val_i64(v: i64)`, `val_u64(v: u64)`,
    `val_f32(v: f32)`, `val_f64(v: f64)`, `val_funcref(idx: u32)`,
    `val_externref(handle: u32)`, `val_null_ref(vt: ValType)` -> `Val`
  - `as_i32(v)`, `as_u32(v)`, `as_i64(v)`, `as_u64(v)`, `as_f32(v)`,
    `as_f64(v)`
- `WasmError` and `wasm_error_name(err)` for parse/validation errors;
  `TrapCode` (including `UncaughtException` and `NullReference`) and
  `trap_code_name(trap)` for runtime traps.

## 2. Module lifecycle, instantiation, and JIT (`wasm/validate.goose`, `wasm/instance.goose`, `wasm/jit.goose`)

```goose
fn parse_module(
    mod:         Module&,
    raw_bytes:   const u8[:],
    limits:      SandboxLimits = SandboxLimits { .. },
    for_linking: bool          = false,
) -> WasmError

fn instantiate(
    inst:   Instance&,
    mod:    const Module&,
    limits: SandboxLimits = SandboxLimits { .. },
) -> TrapCode

fn instantiate_with_globals(
    inst:           Instance&,
    mod:            const Module&,
    import_globals: const Val[:],
    limits:         SandboxLimits       = SandboxLimits { .. },
    overrides:      HostImportOverrides = HostImportOverrides { .. },
) -> TrapCode

fn call(
    inst:        Instance&,
    mod:         const Module&,
    export_name: const u8[:],
    args:        const Val[:],
) -> Val[..8], TrapCode

fn jit_compile_module(jit: JitModule&, mod: const Module&) -> bool
fn jit_free(jit: JitModule&)
fn jit_call(
    inst:        Instance&,
    mod:         const Module&,
    jit:         const JitModule&,
    export_name: const u8[:],
    args:        const Val[:],
) -> Val[..8], TrapCode
```

Inspection helpers:

- `set_fuel(inst: Instance&, fuel: u64)` /
  `remaining_fuel(inst: const Instance&) -> u64`
- `get_export_global(inst, mod, export_name) -> Val, bool`
- `get_memory_slice(inst, addr: u32, count: u32) -> const u8[:], bool`
- `get_memory_slice_idx(inst, mem_idx: u32, addr: u32, count: u32)` ->
  `const u8[:], bool`
- `captured_stdout(inst) -> const u8[:]` /
  `captured_stderr(inst) -> const u8[:]`

## 3. Sans-IO execution and re-entrancy (`wasm/instance.goose`, `wasm/exec.goose`, `wasm/jit.goose`, `wasm/state.goose`)

Use `begin_export_call`, `step` / `jit_step`, and `finish_export_call` to drive
a sandbox without blocking or giving the VM control of host I/O:

```goose
fn begin_export_call(
    inst:           Instance&,
    mod:            const Module&,
    export_name:    const u8[:],
    args:           const Val[:],
    exec:           ExecState&,
    base_fp:        i64  = 0,
    base_csp:       i64  = 0,
    intercept_grow: bool = false,
) -> FuncType, TrapCode

fn step(inst: Instance&, mod: const Module&, exec: ExecState&) -> StepEvent
fn jit_step(inst: Instance&, mod: const Module&, jit: const JitModule&, exec: ExecState&) -> StepEvent

fn finish_export_call(
    inst:    const Instance&,
    mod:     const Module&,
    ft:      FuncType,
    base_fp: i64 = 0,
) -> Val[..8], TrapCode
```

`StepEvent.kind` (`StepKind`) yields one of:

- `Done` / `Trap` (`ev.trap`): call finished or trapped.
- `OutOfFuel`: cooperative yield; top up `exec.fuel` and call `step` /
  `jit_step` again to resume.
- `HostCall` (`ev.import_idx`, `ev.args_base`): handle custom host imports via
  `HostBindingTable` or fall back to
  `dispatch_import_regs(inst, mod, ev.import_idx, ev.args_base)`.
- `MemoryGrow` (`ev.grow_mem_idx`, `ev.grow_delta`, `ev.grow_dst`): emitted when
  `intercept_grow = true`; write the approved previous page count or
  `0xFFFFFFFF` (deny) into `inst.regs[ev.grow_dst]`.

For re-entrant `Wasm -> Host -> Wasm` calls on the same `Instance`, pass
`base_fp = outer.base_fp + outer.fp + MAX_FRAME_SLOTS` and
`base_csp = outer.base_csp + outer.csp` to `begin_export_call`.

Generational `externref` handles (`ExternRefTable`):
`externref_alloc(t, host_tag) -> u32, bool`,
`externref_get(t, handle) -> u64, bool`,
`externref_free(t, handle) -> bool`.

## 4. Host router and guest memory ABI (`wasm/host.goose`)

Pre-resolve module imports once at link time for O(1) dispatch per `HostCall`:

```goose
fn host_router_reset(router: HostRouter&)
fn host_router_register(router: HostRouter&, module_name: const u8[:], field_name: const u8[:], handler_id: u32) -> bool
fn bind_module_imports(router: const HostRouter&, mod: const Module&, table: HostBindingTable&) -> i64, bool
fn host_lookup_handler(table: const HostBindingTable&, import_idx: u32) -> u32, bool
```

Bounds-checked (`checkfree`) register and memory helpers:

- Arguments: `host_arg_i32`, `host_arg_i64`, `host_arg_f32`, `host_arg_f64`
  `(inst, ev.args_base, idx) -> T, bool`
- Returns: `host_ret_i32`, `host_ret_i64`, `host_ret_f32`, `host_ret_f64`
  `(inst, ev.args_base, val, ret_idx = 0) -> bool`
- Memory: `guest_read_slice(inst, ptr, len) -> const u8[:], bool`,
  `guest_read_cstr(inst, ptr, max_len) -> const u8[:], bool`,
  `guest_write_bytes(inst, ptr, data) -> bool`

## 5. Snapshots and WASI / Sans-IO VFS (`wasm/snapshot.goose`, `wasm/wasi.goose`, `wasm/vfs.goose`)

```goose
fn snapshot_instance(snap: InstanceSnapshot&, inst: const Instance&) -> bool
fn restore_instance(inst: Instance&, snap: const InstanceSnapshot&) -> bool
fn fork_instance(dst: Instance&, src: const Instance&, limits: SandboxLimits = SandboxLimits { .. }) -> bool

fn wasi_set_stdin(ctx: WasiContext&, data: const u8[:]) -> bool
fn wasi_add_arg(ctx: WasiContext&, arg: const u8[:]) -> bool
fn wasi_add_env(ctx: WasiContext&, entry: const u8[:]) -> bool
fn wasi_set_deterministic_rng(ctx: WasiContext&, seed: u64)

fn vfs_reset(vfs: WasiVfs&)
fn vfs_add_preopen_dir(inst: Instance&, guest_path: const u8[:]) -> i32, bool
fn vfs_add_file(inst: Instance&, dir_fd: i32, rel_path: const u8[:], content: const u8[:], read_only: bool = true) -> bool
fn vfs_read_file(inst: const Instance&, dir_fd: i32, rel_path: const u8[:]) -> const u8[:], bool
```

## 6. Multi-module linking (`wasm/linker.goose`)

`Linker` links multiple modules parsed with `parse_module(src, bytes, limits,
for_linking = true)` over a caller-owned `(Module, Instance, JitModule)` store
with shared memories (up to 16), tables (up to 256), mutable globals, exception
tags, and direct cross-module calls in both interpreter and JIT:

```goose
fn linker_init(
    linker:        Linker&,
    mod:           Module&,
    inst:          Instance&,
    jit:           JitModule&,
    limits:        SandboxLimits = SandboxLimits { .. },
    with_spectest: bool          = false,
)

fn linker_register_host_func(
    linker:     Linker&,
    mod:        Module&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    params:     const ValType[:],
    results:    const ValType[:],
) -> u32, bool

fn linker_register_host_global(
    linker:     Linker&,
    mod:        Module&,
    inst:       Instance&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    val:        Val,
    is_mut:     bool,
) -> u32, bool

fn linker_register_host_table(
    linker:     Linker&,
    mod:        Module&,
    inst:       Instance&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    elem_type:  ValType,
    limits:     Limits,
) -> u32, bool

fn linker_register_host_memory(
    linker:     Linker&,
    mod:        Module&,
    inst:       Instance&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    limits:     Limits,
) -> u32, bool

fn linker_register_host_tag(
    linker:     Linker&,
    mod:        Module&,
    mod_name:   const u8[:],
    field_name: const u8[:],
    params:     const ValType[:],
) -> u32, bool

fn linker_instantiate(
    linker:    Linker&,
    mod:       Module&,
    inst:      Instance&,
    jit:       JitModule&,
    src:       const Module&,
    inst_name: const u8[:] = "",
    use_jit:   bool        = false,
) -> i64, TrapCode

fn linker_register(linker: Linker&, mod_slot: i64, reg_name: const u8[:]) -> bool

fn linker_call(
    linker:   Linker&,
    mod:      const Module&,
    inst:     Instance&,
    jit:      JitModule&,
    mod_slot: i64,
    field:    const u8[:],
    args:     const Val[:],
    use_jit:  bool,
    out_res:  Val[..32]&,
) -> TrapCode

fn linker_get_global(
    linker:   const Linker&,
    mod:      const Module&,
    inst:     const Instance&,
    mod_slot: i64,
    field:    const u8[:],
) -> Val, bool
```

## Complete examples

- [examples/proxy_wasm_edge.goose](../examples/proxy_wasm_edge.goose):
  `HostRouter`, `jit_step`, `MemoryGrow` cap, and `OutOfFuel` isolation.
- [examples/gosling_cli.goose](../examples/gosling_cli.goose): WASI Preview 1
  CLI with `WasiVfs` preopens, `--jit`, `--fuel`, and `--max-pages`.
- [tests/host_snapshot_vfs_test.goose](../tests/host_snapshot_vfs_test.goose):
  `InstanceSnapshot` rollback, `fork_instance`, and `WasiVfs` syscalls.
- [tests/linker_test.goose](../tests/linker_test.goose): multi-module `Linker`
  cross-module calls, shared memory, shared tables, and link-time error checks.
- [tests/wasm3_proposals_test.goose](../tests/wasm3_proposals_test.goose):
  Extended Constant Expressions, Relaxed SIMD, Memory64, Exception Handling
  (including cross-module tag catch), and Typed Function References.
