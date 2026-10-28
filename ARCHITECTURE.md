# Architecture

`gosling` is a WebAssembly virtual machine and WASI runtime written in Goose with platform C shims. It consists of two top-level namespaces: `core` (`core.goose`) and `gosling` (`gosling.goose`).

## Memory and execution model

Bytecode decoding, module instantiation, and instruction interpretation routines do not allocate on the heap (`[>..]`). Subsystems store state in fixed-capacity inline buffers (`u8[..N]`, `Val[2048]`, `CallFrame[256]`, `ControlFrame[256]`) allocated on the stack or embedded inside VM instance structs. Parsers accept borrowed byte slices (`const u8[:]`) and return typed structs paired with an error enum or trap code.

Raw WebAssembly wire bytes are validated once at the ingress boundary: the section decoder in `wasm/module.goose`. Internal state machines operate on validated structs without repeating bounds checks.

## Module layout

`core.goose` exports foundational utilities:

- `core/bytes/`: byte slice searching, ASCII case folding, integer formatting, and parsing.
- `core/math/`: wrapping arithmetic, bit rotation (`rotl`, `rotr`), and wyrand pseudo-random number generator.
- `core/time/`: monotonic clocks and nanosecond timestamps.
- `core/io/` and `core/test/`: stream traits, fixed-buffer extension methods, and the test assertion runner.

`gosling.goose` assembles the WebAssembly execution subsystem:

- `wasm/types.goose`: value types (`ValType`), runtime value representations (`Val`), limits (`Limits`), function signatures (`FuncType`), global definitions (`Global`), and execution trap codes (`TrapCode`).
- `wasm/opcodes.goose`: W3C WebAssembly 1.0 and 2.0 opcode constants.
- `wasm/leb128.goose`: zero-allocation Little-Endian Base 128 integer decoders and encoders for 32-bit and 64-bit numbers with overflow checks.
- `wasm/memory.goose`: linear memory allocator with 64 KB pages, upper limits, bounds-checked load and store primitives (`u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64`, `i64`, `f32`, `f64`), and bulk memory operations.
- `wasm/table.goose`: function reference table storage, indirect dispatch target validation, and element segment initialization.
- `wasm/stack.goose`: fixed-capacity value stack (`Val[2048]`), call frame stack (`CallFrame[256]`), control flow block stack (`ControlFrame[256]`), and local variable storage (`Val[512]`).
- `wasm/module.goose`: zero-allocation binary module parser validating the `\0asm` header and ingesting sections 1 to 11.
- `wasm/wasi.goose`: WASI Preview 1 host system call implementations (`fd_write`, `proc_exit`, `clock_time_get`, `random_get`, `environ_sizes_get`, `args_sizes_get`).
- `wasm/interp.goose`: instruction dispatcher and evaluation loop for arithmetic, bitwise logic, comparisons, structured control flow, function calls, and indirect calls.
- `wasm/instance.goose`: module instantiation, active data and element segment placement, start function execution, and exported function invocation.
- `shim/simd.c`: C11 SIMD byte scanners, integer serializers, and IEEE 754 float bitcast primitives.

## Data flow and instruction execution

When a binary module is instantiated via `gosling::instantiate(mod)`:

1. `new_vm` allocates the runtime state containing linear memory, function table, globals, value stack, control stack, and local variable storage.
2. Active data segments are copied into linear memory at their specified constant expression offsets.
3. Active element segments populate the function reference table at their specified offsets.
4. If a `start` function is declared in section 8, it executes immediately.

When calling an exported function via `gosling::call(inst, "func_name", args)`:

1. The export table is queried for a matching exported function index.
2. Arguments are pushed onto the value stack.
3. `execute_function` allocates a `CallFrame` and assigns function parameters and local variables into the `LocalStorage` pool.
4. An initial function body control block is pushed to `ControlStack`.
5. The interpreter reads opcodes from the function's bytecode slice, evaluates instructions, performs bounds checks on memory and table accesses, and pushes results onto `ValueStack`.
6. Upon function return (`OP_END` or `OP_RETURN`), results are moved from the stack into the caller's result buffer, and the call frame is popped.
