# WebAssembly implementation feature transfer matrix

Comparative architectural analysis of WebAssembly virtual machines (Wasm3, WAMR,
Wazero, Wasmtime, Gosling) and feature transfer roadmap for the Goose-native
Gosling runtime.

## 1. Executive overview

| Runtime | Language | Primary execution engine | Memory & safety model | Async / concurrency model | Target workload |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Gosling** | Goose + C11 | Stackless interpreter (planned: direct-threaded metacode) | Zero dynamic allocations, pool-allocated linear memory | Stackless value-typed coroutines (`coro fn`), thread-per-core reactor | High-concurrency servers, embedded systems, microservices |
| **Wasm3** | C99 | Direct-threaded metacode interpreter with register slots | Heap allocation at parse/compile, fixed execution stack | Experimental continuations (`cont.new`, `suspend`) and state snapshots | Embedded MCU, IoT, fast startup scripting |
| **WAMR** | C99 / C++ | Multi-tier: Classic interpreter, Fast interpreter, Fast JIT, LLVM AOT | Pool or system allocator, HW guard page support | Thread manager, WASI-threads, POSIX threads | Embedded to edge computing, multi-tier platforms |
| **Wazero** | Pure Go | Interpreter + Single-pass machine code compiler (x86_64, AArch64) | Go heap / slice management, pure Go boundary | Synchronous Go goroutines | Pure Go applications without CGO |
| **Wasmtime** | Rust | Cranelift optimizing JIT compiler | Virtual memory reservation (4 GB + guard), mprotect | Stackful fibers (`wasmtime-fiber`, 1-8 MB stack reservations) | Cloud, CLI, edge computing, untrusted plugin sandboxing |

## 2. Detailed feature matrix

| Capability / Architecture Domain | Gosling (Current) | Gosling (Target) | Wasm3 (v0.5.0+) | WAMR (v2.1+) | Wazero (v1.8+) | Wasmtime (v24+) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Execution Core** | | | | | | |
| Execution engine type | Bytecode interpreter | Direct-threaded metacode | Direct-threaded metacode | Fast interpreter / JIT / AOT | Single-pass JIT / Interpreter | Optimizing Cranelift JIT |
| Dispatch mechanism | Central `match` switch | Computed goto / token stream | Computed goto / function ptrs | Pre-decoded opcode stream | Machine code execution | Native assembly execution |
| Memory allocations during execution | Exactly zero | Exactly zero | Zero (metacode pre-allocated) | Zero (in interp fast mode) | Zero in JIT mode | Zero in JIT mode |
| Startup / warm-up latency | Instant (<100 µs) | Instant (<200 µs) | Extremely fast (<500 µs) | Fast in interp (<1 ms) | Fast (<5 ms) | Moderate to high (10-100 ms JIT) |
| Native code generation required | No | No | No | Optional (JIT/AOT) | Yes (amd64, arm64) | Yes (x86_64, arm64, s390x, riscv64) |
| W^X / Locked-down memory compatible | 100% | 100% | 100% | Yes (in interpreter mode) | No (requires RWX pages for JIT) | No (requires RWX pages for JIT) |
| **Memory Architecture** | | | | | | |
| Linear memory allocation | Pre-allocated byte buffer | Virtual memory / Pool buffers | Heap-allocated `uint8_t*` | Pool or system `malloc` | Go slice `[]byte` | `mmap` / `VirtualAlloc` (4 GB + guard) |
| Bounds check mechanism | Explicit software check | HW guard page or software branch | Explicit software check | HW guard page or software check | Explicit software check / JIT check | Hardware guard page (zero software check) |
| Multi-memory (RFC 6088) | Planned | Supported | Supported | Supported | Supported | Supported |
| Memory64 support | Planned | Supported | Partial | Supported | Planned | Supported |
| Bulk memory operations (`memory.copy`, `fill`) | Partial | Full native C11 SIMD | Supported | Supported | Supported | Supported |
| **Specification Conformance** | | | | | | |
| Wasm Core 1.0 (MVP) | Complete | Complete | Complete | Complete | Complete | Complete |
| Sign-extension operators | Complete | Complete | Complete | Complete | Complete | Complete |
| Non-trapping float-to-int | Complete | Complete | Complete | Complete | Complete | Complete |
| Multi-value returns | Partial | Complete | Complete | Complete | Complete | Complete |
| Reference Types (`externref`, `funcref`) | Planned | Complete | Complete | Complete | Complete | Complete |
| 128-bit Vector SIMD | Native C11 shim | Native C11 + NEON/AVX2 | Supported | Supported (SIMDe) | Supported (JIT) | Full native SIMD |
| Tail Call Optimization (`return_call`) | Planned | Supported | Supported | Supported | Planned | Supported |
| Exception Handling (`try_table`, `throw`) | Planned | Supported | Experimental | Supported | Supported | Supported |
| Stack-Switching / Continuations | Planned | Native Goose `coro` mapping | Experimental (`cont.*`) | Not supported | Not supported | Experimental (fiber based) |
| **Concurrency and Asynchronous I/O** | | | | | | |
| Asynchronous execution model | Synchronous | Stackless value coroutines (`coro`) | Synchronous / Snapshotting | POSIX threads / mutexes | Goroutines | Stackful fibers (`ucontext`/Fibers) |
| Suspension frame size | N/A | Tens of bytes (fixed struct) | N/A | N/A | N/A | 1 MB to 8 MB per fiber |
| Thread-per-core reactor fit | High | Native (`goose-wing` IOCP/epoll) | Moderate (manual loop) | Low (designed around OS threads) | Low (Go runtime scheduler) | Moderate (requires async runtime) |
| Inter-task memory sharing | Share-nothing | Share-nothing or pooled channels | Share-nothing | Shared memory with locks | Go memory model | Shared memory or channels |
| **Host System Interface** | | | | | | |
| WASI Preview 1 | Basic (stdio/args/exit) | Complete (I/O, sockets, clocks) | Complete (POSIX / Win32) | Complete (WASI libc) | Complete (pure Go WASI) | Complete |
| WASI Preview 2 / Component Model | Rejected (over-complex) | Minimal canonical ABI adapter | Not supported | Experimental | Not supported | Full implementation (Wasmtime components) |
| Host interop bindings | Direct Goose `extern fn` | Direct Goose `extern fn` | C macro bindings (`m3_bind`) | C table bindings | Go host function reflection | Rust proc-macro / typed interfaces |

## 3. High-value features to transfer into Gosling

Based on codebase analysis of Wasm3, WAMR, and Wazero, the following
architectural patterns are selected for transfer into Gosling.

### 3.1 Direct-threaded meta-code and virtual register slots (from Wasm3)

**Problem in standard stack interpreters**: In a pure stack interpreter, an
instruction like `i32.add` must pop two items from the operand stack, compute
the sum, and push the result back. This produces 3 memory loads/stores, index
updates, and bounds checks for every arithmetic operation.

**Wasm3 approach**: Wasm3 compiles Wasm stack bytecode into an array of function
pointers (or computed goto labels) followed by immediate arguments representing
operand stack slot offsets:

```c
// Wasm3 metacode instruction layout:
// [Opcode Pointer] [Slot Destination] [Slot Left] [Slot Right]
```

When compiling, Wasm3 tracks stack height statically and replaces stack push/pop
sequences with virtual register slot references.

**Transfer strategy for Gosling**:

1. Keep the zero-allocation invariant: the metacode buffer is allocated once per
   module or function in a fixed pool.
2. In the decoding/validation pass, translate Wasm stack bytecodes into a flat
   array of 32-bit token words:
   - Upper 8 bits: Internal opcode ID.
   - Lower 24 bits: Packed source and destination slot indices
     (`dst: u8, src1: u8, src2: u8`).
3. In the execution loop, operands are indexed directly from
   `vm.vs.slots[dst] = vm.vs.slots[src1] + vm.vs.slots[src2]`, bypassing all
   stack pointer adjustments.

### 3.2 Non-recursive call stack model (from WAMR & Wasm3)

**Problem**: Gosling's initial execution engine relied on Goose
`recursive fn execute_function`. This creates two major issues:

- Host call stack overflow when guest Wasm code contains deep recursion.
- Inability to suspend execution at a host call boundary without unwinding or
  using stackful fibers.

**Transfer strategy for Gosling**:

1. Flatten call frames into an explicit pool-backed `CallStack` structure:

   ```goose
   type Frame = struct {
       func_idx: u32,
       return_pc: usize,
       stack_base: u32,
       local_count: u32
   };
   ```

2. Replace `OP_CALL` recursive invocation with pushing a `Frame` onto
   `vm.cs.frames` and updating `frame.pc`.

3. Replace `OP_RETURN` with popping the frame and restoring the caller's PC.

4. This directly unlocks coroutine suspension (`coro fn`) because the entire
   execution context is an ordinary Goose struct.

### 3.3 Hardware-assisted bounds checking with guard pages (from WAMR & Wasmtime)

**Problem**: Every linear memory access (`i32.load`, `i64.store`, etc.) now
does:

```goose
if offset + 4 > vm.memory.size {
    return TrapCode.OutOfBoundsMemory;
}
```

This adds branching overhead on every single memory access in guest code.

**Transfer strategy for Gosling**:

1. On 64-bit host systems (Windows x86_64, Linux amd64, AArch64), linear memory
   can be reserved with 4 GB of virtual address space plus 2 MB of guard pages
   using `VirtualAlloc(MEM_RESERVE)` or `mmap(PROT_NONE)`.
2. Committed pages match the current Wasm page count (`memory.grow`).
3. Out-of-bounds accesses trigger hardware memory protection faults (Structured
   Exception Handling on Windows, `SIGSEGV` on Linux), caught by Gosling's
   native boundary handler and translated directly to
   `TrapCode.OutOfBoundsMemory`.
4. Software bounds check branches are completely eliminated from the interpreter
   hot path for 32-bit offsets.

### 3.4 W3C Stack-Switching continuations (from Wasm3 experimental branch)

**Wasm3 approach**: Wasm3 implements `M3Continuation` holding captured native
frames, safepoint indices, and bound arguments.

**Transfer strategy for Gosling**:

1. Gosling avoids native C frame capture entirely because Gosling's execution
   engine is stackless.
2. A Wasm continuation in Gosling is a saved index into the pre-allocated
   coroutine pool.
3. `suspend` stores the current PC and stack base into the continuation
   descriptor and yields a `WasmWait.Continuation` event.
4. `resume` restores the descriptor and continues the switch loop.

### 3.5 Fast WASI layer with async poll integration (from Wasm3 and Wazero)

**Transfer strategy for Gosling**:

1. WASI Preview 1 system calls are divided into two categories:
   - **Synchronous metadata calls**: `fd_seek`, `fd_tell`, `environ_get`,
     `clock_time_get` execute synchronously with zero yield overhead.
   - **Asynchronous I/O calls**: `fd_read`, `fd_write`, `poll_oneoff`,
     `sock_recv`, `sock_send` yield `WasmWait.IoPoll` to the host reactor when
     the underlying non-blocking socket returns `EAGAIN` / `WSAEWOULDBLOCK`.
2. This allows WASI guest applications (compiled from Rust or C) to achieve
   millions of concurrent network connections inside `goose-wing` without
   modification.

## 4. Architectural patterns explicitly rejected

To preserve Goose engineering invariants and zero-allocation performance, the
following patterns from other runtimes are rejected:

1. Stackful fibers (Wasmtime): allocating 1-8 MB virtual stacks per task
   contradicts Goose's stack model (§2.1-§2.3), wastes address space, and
   requires non-portable assembly context switches.
2. Heavy JIT compilation (Cranelift / LLVM): high compilation latency, large
   memory footprint, and incompatibility with embedded or security-hardened
   environments requiring `W^X` memory protection.
3. Bytecode rewriting (Binaryen Asyncify): code bloat, overhead on all call
   paths, and loss of deterministic execution timing.
4. WASI Preview 2 / Component Model: Canonical ABI adds multiple layers of
   marshalling, string copying, and dynamic type descriptors. Gosling preserves
   raw binary slice interoperability.

## 5. Implementation phases

```text
Phase 1: Conformance & Call Stack Flattening
- Remove recursive fn in interpreter
- Implement pool-backed CallStack (cs) and ValueStack (vs)
- Add complete Bulk Memory (memory.copy, memory.fill) and Multi-Value support

Phase 2: Direct-Threaded Metacode Engine
- Add tokenized pre-compilation pass for Wasm functions
- Virtual register slot assignment for temporary operands
- Benchmark vs standard bytecode switch dispatch

Phase 3: Goose Coroutine Integration (coro fn wasm_exec)
- Define WasmWait and WasmResume ADT types
- Yield on host function boundary and non-blocking I/O
- Integrate with goose-wing network reactor

Phase 4: Hardware Guard Pages & SIMD Vectorization
- Add OS virtual memory reservation shim for Windows and Linux
- Optimize 128-bit SIMD operations using AVX2 and ARM NEON intrinsics in shim/simd.c

Phase 5: W3C Stack-Switching Continuations
- Implement cont.new, cont.bind, suspend, resume
- Zero-allocation algebraic effects support for Wasm guests
```
