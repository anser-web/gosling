# Coroutine-native WebAssembly architecture

Technical specification for integrating Gosling's WebAssembly virtual machine
with Goose stackless coroutines.

Status: Design proposal (unimplemented). Current execution uses the caller-driven
Sans-IO `ExecState` / `step()` / `jit_step()` API in `wasm/state.goose` and
`wasm/exec.goose`.

## 1. Context and problem statement

Standard WebAssembly execution engines face a structural dilemma when running
asynchronous workloads such as networked servers or distributed event systems:

- Synchronous blocking: calling an imported host function (e.g. WASI `sock_recv`
  or `poll_oneoff`) blocks the host thread. This limits concurrency to the
  number of host OS threads and destroys throughput.
- Stackful fibers: runtimes like Wasmtime historically use user-space fibers
  (`async` mode using Windows Fibers or POSIX `ucontext`). Every concurrent Wasm
  task requires an allocated virtual memory stack (typically 1 MB to 8 MB
  reservation). Stack switching requires per-architecture assembly, prevents
  compiler inlining, and violates Goose architectural invariants (§2.1, §2.3)
  where nonfixed locals live on dedicated data stacks that cannot be suspended
  or moved.
- Bytecode instrumentation (Asyncify): tools like Binaryen Asyncify inject state
  saving and unwinding code around every function call. This bloats binary size
  by 20% to 50%, incurs overhead on all call paths, and complicates runtime
  verification.

Gosling adopts a stackless, value-typed execution architecture matching the
Goose coroutine model (`coro fn`). The virtual machine state is an external,
pool-owned resource, allowing the interpreter loop to suspend and resume as a
fixed-size state machine without heap allocations or native stack manipulations.

## 2. Goose coroutine model overview

Per the Goose coroutine specification, a coroutine is a function that also
defines a fixed-size value type:

```goose
coro fn wasm_exec(vm: VM&, entry_func: u32) -> WasmWait resume WasmResume { ... }
```

- Fixed-size frame: calling `wasm_exec { vm, entry_func }` creates a stackless
  frame value containing only parameters, saved state machine tags, and local
  values that cross a `yield`.
- Zero data-stack ownership at yield: under Goose rule §7.8 and coroutine
  invariant R1, no nonfixed local may be in scope at a suspension point. The
  coroutine frame owns only scalar values and pool handles (`in pool`).
- Explicit data protocol: Goose has no runtime function pointers or opaque
  wakers. Coroutines yield a typed value indicating what they wait for, and the
  caller (reactor or scheduler) provides the result on `resume`.

## 3. Gosling execution engine as a coroutine

In Gosling, the bytecode interpreter is split into an execution loop that can
yield control back to the host reactor at any host boundary, timer interrupt, or
cooperative schedule point.

### 3.1 Type definitions

```goose
type WasmWait = enum {
    Complete: { code: TrapCode },
    HostCall: { import_idx: u32, arg_count: u32 },
    IoPoll:   { fd: i32, events: u32, timeout_ms: i64 },
    YieldCpu
};

type WasmResume = enum {
    Start,
    HostResult: { value: u64, error_code: i32 },
    IoReady:    { fd: i32, revents: u32 },
    Step
};
```

### 3.2 Interpreter loop decomposition

Instead of a deep recursive host call stack that blocks during I/O, Gosling
maintains its call frames in an explicit, pool-backed `CallStack` (`cs`):

```goose
coro fn execute_coro(vm: VM&, root_func_idx: u32) -> WasmWait resume WasmResume {
    var trap = call_function(vm, root_func_idx);
    if trap != TrapCode.None {
        return WasmWait.Complete { code: trap };
    }

    while vm.cs.depth > 0 {
        var frame = vm.cs.frames[vm.cs.depth - 1]&;
        var code = vm.code_pool[frame.func_idx].code;

        while frame.pc < code.len {
            let op = code[frame.pc];
            frame.pc += 1;

            if op == OP_CALL {
                let target_func = read_leb_u32(code, frame.pc&);
                let func_type = vm.func_types[target_func];

                if target_func < vm.imported_func_count {
                    // Suspension point: host function dispatch
                    let wait_event = WasmWait.HostCall {
                        import_idx: target_func,
                        arg_count: func_type.param_count
                    };

                    let res = yield wait_event;

                    match res {
                        WasmResume.HostResult as r => {
                            if r.error_code != 0 {
                                return WasmWait.Complete { code: TrapCode.Unreachable };
                            }
                            if func_type.result_count > 0 {
                                vm.vs.push(Value { u64_val: r.value });
                            }
                        },
                        _ => {
                            return WasmWait.Complete { code: TrapCode.Unreachable };
                        }
                    }
                } else {
                    // Internal Wasm call: push call frame without recursion
                    let call_err = call_function(vm, target_func);
                    if call_err != TrapCode.None {
                        return WasmWait.Complete { code: call_err };
                    }
                    frame = vm.cs.frames[vm.cs.depth - 1]&;
                    code = vm.code_pool[frame.func_idx].code;
                }
            } else if op == OP_RETURN {
                pop_frame(vm);
                if vm.cs.depth == 0 {
                    return WasmWait.Complete { code: TrapCode.None };
                }
                frame = vm.cs.frames[vm.cs.depth - 1]&;
                code = vm.code_pool[frame.func_idx].code;
            } else {
                // Numeric, memory, and control flow instructions execute directly
                let err = step_instruction(vm, op, frame);
                if err != TrapCode.None {
                    return WasmWait.Complete { code: err };
                }
            }
        }
    }

    return WasmWait.Complete { code: TrapCode.None };
}
```

### 3.3 Zero allocation invariant across yields

When the proposed `execute_coro` (unimplemented) yields:

1. State persistence: `vm.vs` (operand stack), `vm.cs` (call stack), and
   `vm.memory` (linear memory) reside in caller-provided buffers or pools
   outside the coroutine frame.
2. Frame size: the proposed `execute_coro` (unimplemented) frame struct would
   contain only:
   - `vm: VM&` (pointer reference).
   - `root_func_idx: u32`.
   - Suspension label tag (e.g. `u16`).
   - No dynamic memory or slice buffers.
3. No stack preservation needed: Gosling does not need to save CPU registers,
   alter stack pointers, or copy native stack frames.

## 4. W3C Stack-Switching (continuations) proposal mapping

The W3C WebAssembly Working Group is standardizing typed continuations and
stack-switching (`cont.new`, `cont.bind`, `suspend`, `resume`). This
specification provides first-class primitives for algebraic effects, coroutines,
and cooperative concurrency in languages like OCaml 5 and Scheme.

Gosling maps W3C Wasm continuation instructions directly to Goose coroutine
frames:

| Wasm W3C Stack-Switching Opcode | Semantics in Gosling |
| :--- | :--- |
| `cont.new` | Allocates a sub-continuation frame slot in the pre-allocated coroutine pool. |
| `cont.bind` | Pre-binds initial arguments to the continuation descriptor. |
| `suspend $tag` | Executes Goose `yield WasmWait.Continuation { tag: $tag }`. Flushes active stack frame to continuation storage. |
| `resume $cont` | Invokes Goose `resume(cont_frame, payload)`. Resumes Wasm bytecode execution at the instruction following `suspend`. |
| `resume_throw $cont` | Invokes Goose `resume` with an exception payload, jumping to matching `switch` or `catch` block. |

Because Goose coroutines are compiled down to switch-based state machines, a
Wasm continuation in Gosling incurs zero heap allocation overhead, avoiding the
multi-megabyte allocations typical of fiber runtimes.

## 5. Reactor integration with goose-wing

In server workloads, Gosling instances run inside `goose-wing` worker loops (one
loop per CPU core, thread-per-core architecture).

```text
                      +-----------------------------------+
                      |   goose-wing Worker Event Loop    |
                      |   (epoll / kqueue / IOCP Reactor)  |
                      +-----------------+-----------------+
                                        |
                 +----------------------+----------------------+
                 | Polls I/O events, dispatches completed tasks |
                 +----------------------+----------------------+
                                        |
               resume(task, IoReady)    |    yield WasmWait.IoPoll
                                        v    ^
                     +------------------+----+------------------+
                     |       Gosling VM Coroutine Frame         |
                     |         (Value-typed struct)             |
                     +------------------+-----------------------+
                                        |
                     +------------------+-----------------------+
                     |    Wasm Bytecode Interpreter Loop        |
                     |   vs: ValueStack, cs: CallStack, Memory  |
                     +------------------------------------------+
```

1. The network reactor accepts a socket connection and assigns a Gosling VM
   instance from a pre-allocated pool (`in pool`).
2. When the guest Wasm code requests socket I/O (e.g. WASI `sock_recv`), Gosling
   yields `WasmWait.IoPoll { fd, events: READ }`.
3. The host reactor registers the descriptor with the kernel (`epoll_ctl` or
   IOCP `CreateIoCompletionPort`) and parks the coroutine task in the pending
   map.
4. When the kernel signals readiness, the reactor calls
   `resume(task, WasmResume.IoReady)`.
5. The VM continues execution from the exact instruction boundary with zero
   thread synchronization, zero context switches, and zero dynamic memory
   allocations.
