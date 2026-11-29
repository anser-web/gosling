# Security policy

## Supported versions

`gosling` is in alpha (`0.x`). Security fixes apply only to the `main` branch
and the latest tagged release in `version.txt`.

## Reporting a vulnerability

Do not open public GitHub issues or pull requests for suspected vulnerabilities.
Report security bugs through [GitHub Private Vulnerability
Reporting](https://github.com/Lemon4ksan/gosling/security/advisories/new).

Include these details in your report:

- Affected subsystem and source file path (for example, `wasm/memory.goose`,
  `wasm/validate.goose`, `wasm/jit_ops.goose`, or `shim/jit.c`).
- A reproduction test case written in Goose or raw WebAssembly binary bytecode
  that triggers the bug.
- Impact class: out-of-bounds read or write, JIT or interpreter sandbox escape,
  W^X violation, integer overflow, type confusion, or fuel bypass.

Reports receive an initial triage response within 7 days. After a fix lands on
`main`, an advisory publishes with the release.

## Scope

The security boundary covers untrusted WebAssembly bytecode, multi-module
linking, native JIT execution, and host WASI/VFS interactions:

- Linear memory bounds checks, Memory64 64-bit effective address overflow
  checks, and bulk memory operations (`wasm/memory.goose`, `wasm/state.goose`,
  `wasm/interp.goose`, `wasm/interp_cold.goose`, `shim/simd.c`).
- Bytecode validation, section ordering (sections 1 to 13), LEB128 decoding,
  extended constant expressions, and unknown opcode rejection
  (`wasm/leb128.goose`, `wasm/module.goose`, `wasm/decode.goose`,
  `wasm/validate.goose`, `wasm/compile_*.goose`).
- Baseline x86-64 JIT code generation, strict W^X (`RW -> RX`) page transitions,
  Win64 and Linux SysV ABI register/stack preservation, native RSB call-stack
  flushing, and JIT/interpreter parity (`wasm/jit*.goose`, `shim/jit.c`).
- Multi-module `Linker` import type and limit validation, cross-module memory,
  table, global, and exception tag isolation (`wasm/linker.goose`).
- Indirect and typed function-reference signature checks, table bounds, and
  exception handler unwinding (`wasm/table.goose`, `wasm/exec.goose`).
- Value, call, control, and local stack ceilings and instruction fuel metering
  (`wasm/stack.goose`, `wasm/interp.goose`, `wasm/jit_emit.goose`).
- Host boundary isolation, fail-closed file descriptor checks, path-traversal
  rejection, and byte quotas in WASI Preview 1 and `WasiVfs` (`wasm/wasi.goose`,
  `wasm/vfs.goose`, `wasm/host.goose`).

## Baseline JIT threat model

The opt-in x86-64 baseline JIT (`wasm/jit*.goose`, `shim/jit.c`) enforces:

- **Strict W^X memory protection**: machine code is written into `RW` pages and
  switched to `RX` before execution (`VirtualAlloc`/`VirtualProtect` on Windows,
  `mmap`/`mprotect` on Linux/POSIX). No page is ever mapped `RWX`.
- **Inline software bounds checks**: every JIT linear-memory access checks
  `base + offset + width <= mem_len` in 64-bit arithmetic before touching
  `mem_base`; preheader-hoisted counted loops execute an explicit entry range
  guard before entering the unchecked fast loop. No `SIGSEGV` guard-page trap
  handlers are installed.
- **Bounded native call stack and fuel metering**: native RSB calls check
  `CTX_CSP_LIMIT = min(frames_len, base_csp + 512)` on every call and flush
  lazily to `Instance.fast_frames`; instruction fuel decrements on back-edges
  and calls with identical trap points to the interpreter.

Known limitations of the baseline JIT (not mitigated in codegen):

- **No Spectre v1 / speculative execution mitigations**: the JIT does not emit
  `lfence` barriers, index masking (`cmov`/bitmask sandboxing), or 4 GiB OS
  guard pages around linear memory.
- **No JIT constant blinding or ASLR spray hardening**: immediate constants from
  untrusted Wasm modules are emitted verbatim into executable `RX` pages.

For workloads running adversarial multi-tenant bytecode inside a shared process
where speculative side-channels or JIT-spraying are in scope, disable the JIT
(use `step`/`call` interpreter mode) or isolate tenants at the OS process level.

## Out of scope

- Denial of service requiring local root or administrator privileges on the host
  machine.
- Expected traps (`TrapCode.OutOfFuel`, `TrapCode.MemoryOutOfBounds`,
  `TrapCode.CallStackExhausted`, `TrapCode.UncaughtException`,
  `TrapCode.NullReference`) when untrusted modules hit configured
  `SandboxLimits` or spec-defined trap conditions without memory corruption.
- Speculative execution side-channels (Spectre/Meltdown) against the baseline
  x86-64 JIT as documented above.
