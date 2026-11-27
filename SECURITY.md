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
  `wasm/validate.goose`, or `wasm/interp.goose`).
- A reproduction test case written in Goose or raw WebAssembly binary bytecode
  that triggers the bug.
- Impact class: out-of-bounds read or write, interpreter sandbox escape, integer
  overflow, or fuel bypass.

Reports receive an initial triage response within 7 days. After a fix lands on
`main`, an advisory publishes with the release.

## Scope

The security boundary covers untrusted WebAssembly bytecode and host WASI
interactions:

- Linear memory bounds checks and 64-bit effective address arithmetic
  (`wasm/memory.goose`, `wasm/interp.goose`, `shim/simd.c`).
- Bytecode validation, section ordering, LEB128 decoding, and unknown opcode
  rejection (`wasm/leb128.goose`, `wasm/module.goose`, `wasm/validate.goose`).
- Indirect call signature verification and table bounds (`wasm/table.goose`,
  `wasm/interp.goose`).
- Value, call, control, and local stack ceilings and instruction fuel metering
  (`wasm/stack.goose`, `wasm/interp.goose`).
- Host boundary isolation and fail-closed file descriptor checks in WASI Preview
  1 (`wasm/wasi.goose`).

## Out of scope

- Denial of service requiring local root or administrator privileges on the host
  machine.
- Expected traps (`TrapCode.OutOfFuel`, `TrapCode.MemoryOutOfBounds`,
  `TrapCode.CallStackExhausted`) when untrusted modules hit configured
  `SandboxLimits` without memory corruption.
