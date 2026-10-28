# Security policy

## Supported versions

`gosling` is in alpha (`0.x`). Security fixes are applied only to the `main` branch and the latest tagged release in `version.txt`.

## Reporting a vulnerability

Do not open public GitHub issues or pull requests for suspected vulnerabilities. Report security bugs through [GitHub Private Vulnerability Reporting](https://github.com/Lemon4ksan/gosling/security/advisories/new).

Include the following details in your report:

- Affected subsystem and source file path (for example, `wasm/memory.goose` or `wasm/interp.goose`).
- A reproduction test case written in Goose or raw WebAssembly binary bytecode that triggers the bug.
- The impact class: out-of-bounds read or write, interpreter sandbox escape, integer overflow, or CPU exhaustion loop.

Reports receive an initial triage response within 7 days. Once a fix is verified on `main`, an advisory is published upon release.

## Scope

The security boundary covers untrusted WebAssembly bytecode and host WASI interactions:

- Memory safety and bounds checking in linear memory loads and stores (`wasm/memory.goose`).
- Indirect call signature verification and table index bounds checking (`wasm/table.goose`, `wasm/interp.goose`).
- Value, call, and control stack depth limits and recursion guards (`wasm/stack.goose`).
- Binary module section validation and LEB128 overflow protection (`wasm/leb128.goose`, `wasm/module.goose`).
- Host boundary protection in WASI Preview 1 system calls (`wasm/wasi.goose`).

## Out of scope

- Denial of service requiring local root or administrator privileges on the host machine.
- Exhaustion of fixed compile-time buffer capacities (`u8[..N]`) when the VM returns a bounded trap code without memory corruption.
- Intentional resource limits reached during module execution (e.g., maximum memory pages exceeded).
