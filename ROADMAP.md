# gosling roadmap

This roadmap tracks WebAssembly runtime and JIT milestones for
[`anser-web/gosling`](https://github.com/anser-web/gosling). The broader browser
stack roadmap lives in the sibling `anser` repository (external
`anser/ROADMAP.md` reference; not stored in this repo).

## Completed baseline

- **302/302 official W3C WebAssembly binary suites passing** (81,673/81,673
  assertions, 0 failures, 0 interpreter/JIT parity diffs):
  - Wasm 1.0 & 2.0 Core Specification (217/217 suites, all 236 128-bit SIMD
    opcodes, multi-module linking).
  - Wasm 3.0 zero-GC proposals (85/85 suites: Tail Calls, Multi-Memory,
    Memory64, Extended Constant Expressions, Wide Arithmetic).
- Strict `W^X` (`RW -> RX`) O(N) x86-64 SSE2 baseline JIT with GPR/XMM register
  caching, inner-loop promotion, and Win64/SysV ABI trampolines.
- Sans-IO WASI Preview 1 host with in-memory `WasiVfs`, OS CSPRNG, fuel
  metering, and `InstanceSnapshot` fork/restore.

## Near-term (`v0.1` - `v0.2`): Browser WebAssembly API and JIT speed

- [ ] Streaming compilation (`WebAssembly.compileStreaming` /
  `instantiateStreaming`) bridge with
  [`anser`](https://github.com/anser-web/anser) and
  [`kiln`](https://github.com/anser-web/kiln).
- [ ] SIMD lowering in the x86-64 baseline JIT (SSE2/SSSE3/SSE4.1 fast paths for
  hot 128-bit vector kernels used by browser image/media codecs).
- [ ] Memory64 JIT fast paths and zero-overhead bounds-check elision for bounded
  linear memories.

## Mid-term (`v0.3` - `v0.4`): Portability and Wasm 3.0 extensions

- [ ] ARM64 (`aarch64`) strict `W^X` baseline JIT backend (macOS Apple Silicon
  and Linux ARM64 servers).
- [ ] Wasm Exception Handling and Threads / SharedArrayBuffer atomics (bounded
  by deterministic fuel and `SandboxLimits`).
- [ ] WASI Preview 2 component model exploration for sandboxed browser plugins
  and media decoders.

## Long-term (`v1.0`)

- [ ] Continuous 24/7 differential fuzzing across interpreter, x86-64 JIT, and
  ARM64 JIT with zero parity diffs or memory safety faults.
- [ ] Public `v1.0` release as a standalone Goose/C-ABI WebAssembly runtime.
