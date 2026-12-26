# Changelog

## [1.0.0](https://github.com/anser-web/gosling/compare/v0.3.0...v1.0.0) (2026-12-26)


### ⚠ BREAKING CHANGES

* fold gosling_core into unified gosling namespace
* **wasm:** harden sandbox runtime, move tests to goose-lit, and prune legacy code

### Features

* **compiler:** direct Goose-to-Wasm compiler, x86_64 JIT, and interactive REPL ([36525f0](https://github.com/anser-web/gosling/commit/36525f0f6406d0a1c14071dddb5deb505e082dcf))
* **embed:** add HostRouter, InstanceSnapshot, Sans-IO WASI VFS, and CLI runner ([b911ba1](https://github.com/anser-web/gosling/commit/b911ba143b9a7accec2495bf27c12c57550719c7))
* **examples:** add real-world clang wasm workloads and Proxy-Wasm edge filter ([2b2994b](https://github.com/anser-web/gosling/commit/2b2994b677500d96664ca8a4e3088f875b578ace))
* expand hiss formal verification to v0.3.1 and Wave 2 kernels ([#6](https://github.com/anser-web/gosling/issues/6)) ([3ac48b4](https://github.com/anser-web/gosling/commit/3ac48b4e983f3214ee464cf032067361a4795249))
* expand hiss formal verification to v0.4.1 and Wave 3 kernels ([#7](https://github.com/anser-web/gosling/issues/7)) ([a7673e4](https://github.com/anser-web/gosling/commit/a7673e4e7bedcb0276d8a0b9e34f250c5e1eedf7))
* initial gosling WebAssembly virtual machine and WASI runtime ([b4ca4ee](https://github.com/anser-web/gosling/commit/b4ca4ee172cb9babd84bf1381e68d236e5e9d4e1))
* integrate hiss formal verification and Lean 4 proofs ([#5](https://github.com/anser-web/gosling/issues/5)) ([e45c618](https://github.com/anser-web/gosling/commit/e45c61800a91210b7e38d55588a64638b5103479))
* **jit,stream:** lower hot v128 SIMD ops to XMM and add streaming compiler ([#12](https://github.com/anser-web/gosling/issues/12)) ([f55f93d](https://github.com/anser-web/gosling/commit/f55f93d50eba17f7f368ef0d88adac14c91d0077))
* **jit:** add strict W^X x86-64 SSE2 baseline JIT backend ([2e133a8](https://github.com/anser-web/gosling/commit/2e133a817844d4c32f738a60f8c1beeaff8a842d))
* **linker:** add multi-module Linker and enable all 15 W3C linking suites ([d1a0bb9](https://github.com/anser-web/gosling/commit/d1a0bb97cc1e596ec8f2cff875a72fc128321b74))
* **repl:** add hardware complexity gate, assertions, batch scripts, and wing verification ([d9c5ae8](https://github.com/anser-web/gosling/commit/d9c5ae8c208b1164d6745bb1ea19155cfa834a5f))
* **simd:** implement all 236 W3C Wasm 2.0 SIMD opcodes (217/217 suites, 69,900 assertions, 0-BCE) ([fb0bcc7](https://github.com/anser-web/gosling/commit/fb0bcc74f3aaf5bf61f5ded860d8d71056a544aa))
* **threads:** add shared memory limits and 0xFE atomics opcodes ([#11](https://github.com/anser-web/gosling/issues/11)) ([797985a](https://github.com/anser-web/gosling/commit/797985a23d72b2a100a2762051ffdad0e95e1129))
* **tools:** add permanent black-box security, Wasm 3.0, and differential audit bench ([d591c8c](https://github.com/anser-web/gosling/commit/d591c8c3d230d7567529bf4ece85b31beed6e09f))
* **wasm3:** add table64, strict RefQual subtyping, local definite assignment, and rec groups ([50fdf06](https://github.com/anser-web/gosling/commit/50fdf06f2cbcce6a7e14461f6763be6010c4deef))
* **wasm3:** implement Extended Const Exprs, Relaxed SIMD, Memory64, Exception Handling, and Typed Function References ([facacff](https://github.com/anser-web/gosling/commit/facacff715ace00822b26d24971503bb53c39e23))
* **wasm:** add Sans-IO step API, strict W3C validator, multi-table, externref, and &gt;256 locals ([0221e25](https://github.com/anser-web/gosling/commit/0221e253f74f4811e3cd5bdc4df62384d8f251eb))
* **wasm:** add tail calls, multi-memory, and expanded 128-bit SIMD ([7785912](https://github.com/anser-web/gosling/commit/77859129750c8db5f86b744a73af78bc650afa2e))


### Bug Fixes

* **bce:** mark rc_ctz_slot, check_bounds, and ctrl_branch_arity checkfree for goose v2026.4 ([504069f](https://github.com/anser-web/gosling/commit/504069ff72868e7b02d1bf2fe5eefa7cb42f456a))
* **jit,spec,docs:** mark post-cold resume PCs as leaders, sync fuzzer/workloads, and update docs ([4a20301](https://github.com/anser-web/gosling/commit/4a2030121e15b5295ba10acf6b1abd2d963e5ef4))
* **jit:** close bounds-hoist, loop fuel bailout, and reg pinning bugs ([425f87c](https://github.com/anser-web/gosling/commit/425f87ccfbcb3848462614dd01d6a60eefc9171a))
* **sandbox:** compact ext arenas, check WASI/host ABIs, and harden C11 shims ([5186f3b](https://github.com/anser-web/gosling/commit/5186f3b54b86935133b0636f76018e9c60a383d6))
* **wasm:** harden IR compiler, fuel accounting, Wasm 3.0 typing, and linker ([591bbc4](https://github.com/anser-web/gosling/commit/591bbc475614d19d57efda21379fa861b2eb11fc))
* **wasm:** resolve Wave 2 JIT, fuel, re-entrancy, Wasm 3.0, linker, and WASI audit findings ([dd72b64](https://github.com/anser-web/gosling/commit/dd72b64e06316d9368bec475845a98e9bd98644a))


### Performance Improvements

* **compiler,jit:** zero-BCE Wasm compiler/decoder, commutative XMM fusion, and out-of-line loop exits ([aab8dc9](https://github.com/anser-web/gosling/commit/aab8dc97687594d09b70501536b8232f7fdf3998))
* **evolve:** unblock hot speculation guards in JIT, validator, and interpreter ([59e6747](https://github.com/anser-web/gosling/commit/59e6747d1c30536b044317c0c114853d0bde585a))
* **exec,interp,docs:** eliminate hot BCE checks, inline step wrappers, and document root-struct ABI ([835dc17](https://github.com/anser-web/gosling/commit/835dc17409b27bed376bd55ffa7e5a952d51a4f7))
* **jit,interp,mem:** zero-BCE runtime/JIT, dead-flush return elision, and zero-copy callee refs ([a48cd03](https://github.com/anser-web/gosling/commit/a48cd0307c42867938f714da0fe8db4f535527e4))
* **jit,simd:** add goose-evolve harness, bitmask regcache, SWAR SIMD, and preheader bounds hoisting ([0e13cb7](https://github.com/anser-web/gosling/commit/0e13cb7395155b3de47362262d019a5160ca3cb5))
* **jit:** add 8-XMM cache, unsigned/dec loop hoist, movabs const64, and local-zero elision ([be2ea81](https://github.com/anser-web/gosling/commit/be2ea81d00107bce0312b3e1c273698a3315c288))
* **jit:** add AVX 3-op scalar FP, native FP-unary/popcnt, and sentinel branch-free Ret1 ([3244dc3](https://github.com/anser-web/gosling/commit/3244dc3a631d3d47ec4fb31595d9bbd0ea61095a))
* **jit:** add native call/ret RSB fast path and basic-block register caching ([444a6c0](https://github.com/anser-web/gosling/commit/444a6c0641ba48727909d453c2dbe23fdaa4ec90))
* **jit:** align promoted inner loops to 32 bytes and tighten I32XorShrUImm/I64MulConst ([9658462](https://github.com/anser-web/gosling/commit/9658462211508754ddc8bb103c79612d959dda7e))
* **jit:** inline branch-to-return fast path to eliminate STLF stalls (-30% fib_rec) ([b064cf0](https://github.com/anser-web/gosling/commit/b064cf01d03b6c48f1de11ee5e292cf46826b787))
* **validate,jit:** eliminate root-struct ABI explosion, intrusive fixups, and O(1) JIT dispatch ([d52c12c](https://github.com/anser-web/gosling/commit/d52c12c1842dbf8824305f366c794a1eef378b03))
* **vfs,wasi,docs:** achieve 100% 0-BCE across gosling library, clear cast warnings, and publish benchmarks ([3419899](https://github.com/anser-web/gosling/commit/3419899480a0fb6e515665adbbb7b935faee3d7f))
* **wasm:** add lit profiler, constant-mem gate, SanCov fuzzer, and O(n) bad-path fixes ([9cd025f](https://github.com/anser-web/gosling/commit/9cd025f6a5c215d5b51c6ee867272e013164400a))
* **wasm:** eliminate cold/hot BCE checks and fuse i32 xor-shr-u IR op ([082b22c](https://github.com/anser-web/gosling/commit/082b22c06c17d5f1f1c9b24fd69b8a732714fefa))
* **wasm:** replace bytecode loop with 8-byte register IR, BCE frame slices, and cross-runtime benchmarks ([4d3d3f7](https://github.com/anser-web/gosling/commit/4d3d3f7a7ff62a6de8cec30b075b4c366a6022b1))


### Code Refactoring

* fold gosling_core into unified gosling namespace ([8b99c48](https://github.com/anser-web/gosling/commit/8b99c48d525f148b97c1650943b9951b4d170ead))
* **wasm:** harden sandbox runtime, move tests to goose-lit, and prune legacy code ([85fa9dc](https://github.com/anser-web/gosling/commit/85fa9dc43ca882f947f481174d58155efb2080b5))

## [0.3.0](https://github.com/anser-web/gosling/compare/v0.2.0...v0.3.0) (2026-12-26)


### Features

* **jit,stream:** lower hot v128 SIMD ops to XMM and add streaming compiler ([#12](https://github.com/anser-web/gosling/issues/12)) ([f55f93d](https://github.com/anser-web/gosling/commit/f55f93d50eba17f7f368ef0d88adac14c91d0077))
* **threads:** add shared memory limits and 0xFE atomics opcodes ([#11](https://github.com/anser-web/gosling/issues/11)) ([797985a](https://github.com/anser-web/gosling/commit/797985a23d72b2a100a2762051ffdad0e95e1129))

## [0.2.0](https://github.com/anser-web/gosling/compare/v0.1.0...v0.2.0) (2026-12-25)


### Features

* expand hiss formal verification to v0.3.1 and Wave 2 kernels ([#6](https://github.com/anser-web/gosling/issues/6)) ([3ac48b4](https://github.com/anser-web/gosling/commit/3ac48b4e983f3214ee464cf032067361a4795249))
* expand hiss formal verification to v0.4.1 and Wave 3 kernels ([#7](https://github.com/anser-web/gosling/issues/7)) ([a7673e4](https://github.com/anser-web/gosling/commit/a7673e4e7bedcb0276d8a0b9e34f250c5e1eedf7))
* integrate hiss formal verification and Lean 4 proofs ([#5](https://github.com/anser-web/gosling/issues/5)) ([e45c618](https://github.com/anser-web/gosling/commit/e45c61800a91210b7e38d55588a64638b5103479))
