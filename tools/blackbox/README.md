# gosling Black-Box Differential Audit Bench

Self-contained adversarial test bench for `gosling`, modeled on the black-box
conformance benches in `goose-wing`. Builds [harness.goose](harness.goose) once
into a temporary directory and runs 5 parallel suites:

- `jit_security`: x86-64 JIT bounds-check hoisting (`vreg 255`, `HOIST_DEC_PTR`,
  `HOIST_INC_S`), loops past `pc >= 8192` (`lbits` boundary), `RUN_GROW_REGS`
  and loop-superop fuel parity, promoted-loop fuel bailout & small-slice
  resumption, callee `memory.grow` inside loops, `memarg` high offsets
  (`>= 0x80000000`), register aliasing (`div`/`rem`/`shift`/`rot`), FP NaN
  branch fusion, high XMM pressure, and SIMD loops.
- `wasm3_soundness`: Wasm 3.0 validator soundness (non-nullable tables/globals,
  table init expr `0x40 0x00`, lexical `local_init` at indices `>= 256` and
  `> 512` undo-log positive/negative stress, `call_ref`/`table.copy`/
  `table.init`/`try_table`/untyped-`select` poly-ref mismatches), iso-recursive
  `rec` groups, 3-level & 40-level `sub` subtyping + 65-level depth rejection,
  `memory64`, `table64`, and deep `try_table` + `throw_ref`.
- `malformed_chaos`: Header, LEB128, UTF-8, limits, and validator negative
  checks plus deterministic byte-mutation chaos.
- `vfs_snap_linker`: WASI VFS path traversal / dot / `O_TRUNC` / `APPEND` /
  `readable` / iovec wraparound probes, multi-memory/multi-table/VFS
  Snapshot & Fork isolation (Interp + JIT), and cross-module `Linker` Wasm 3.0
  parity (`rec`, `sub`, `ext_mems`, cross-module `Tag` EH, imported-global table
  init exprs, `f64` constant-branch `const64` remapping).
- `diff_fuzzer`: Deterministic structural random Wasm 1.0/2.0/3.0 generator
  checking `interp == jit == direct_fuel == step_slices` (and optional Bun/JSC
  oracle when `bun` is installed).

## Usage

```bash
just audit
python tools/audit_bench.py --suite jit
python tools/audit_bench.py --fuzz-count 500 --seed 42
python tools/audit_bench.py --oracle none
```
