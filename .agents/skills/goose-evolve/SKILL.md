---
name: goose-evolve
description: Closed-loop Goose-native performance and structure evolution for gosling. Uses real compiler facts (--stats --bce-lines --stacks), goose-lit sloc smells, and Pareto benchmark tracking (bench/run_all.py) to replace generic C/Rust patterns with Goose-specific zero-stack, checkfree, LUT/bitmask, and JIT codegen architectures.
---

# Goose-Evolve (gosling)

Closed-loop evolutionary optimization tailored to `gosling` and the Goose
compiler's exact memory, BCE, and C-codegen model.

## Mandatory Goose-First Design Gate

Before writing any optimization code, inspect real compiler facts:

```bash
python tools/goose_evolve.py analyze
```

Then state explicitly for the target hotspot:
1. **Why generic C/Rust/Go leaves speed on the table in Goose** (extra 2 GB data
   stacks, kept BCE checks, `u64_loop` / `while_len` smells, linear scans, large
   runtime `match`, or redundant JIT checks).
2. **The Goose-native replacement** (bitmask + `ctz()` + `u8[256]` map, `u64[4]`
   compile-time bitset LUT, stack-bounded `T[..N]`, `root struct` SoA,
   `checkfree fn`, SWAR, or preheader-hoisted JIT bounds check).
3. **Expected Pareto movement** across `(jit_geo_us, cold_start_us, bce_kept,
   main_stacks, smells)`.

## Closed-loop workflow

1. Capture baseline (`gen_0000`) before edits:
   ```bash
   python tools/goose_evolve.py init <campaign>
   ```
2. Apply **one coherent Goose-native architectural hypothesis**.
3. Evaluate against hard correctness gates + benchmarks + Pareto frontier:
   ```bash
   python tools/goose_evolve.py eval <campaign> --note "<hypothesis>"
   ```
   Gates run automatically:
   - `goose format --check`
   - `goose-lit check .` (0 errors, 0 warnings)
   - `goose check --stats --bce-lines --stacks bench/run_gosling.goose`
   - `goose-lit sloc wasm/ core/ --smells --check-packing`
   - `goose-lit tests` (or targeted fast suite with `--quick` during exploration)
   - Fresh `goose build -O2 -o bench/build/run_gosling.exe bench/run_gosling.goose`
     and median timings across `fib_rec`, `sieve`, `mandelbrot`, `arx_mem`,
     `cold_start`.
4. Keep `IMPROVED_PARETO` or `PARETO_TRADEOFF`. Immediately revert `DOMINATED`
   or `REJECTED_GATE`.
5. Before committing any optimization wave, run full W3C spec parity
   (`python tools/run_spec_tests.py --mode both --summary`) and `python bench/run_all.py`.

## High-leverage Goose-native mutations for gosling

- **Bitmask + `ctz()` + `u8[256]` maps**: Replace small-N linear searches in
  `wasm/jit_regcache.goose` with 6-bit masks + `u8[256]` direct index table.
- **Compile-time `u64[4]` bitset LUTs**: Replace huge `IrOp` `match` predicates
  (`jit_is_cold_op`, `jit_is_cond_branch_op`) with 1-shift bitset lookups.
- **Data-stack compression**: Replace function-local `T[>..]` scratch buffers
  with stack-bounded `T[..N]` or reusable `root struct` scratch arenas.
- **Zero-smell BCE (`checkfree fn`)**: Convert `u64` loop counters and
  `while i < s.len` loops into `i64` / `for &x, i in s` and prove slice bounds
  once at function entry.
- **Branchless SWAR**: Replace 8-byte / 16-byte SIMD lane loops with Mycroft
  zero-byte detection and masked carry-free word arithmetic.
- **JIT preheader invariant hoisting**: Prove loop-invariant linear memory
  bounds or load loop-invariant `const64` values once in `jit_emit_loop_preheader`
  instead of per-iteration inside the hot x86-64 loop.

## Anti-gaming rules

- Never disable bounds checks on untrusted guest memory or Wasm validation.
- Never bypass `SandboxLimits`, fuel accounting, or W3C spec parity.
- Always rebuild `bench/build/run_gosling.exe` before measuring.
