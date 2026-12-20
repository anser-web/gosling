# Agent rules: workflow, sandbox invariants, and geometry (Part 2 of 2)

This file (`.agents/AGENTS.md`) and root [`AGENTS.md`](file:///AGENTS.md) form
the two-part rulebook for `gosling`. Both are loaded into `<user_rules>`; keep
each under 13.5 KB so neither is truncated. See [`AGENTS.md`](file:///AGENTS.md)
for Part 1 (repository map, import DAG, `gosling::` catalog, Goose
memory model, and compiler idioms).

## Commit conventions and releases

Releases are automated via Google's `release-please` workflow on `main`.

- Follow Conventional Commits (`feat:`, `fix:`, `refactor:`, `perf:`, `style:`,
  `test:`, `chore:`).
- Mark breaking changes with `!` (`feat!: ...`, `refactor(wasm)!: ...`) or a
  `BREAKING CHANGE:` footer.
- Do not edit `version.txt` or `CHANGELOG.md` by hand on feature branches;
  `release-please` manages version bumps in its Release PR.

## Continuous integration, testing, and `goose-lit`

- **CI policy**: `.github/workflows/ci.yml` runs on `push` and `pull_request`
  to `main` (licensing, `logbook.py --check`, Ruff on `tools/`, GCC and Clang
  strict C11 compilation of `shim/simd.c` and `shim/jit.c`, format, BCE,
  `goose-lit`, and `audit_bench.py`).
- **Local verification (Zero unverified assertions)**: Run every applicable
  check and observe exit code `0` before claiming completion:
  ```bash
  goose-lit check .                                     # or: just check
  goose-lit tests -j 4                                  # safe -j on laptop
  goose-lit tests/sandbox_spec_test.goose               # single suite
  goose-lit crap wasm/interp.goose --threshold 25.0     # complexity radar
  just fmt-check                                        # goose format --check
  just shims                                            # gcc -Wall -Wextra -Werror
  python tools/licensing.py --check                     # Apache-2.0 SPDX headers
  python tools/logbook.py --check                       # docs/internals.md check
  ruff check tools/                                     # Python tooling lint
  ```
- **LIT test suites**: Every `tests/*_test.goose` file must include:
  ```goose
  // RUN: goose build -o %t.exe %s
  // RUN: %t.exe
  import std;
  import gosling from "..";
  import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";
  ```
- **Windows GCC alignment**: `gosling.build` passes `-mstackrealign` and
  `-Wl,--stack,4194304` (4 MiB). `.litconfig` and `tools/test_runner.py` route
  Windows builds through `tools/gcc_noavx.cmd`, which forwards to `clutch.exe`
  if found (omitting those flags) or falls back to `gcc %* -mno-avx -Wl,--stack,4194304`.
  Keep `.lit/cache/` ignored and never commit temp binaries.

### Mandatory PR review and security scan gate (`gh`)

Before merging any PR, claiming a PR is ready, or starting follow-up work,
always inspect automated reviews and security scans
(`antigravity-initial-analysis`, `antigravity-security-scan`, reviewer
comments) via `gh`:

```bash
gh pr checks <num> --watch
gh pr view <num> --comments
gh api repos/<owner>/<repo>/pulls/<num>/comments --paginate
gh pr list --state all --limit 10 --json number,title,comments
```

- Wait for CI and automated review/security checks to finish and post comments
  before merging any PR, and fix every valid `[ERROR]`/`[WARNING]` (`AGY-*`,
  `CWE-*`) or correctness finding with a regression test before merge.
- Scan recent merged PRs (`--limit 10`) before follow-up waves so no reported
  vulnerability stays unaddressed across PRs.

## Pragmatic systems engineering principles

- **Boundary discipline (validate once at ingress)**: Decode and validate raw
  `.wasm` bytes in `wasm/module.goose` and `wasm/validate.goose` before
  instantiation. Keep `Module` immutable after `parse_module`; store all
  mutable execution state (`mem`, `tbl`, `globals`, `data_dropped`,
  `elem_dropped`, stacks, `wasi`, fuel) inside `root struct Instance`.
- **Fail-closed resource ceilings**: Enforce `SandboxLimits` on memory pages,
  table elements, types, functions, imports, exports, globals, segments, stack
  depths, locals, and fuel. Reject violations with `WasmError` or `TrapCode`;
  never silently clamp `min_pages` or `min_size`.
- **Minimal diffs**: Implement the smallest self-contained change that solves
  the task. Do not refactor unrelated modules unless required.
- **Specification-first testing**: Test binary decoding, validation, numeric
  semantics, traps, and WASI layouts against W3C WebAssembly 1.0/2.0 and WASI
  Preview 1 vectors rather than private internal helpers or fake mocks.
- **Idempotent lifecycle operations**: Trap unwinding
  (`unwind_instance_to_depth`), `instantiate`, and `defer` rollback paths must
  leave `Instance` clean and reusable after any trap (including `OutOfFuel`,
  `MemoryOutOfBounds`, and `Unreachable`).
- **Prohibited anti-patterns**: Never split hot interpreter dispatch loops,
  LEB128 decoders, or SIMD handlers into artificial micro-functions just to
  game cyclomatic complexity metrics. Never add runtime RWX JIT pages; keep
  strict `RW -> RX` allocation (`VirtualAlloc`/`VirtualProtect`,
  `mmap`/`mprotect`) confined to `shim/jit.c`.

## Strict sandbox and code clarity invariants (Rules 1-16)

1. **Zero meaningless function or type aliases (No pass-through wrappers)**:
   - Never declare pass-through wrappers `fn foo(a, b) { return bar(a, b); }`,
     primitive/slice `type` aliases (`type ByteSlice = u8[:]`), `import ... as`,
     redundant local re-aliases, or trivial 0-arg `new_foo()` wrappers when
     `Foo { .. }` suffices.
   - Never write 1-line struct getters/setters to lower complexity metrics;
     access fields directly at call sites unless encapsulating a reusable
     domain rule or invariant (`memory_size`, `remaining_fuel`, `check_bounds`).
   - Keep zero dead code in `wasm/`, `core/`, and `shim/`.
2. **Input/output examples (`// Example:`) on decoders and cursor mutators**:
   - Document concrete input/output behavior on functions advancing an in-out
     cursor (`cursor: i64&`, `ip: i64&`) or parsing wire encodings
     (`decode_*`, `parse_*`, `evaluate_constant_expr`):
     ```goose
     // Parses a Wasm blocktype (0x40 empty, single ValType, or type index s33).
     // Returns `(params_arity, results_arity, ok)` and advances `ip`.
     //
     // Example:
     //   code = [0x7F], ip = 0 -> returns 0, 1, true, ip = 1
     ```
   - Omit `// Example:` on trivial helpers, resets, and dispatch glue.
3. **No boolean trap signatures**:
   - Never declare functions with consecutive `bool` parameters
     (`fn init(a: bool, b: bool)`). Use enums or config structs.
4. **Zero dynamic allocation in interpreter hot loops**:
   - Never declare `var buf: T[>..] = []` inside `execute_function` or per-op
     dispatch loops. Grow arenas only via `SandboxLimits`-checked operations
     (`memory_grow`, `table_grow`, `reserve_locals`, `push` bounded by
     `max_cap`).
5. **Transactional cursor and buffer hygiene on error**:
   - Functions taking `cursor: i64&` or mutating `WasiContext` / `ValueStack`
     and returning `bool` / `TrapCode` / WASI errno must roll back via `defer`
     on every failure path so partial reads/writes never leak.
6. **Named Wasm/WASI constants over magic numbers**:
   - Define opcodes (`OP_*`), WASI errnos (`WASI_ERRNO_*`), rights flags,
     sentinel bits (`REF_NULL_BITS`, `TABLE_UNINITIALIZED`), and page sizes as
     module-level `const` declarations citing the W3C specification section.
7. **Silence on the obvious and zero placeholder code**:
   - Never write comments restating the function name, `TODO`, `FIXME`, `HACK`,
     or fake stub behavior (e.g., returning synthetic `1024 bytes ready` from
     `poll_oneoff` or routing `sock_send` to stdout).
8. **Linear Git commit history**:
   - Keep history linear; avoid merge commits when rebasing or fast-forwarding.
9. **Value returns over C-style out-parameters**:
   - Return scalar/struct results directly (`-> Val, TrapCode`, `-> u32, bool`).
     Reserve `T&` out-parameters for in-place `root struct` initialization
     (`parse_module`, `instantiate`), `extern fn` C shims, and streaming sinks.
10. **64-bit effective address arithmetic for all linear memory and table ops**:
    - Always compute `(as_u32(base) as u64) + offset` and check full access
      width (`1`, `2`, `4`, `8`, `16` bytes, or `count`) via `check_bounds`
      before touching `mem.bytes`. Never allow 32-bit wraparound or partial
      multi-word writes on trap (e.g., `v128.store`).
11. **Zero silent buffer drops and zero unknown-opcode NOP fallthroughs**:
    - Never ignore capacity overflows silently on `u8[..N]` buffers (`args_buf`,
      `env_buf`, `stdin_buf`). Return `false` or an explicit error code.
    - Every unrecognized opcode or sub-opcode must fail validation
      (`WasmError.ValidationFailed`) at parse time and trap
      (`TrapCode.UnsupportedOpcode`) at runtime, never falling through to
      `TrapCode.None`.
12. **Zero fallback to valid enum variants in parsers**:
    - Byte-to-enum decoders (`parse_val_type`, section kind parsers) must
      return `(Enum, bool)` or an error enum, never defaulting unknown bytes to
      a valid operational variant.
13. **OS CSPRNG by default and stateful deterministic RNG**:
    - Never seed a constant PRNG inside `wasi_random_get`. Default to
      `native_os_random` (`shim/simd.c`); when deterministic mode is enabled,
      advance the persistent `ctx.rng` state on `WasiContext`.
14. **Fail-closed WASI capability boundary**:
    - Only file descriptors `0` (stdin), `1` (stdout), and `2` (stderr) exist
      unless explicit host capabilities are added. Unknown FDs must return
      `WASI_ERRNO_BADF`; unsupported syscalls (`poll_oneoff`, `sock_*`) must
      return `WASI_ERRNO_NOSYS`; stdio `fd_seek` returns `WASI_ERRNO_SPIPE`.
    - Match WASI Preview 1 binary struct layouts exactly (e.g., `__wasi_fdstat_t`
      places `fs_flags` at offset `+2`, `fs_rights_base` at `+8`,
      `fs_rights_inheriting` at `+16`).
15. **Exact IEEE-754 and Wasm numeric semantics**:
    - Preserve canonical NaN propagation in `f32/f64.min`/`max` and signed zero
      ordering (`min(-0.0, +0.0) == -0.0`, `max(-0.0, +0.0) == +0.0`).
    - Distinguish trapping `trunc` (`InvalidConversionToInteger` on NaN,
      `IntegerOverflow` out of range) from non-trapping `trunc_sat` (exact
      power-of-two float bounds).
    - Check `INT32_MIN / -1` and `INT64_MIN / -1` (`IntegerOverflow` for
      `div_s`, `0` for `rem_s`) before dividing.
16. **Strict C11 shim hygiene (`shim/simd.c`)**:
    - Every C helper taking a slice must guard against `offset < 0`,
      `count < 0`, `offset > len`, and `count > len - offset` (overflow-free).
    - `shim/simd.c` and `shim/jit.c` must compile cleanly under both `gcc` and
      `clang` with `-Wall -Wextra -Werror`.

## Protocol specification fidelity

- Verify binary decoding, validation, numeric edge cases, and WASI layouts
  against the W3C WebAssembly Core Specification 1.0/2.0 and WASI Preview 1.
- Include negative test cases in `tests/sandbox_spec_test.goose` for every
  hardening fix: 32-bit address wraparound, fuel exhaustion + recovery,
  truncated-toward-zero signed `rem_s`/`div_s`, NaN/signed-zero/trunc bounds,
  unknown opcodes, invalid section order, duplicate exports, scale beyond
  legacy fixed caps, and fail-closed WASI calls.

## Code formatting and geometry

Enforced by `just fmt-check` and `goose-lit crap`:

1. **Line length (Soft 100 / Hard 120 columns)**: Wrap lines before 120
   columns (excluding raw binary test vectors and `// RUN:` / URL lines). Put
   parameters on separate 4-space indented lines with trailing commas when a
   signature exceeds 100 columns.
2. **Whitespace**: 4 spaces per indent level, no tabs, no trailing spaces, no
   consecutive blank lines, no blank line immediately after `{` or before `}`.
3. **Nesting depth ceiling (<= 3 levels inside a function)**: Invert
   preconditions into top-level `guard cond else { return ...; }` statements so
   the main path stays flat.
4. **Adaptive function length**: Keep loop functions concise (<= 65 lines where
   practical); flat opcode dispatch tables without nested loops may remain
   cohesive rather than split artificially.

## Documentation, `goosemarklint`, and communication style

- **Markdown formatting and linting**: Run `goosemarklint fmt .` and
  `goosemarklint check .` (configured via [`.goosemarklint`](file:///.goosemarklint))
  after editing `.md` files. Wrap prose at 80 columns and ensure 0 findings.
- **Communication & anti-AI tone**:
  - Start directly with the technical answer; omit sycophantic openers and
    closing platitudes.
  - Avoid AI buzzwords (`crucial`, `robust`, `comprehensive`, `seamlessly`,
    `vital`, `testament`, `delve`, `meticulously`, `pivotal`, `game-changer`,
    `plethora`, `tapestry`, `leverage`).
  - Use sentence case for headings, straight quotes (`'` and `"`), and hyphens
    or parentheses instead of em dashes in prose.
  - Link files and symbols with clickable `file:///` markdown links.
