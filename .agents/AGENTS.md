# Agent rules

Guidelines and invariants for agents working in the `gosling` repository.

## Commit conventions and releases

Releases run through Google's `release-please` workflow on `main`.

- Follow Conventional Commits for all commit messages (`feat:`, `fix:`, `refactor:`, `perf:`, `style:`, `test:`, `chore:`).
- Mark breaking changes with `!` (`feat!: ...`, `refactor(vm)!: ...`) or a `BREAKING CHANGE:` footer.
- Do not bump `version.txt` or `CHANGELOG.md` by hand on feature branches; `release-please` handles version bumps through its Release PR.

## Continuous integration and testing

- **Trigger policy**:
  - `.github/workflows/ci.yml` runs on `pull_request` to `main`.
  - On `push` to `main`, only `release-please` runs.
- **Local verification**:
  - Run these checks and observe exit code 0 before finalizing changes:
    ```bash
    goose-lit check .
    goose-lit tests
    just fmt-check
    just shims
    python tools/licensing.py --check
    ruff check tools/
    ```
  - All test suites in `tests/*_test.goose` use `import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";` and include `// RUN:` directives for `goose-lit`.

## Pragmatic systems engineering principles

- **Boundary discipline (validate once at ingress)**:
  - Decode and validate raw `.wasm` binary bytes in `wasm/module.goose` and `wasm/validate.goose` before instantiation.
  - Keep `Module` immutable after validation; store per-instance mutable state (`mem`, `tbl`, `globals`, `data_dropped`, `elem_dropped`, stacks, `wasi`, fuel) inside `root struct Instance`.
- **Fail-closed sandbox limits**:
  - Enforce `SandboxLimits` ceilings on memory pages, table elements, stacks, and instruction fuel without silent clamping.
  - Compute linear memory effective addresses in `u64` to prevent 32-bit base + offset wraparound.
- **Minimal diffs**:
  - Implement the smallest self-contained change that solves the issue.
  - Do not refactor unrelated modules unless requested.
- **Specification-first testing**:
  - Test binary decoding, validation, instruction semantics, and WASI behavior against W3C WebAssembly 1.0/2.0 and WASI Preview 1 vectors.
- **Idempotent lifecycle operations**:
  - Trap unwinding (`unwind_instance_to_depth`), instance re-instantiation, and `defer` rollback paths must leave `Instance` in a clean, reusable state.

## Goose language rules

- **Package imports**:
  - Use `import core;` inside `gosling.goose` and `wasm/*.goose`, and sibling `import .<mod>;` inside `wasm/*.goose`.
  - Never put `import core from ".";` in `gosling.goose` or duplicate `import core from "..";` in `tests/*.goose`.
- **Extern declarations (Goose §7.10)**:
  - Write extern symbol names after the signature:
    ```goose
    extern fn native_os_random(dst: u8[:]) -> i32 = "gosling_os_random";
    ```
- **Arithmetic**:
  - Goose `%` is Euclidean. Implement Wasm `div_s` / `rem_s` with unsigned magnitudes so results truncate toward zero.
  - Avoid redundant widening casts so `goose check` stays warning-free.
- **Formatting**:
  - Run `just fmt` and verify `just fmt-check` passes with exit code 0.

## Documentation and communication style

- Keep prose plain and factual without AI buzzwords (`crucial`, `robust`, `comprehensive`, `seamlessly`, `vital`, `testament`, `delve`, `meticulously`, `pivotal`, `game-changer`, `plethora`, `tapestry`, `leverage`).
- Use sentence case for headings, straight quotes (`'` and `"`), and hyphens or parentheses instead of em dashes.
- Validate Markdown files with `goosemarklint` (`fmt` and `check`).
- Link files with clickable `file:///` links and format code identifiers in backticks.
