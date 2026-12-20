# Test Consolidation Plan

Status: Optional proposal only. Existing test files remain intact.

## Candidate files

Out of 21 `.goose` tests in `tests/`, 4 files are under 150 code SLOC:

- `tests/table_test.goose` (84 lines, `lit::T`, `goose build -o %t.exe %s`)
- `tests/module_test.goose` (121 lines, `lit::T`, `goose build -o %t.exe %s`)
- `tests/linker_test.goose` (171 lines, `%FileCheck`, `goose build -O2 -o %t.exe %s`)
- `tests/memory_test.goose` (188 lines, `lit::T`, `goose build -o %t.exe %s`)

## Optional merge

Combine those 4 tests into one core-runtime suite (for example
`tests/core_runtime_test.goose`) using `lit::T` subtests and
`// RUN: goose build -O2 -o %t.exe %s`.

- Port `tests/linker_test.goose` from `%FileCheck` stdout assertions to
  `lit::T` assertions (or preserve its `// CHECK:` output lines if keeping
  `%FileCheck`).
- Global state: production `gosling` code has 0 mutable Goose globals, so
  `table`, `module`, `linker`, and `memory` subtests can share one process as
  long as each subtest constructs its own `Module`, `Instance`, `Memory`,
  `Table`, and `Linker`.
- Expected effect: cuts 4 separate link/compile invocations down to 1 while
  keeping the remaining 17 suites unchanged.
- Migration rule: do not remove the 4 existing files until the merged suite
  passes under `goose-lit tests` and `tools/test_runner.py`.
