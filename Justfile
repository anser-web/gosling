# Task runner recipes for gosling

set windows-shell := ["powershell.exe", "-NoLogo", "-ExecutionPolicy", "Bypass", "-Command"]

# List available recipes
default:
    @just --list

# Typecheck core libraries, examples, and all test suites via goose-lit
check target=".":
    goose-lit check "{{ target }}"

# Run test suites matching a pattern (defaults to all tests) via goose-lit
test pattern="tests":
    goose-lit "{{ pattern }}"

# Run native Goose LIT test suites
lit pattern="tests":
    goose-lit "{{ pattern }}"

# Run static G-CRAP complexity radar
crap target="." threshold="25.0":
    goose-lit crap "{{ target }}" --threshold {{ threshold }}

# Run stage profiler and three-channel memory benchmark (ns/op, cycles/op, net/scratch/peak B)
profile benchtime="50":
    goose-lit profile bench/profile_gosling.goose --benchtime {{ benchtime }}

# Save stage profiler baseline for benchstat comparisons
profile-save out=".lit/profile_base.tsv" benchtime="50":
    goose-lit profile bench/profile_gosling.goose --benchtime {{ benchtime }} --save "{{ out }}"

# Compare current stage profile against a saved baseline
profile-compare base=".lit/profile_base.tsv" benchtime="50":
    goose-lit profile bench/profile_gosling.goose --benchtime {{ benchtime }} --compare "{{ base }}"

# Verify O(1) constant memory (0 B surviving data-stack growth, 0 pool allocs)
const-mem:
    goose-lit tests/constant_memory_test.goose

# Run SanCov coverage-guided fuzzer with O(n) complexity and constant-RAM RSS drift gate
fuzz runs="20000":
    goose-lit fuzz tests/fuzz/gosling_fuzz.goose --runs {{ runs }} --check-complexity --corpus tests/fuzz/corpus

# Run black-box security, Wasm 3.0 soundness, VFS/Snapshot/Linker, and differential fuzz bench
audit *args="":
    python tools/audit_bench.py {{ args }}

# Format all Goose source files
fmt:
    goose format gosling.goose core wasm tests examples bench tools/blackbox/harness.goose

# Verify Goose source formatting without modifying files
fmt-check:
    goose format --check gosling.goose core wasm tests examples bench tools/blackbox/harness.goose

# Regenerate docs/internals.md from source logbook annotations
logbook:
    python tools/logbook.py

# Validate source logbook tags and verify docs/internals.md matches generated output
logbook-check:
    python tools/logbook.py --check

# Check SPDX Apache-2.0 license headers
license-check:
    python tools/licensing.py --check

# Apply missing SPDX Apache-2.0 license headers
license-fix:
    python tools/licensing.py --fix

# Lint Python tooling with Ruff
lint:
    ruff check tools/

# Regenerate Lean 4 verification models from Goose kernels via hiss
lean-gen:
    python tools/verify_lean.py

# Check that committed Lean 4 models match hiss output
lean-gen-check:
    python tools/verify_lean.py --check

# Build all Lean 4 proofs for gosling
[unix]
lean-proofs:
    cd lean && lake build

[windows]
lean-proofs:
    $env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"; Set-Location lean; lake build

# Compile C acceleration shims with strict warning flags
[unix]
shims:
    gcc -std=c11 -O2 -Wall -Wextra -Werror -c shim/simd.c shim/jit.c
    rm -f *.o

[windows]
shims:
    gcc -std=c11 -O2 -Wall -Wextra -Werror -c shim/simd.c shim/jit.c
    Remove-Item -Force -ErrorAction SilentlyContinue *.o
