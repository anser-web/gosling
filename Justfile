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

# Format all Goose source files
fmt:
    goose format core.goose gosling.goose core wasm tests examples

# Verify Goose source formatting without modifying files
fmt-check:
    goose format --check core.goose gosling.goose core wasm tests examples

# Check SPDX Apache-2.0 license headers
license-check:
    python tools/licensing.py --check

# Apply missing SPDX Apache-2.0 license headers
license-fix:
    python tools/licensing.py --fix

# Lint Python tooling with Ruff
lint:
    ruff check tools/

# Compile C acceleration shims with strict warning flags
[unix]
shims:
    gcc -Wall -Wextra -Werror -c shim/simd.c
    rm -f *.o

[windows]
shims:
    gcc -Wall -Wextra -Werror -c shim/simd.c
    Remove-Item -Force -ErrorAction SilentlyContinue *.o
