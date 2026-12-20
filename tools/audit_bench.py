# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""Gosling black-box security, Wasm 3.0 soundness, and differential fuzzing bench.

Usage:
    python tools/audit_bench.py                     # run all 5 suites
    python tools/audit_bench.py --suite jit         # filter suites by substring
    python tools/audit_bench.py --fuzz-count 500    # run 500 structural differential modules
    python tools/audit_bench.py --oracle none       # skip Bun/JSC oracle
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

from blackbox import (
    suite_diff_fuzzer,
    suite_jit_security,
    suite_malformed_chaos,
    suite_vfs_snap_linker,
    suite_wasm3_soundness,
)
from blackbox.wasm_asm import AuditCaseResult, HarnessRunner


def build_harness(tmp_dir: Path) -> Path:
    exe_name = "harness.exe" if os.name == "nt" else "harness"
    out_exe = tmp_dir / exe_name
    harness_src = ROOT / "tools" / "blackbox" / "harness.goose"
    env = os.environ.copy()
    cc_wrapper = ROOT / "tools" / ("gcc_noavx.cmd" if os.name == "nt" else "clutch_cc.sh")
    if not env.get("GOOSE_CC"):
        if cc_wrapper.exists():
            env["GOOSE_CC"] = str(cc_wrapper)
        elif os.name == "nt":
            env["GOOSE_CC"] = "gcc"
    cmd = ["goose", "build", "-O2", "-o", str(out_exe), str(harness_src)]
    print(f"[build] {' '.join(cmd)}", flush=True)
    proc = subprocess.run(cmd, cwd=str(ROOT), env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Failed to build blackbox harness (rc={proc.returncode})")
    return out_exe


def main() -> int:
    parser = argparse.ArgumentParser(description="Run gosling black-box security & differential audit bench.")
    parser.add_argument(
        "--suite",
        action="append",
        default=[],
        help="Substring filter for suite names (repeatable, e.g. '--suite jit --suite wasm3').",
    )
    parser.add_argument("--fuzz-count", type=int, default=120, help="Number of random structural fuzz modules (default: 120).")
    parser.add_argument("--chaos-count", type=int, default=120, help="Number of byte-mutation chaos cases (default: 120).")
    parser.add_argument("--seed", type=int, default=20261129, help="PRNG seed for reproducible fuzzing.")
    parser.add_argument("--oracle", choices=("auto", "bun", "none"), default="auto", help="External Wasm oracle mode.")
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 4), help="Parallel worker threads.")
    parser.add_argument("--verbose", action="store_true", help="Print every passing case.")
    args = parser.parse_args()

    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="gosling_audit_") as tmp_str:
        tmp_dir = Path(tmp_str)
        harness_exe = build_harness(tmp_dir)
        runner = HarnessRunner(harness_exe, tmp_dir / "cases", oracle_mode=args.oracle)
        oracle_label = "bun" if runner.bun_bin else "none"
        print(f"[bench] oracle={oracle_label} jobs={args.jobs} seed={args.seed}", flush=True)

        suite_builders = [
            ("jit_security", lambda: suite_jit_security.build_cases(runner)),
            ("wasm3_soundness", lambda: suite_wasm3_soundness.build_cases(runner)),
            ("malformed_chaos", lambda: suite_malformed_chaos.build_cases(runner, chaos_count=args.chaos_count, seed=args.seed)),
            ("vfs_snap_linker", lambda: suite_vfs_snap_linker.build_cases(runner)),
            ("diff_fuzzer", lambda: suite_diff_fuzzer.build_cases(runner, fuzz_count=args.fuzz_count, seed=args.seed)),
        ]

        tasks = []
        for sname, fn in suite_builders:
            if args.suite and not any(flt in sname for flt in args.suite):
                continue
            tasks.extend(fn())

        if not tasks:
            print(f"No suites matched --suite={args.suite!r}", file=sys.stderr)
            return 1

        results: list[AuditCaseResult] = []
        with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
            futs = [pool.submit(task) for task in tasks]
            for fut in as_completed(futs):
                res = fut.result()
                results.append(res)
                if not res.passed:
                    print(f"  [FAIL] {res.suite}::{res.name}", flush=True)
                    for iss in res.issues:
                        print(f"         ! {iss}", flush=True)
                elif args.verbose:
                    print(f"  [PASS] {res.suite}::{res.name} ({res.gosling_status})", flush=True)

    by_suite: dict[str, list[AuditCaseResult]] = defaultdict(list)
    for r in results:
        by_suite[r.suite].append(r)

    elapsed = time.monotonic() - t0
    total_pass = sum(1 for r in results if r.passed)
    total_fail = len(results) - total_pass

    print("\n" + "=" * 78)
    print(f"gosling Black-Box Audit Bench Summary (elapsed={elapsed:.2f}s, oracle={oracle_label})")
    for sname in sorted(by_suite):
        sres = by_suite[sname]
        sp = sum(1 for r in sres if r.passed)
        sf = len(sres) - sp
        status = "PASS" if sf == 0 else "FAIL"
        print(f"  [{status}] {sname:<18} {sp:>4}/{len(sres):<4} passed ({sf} failed)")
    print("-" * 78)
    print(f"  TOTAL: {total_pass}/{len(results)} passed, {total_fail} failed")
    print("=" * 78)
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
