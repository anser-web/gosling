#!/usr/bin/env python3

# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""
tools/goose_evolve.py
Closed-loop Goose-native compiler-facts analyzer and Pareto benchmark tracker for gosling.

Measures real Goose compiler outputs (`--stats --bce-lines --stacks`), `goose-lit sloc --smells`,
and freshly compiled `bench/run_gosling.exe` timings across Interp and JIT, recording every
candidate generation under `.lit/cache/evolve/<campaign>.json`.
"""

from __future__ import annotations

import argparse
import collections
import json
import math
import os
import re
import subprocess
import sys
from datetime import UTC, datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EVOLVE_DIR = ROOT / ".lit" / "cache" / "evolve"


def _env() -> dict[str, str]:
    env = os.environ.copy()
    cc_wrapper = ROOT / "tools" / ("gcc_noavx.cmd" if os.name == "nt" else "clutch_cc.sh")
    if cc_wrapper.exists():
        env.setdefault("GOOSE_CC", str(cc_wrapper))
    elif os.name == "nt":
        env.setdefault("GOOSE_CC", "gcc")
    return env


def _run(cmd: list[str], check: bool = False) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(ROOT),
        env=_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=check,
    )


def collect_compiler_facts(entry: str = "bench/run_gosling.goose") -> dict:
    proc = _run(["goose", "check", "--stats", "--bce-lines", "--stacks", entry])
    if proc.returncode != 0:
        raise RuntimeError(f"goose check failed:\n{proc.stdout}\n{proc.stderr}")

    out = proc.stdout + "\n" + proc.stderr
    bce_idx_elided = bce_idx_total = 0
    bce_sl_elided = bce_sl_total = 0
    main_stacks = 0
    fn_stacks: list[tuple[str, int, int]] = []
    kept_by_file: collections.Counter[str] = collections.Counter()
    kept_lines: list[tuple[str, int, int]] = []

    for line in out.splitlines():
        m_bce = re.search(
            r"bce: elided (\d+)/(\d+) index and (\d+)/(\d+) slice checks", line
        )
        if m_bce:
            bce_idx_elided, bce_idx_total = int(m_bce.group(1)), int(m_bce.group(2))
            bce_sl_elided, bce_sl_total = int(m_bce.group(3)), int(m_bce.group(4))
            continue
        m_main = re.search(r"main program:\s+(\d+) data stacks", line)
        if m_main:
            main_stacks = int(m_main.group(1))
            continue
        m_fn = re.match(r"fn ([^:]+): (\d+) own, (\d+) with callees", line.strip())
        if m_fn:
            fn_stacks.append((m_fn.group(1), int(m_fn.group(2)), int(m_fn.group(3))))
            continue
        m_line = re.match(r"bce-line: (.+?):(\d+): (\d+) elided, (\d+) kept", line)
        if m_line and int(m_line.group(4)) > 0:
            rel = m_line.group(1).replace("\\", "/").split("gosling/")[-1]
            kept = int(m_line.group(4))
            kept_by_file[rel] += kept
            kept_lines.append((rel, int(m_line.group(2)), kept))

    return {
        "bce_idx_elided": bce_idx_elided,
        "bce_idx_total": bce_idx_total,
        "bce_idx_kept": bce_idx_total - bce_idx_elided,
        "bce_sl_elided": bce_sl_elided,
        "bce_sl_total": bce_sl_total,
        "bce_sl_kept": bce_sl_total - bce_sl_elided,
        "bce_kept_total": (bce_idx_total - bce_idx_elided)
        + (bce_sl_total - bce_sl_elided),
        "main_stacks": main_stacks,
        "fn_stacks": fn_stacks,
        "kept_by_file": kept_by_file.most_common(20),
        "kept_lines": kept_lines,
    }


def collect_sloc_smells() -> dict:
    proc = _run(["goose-lit", "sloc", "wasm/", "core/", "--smells", "--check-packing"])
    out = proc.stdout + "\n" + proc.stderr
    sloc = 0
    smells = 0
    pack = 0.0
    m = re.search(
        r"SLOC:\s+(\d+)\s+\|\s+Stmts:\s+\d+\s+\|\s+Pack:\s+([\d.]+)\s+\|\s+Comments:\s+\d+\s+\|\s+Smells:\s+(\d+)",
        out,
    )
    if m:
        sloc = int(m.group(1))
        pack = float(m.group(2))
        smells = int(m.group(3))

    per_file: list[str] = []
    for line in out.splitlines():
        if "total=" in line and "u64_loop=" in line:
            per_file.append(line.strip())

    return {
        "ok": proc.returncode == 0,
        "sloc": sloc,
        "pack": pack,
        "smells": smells,
        "per_file": per_file,
    }


def collect_bench_metrics() -> dict:
    exe = ROOT / "bench" / "build" / ("run_gosling.exe" if os.name == "nt" else "run_gosling")
    exe.parent.mkdir(parents=True, exist_ok=True)
    b = _run(["goose", "build", "-O2", "-o", str(exe), "bench/run_gosling.goose"])
    if b.returncode != 0:
        raise RuntimeError(f"failed to build bench/run_gosling.goose:\n{b.stdout}\n{b.stderr}")

    timings: dict[str, dict[str, float]] = {}
    for label, flags in (
        ("interp", []),
        ("jit", ["--jit"]),
        ("jit_fuel", ["--jit", "--fuel"]),
    ):
        p = _run([str(exe), *flags])
        if p.returncode != 0:
            raise RuntimeError(f"bench {label} failed:\n{p.stdout}\n{p.stderr}")
        row_map: dict[str, float] = {}
        for line in p.stdout.splitlines():
            if line.startswith("ERROR"):
                raise RuntimeError(f"bench {label} reported error: {line}")
            if line.startswith("RESULT|"):
                parts = line.split("|")
                row_map[parts[2]] = round(int(parts[4]) / 1000.0, 2)
        for req in ("fib_rec", "sieve", "mandelbrot", "arx_mem", "cold_start"):
            if req not in row_map:
                raise RuntimeError(f"bench {label} missing result for {req}")
        timings[label] = row_map

    jit_m = timings["jit"]
    hot_vals = [
        max(0.1, jit_m.get(k, 1.0))
        for k in ("fib_rec", "sieve", "mandelbrot", "arx_mem")
    ]
    jit_geo_us = round(math.exp(sum(math.log(v) for v in hot_vals) / len(hot_vals)), 2)

    return {
        "timings_us": timings,
        "jit_geo_us": jit_geo_us,
        "cold_start_jit_us": jit_m.get("cold_start", 0.0),
        "cold_start_interp_us": timings["interp"].get("cold_start", 0.0),
        "bin_kb": int(exe.stat().st_size // 1024),
    }


def _pareto_vector(m: dict) -> tuple[float, float, int, int, int]:
    return (
        float(m["bench"]["jit_geo_us"]),
        float(m["bench"]["cold_start_jit_us"]),
        int(m["facts"]["bce_kept_total"]),
        int(m["facts"]["main_stacks"]),
        int(m["sloc"]["smells"]),
    )


def _compare_pareto(cur: dict, best: dict) -> str:
    cv = _pareto_vector(cur)
    bv = _pareto_vector(best)
    better = any(c < b for c, b in zip(cv, bv, strict=True))
    worse = any(c > b for c, b in zip(cv, bv, strict=True))
    if better and not worse:
        return "IMPROVED_PARETO"
    if better and worse:
        return "PARETO_TRADEOFF"
    if not better and not worse:
        return "UNCHANGED"
    return "DOMINATED"


def cmd_analyze(args: argparse.Namespace) -> int:
    facts = collect_compiler_facts(args.entry)
    sloc = collect_sloc_smells()
    print("=== Gosling Goose-Native Compiler Facts ===")
    print(
        f"  BCE index  : {facts['bce_idx_elided']}/{facts['bce_idx_total']} elided "
        f"(kept={facts['bce_idx_kept']})"
    )
    print(
        f"  BCE slice  : {facts['bce_sl_elided']}/{facts['bce_sl_total']} elided "
        f"(kept={facts['bce_sl_kept']})"
    )
    print(f"  Data stacks: {facts['main_stacks']} in main")
    print(f"  SLOC/Smells: {sloc['sloc']} SLOC, pack={sloc['pack']:.2f}, smells={sloc['smells']}")
    print("\nTop kept BCE files:")
    for f, cnt in facts["kept_by_file"][:15]:
        print(f"  {cnt:4d}  {f}")
    if facts["fn_stacks"]:
        print("\nTop functions by data stacks:")
        for fn, own, tot in sorted(facts["fn_stacks"], key=lambda x: (-x[1], -x[2]))[:10]:
            print(f"  {own:3d} own / {tot:3d} total  {fn}")
    if sloc["per_file"]:
        print("\nCompiler smells:")
        for line in sloc["per_file"]:
            print(f"  {line}")
    return 0


def _load_campaign(name: str) -> tuple[Path, dict]:
    EVOLVE_DIR.mkdir(parents=True, exist_ok=True)
    path = EVOLVE_DIR / f"{name}.json"
    if path.exists():
        return path, json.loads(path.read_text(encoding="utf-8"))
    return path, {"campaign": name, "generations": []}


def _measure_generation(quick: bool) -> tuple[bool, str, dict]:
    fmt = _run(
        ["goose", "format", "--check", "gosling.goose", "core", "wasm", "tests", "examples", "bench", "tools/blackbox/harness.goose"]
    )
    if fmt.returncode != 0:
        return False, "goose format --check failed", {}
    chk = _run(["goose-lit", "check", "."])
    if chk.returncode != 0:
        return False, f"goose-lit check failed:\n{chk.stdout[-500:]}", {}

    facts = collect_compiler_facts()
    sloc = collect_sloc_smells()
    if not sloc["ok"]:
        return False, "goose-lit sloc --check-packing failed", {}

    test_cmds = (
        [["goose-lit", "tests/jit_test.goose"], ["goose-lit", "tests/realworld_integration_test.goose"]]
        if quick
        else [["goose-lit", "tests"]]
    )
    for tcmd in test_cmds:
        tst = _run(tcmd)
        if tst.returncode != 0:
            return False, f"tests failed ({' '.join(tcmd)}):\n{tst.stdout[-800:]}", {}

    bench = collect_bench_metrics()
    return True, "ok", {"facts": facts, "sloc": sloc, "bench": bench}


def cmd_init_or_eval(args: argparse.Namespace, is_init: bool) -> int:
    path, data = _load_campaign(args.campaign)
    if is_init:
        data = {"campaign": args.campaign, "generations": []}

    ok, msg, metrics = _measure_generation(args.quick)
    if not ok:
        print(f"[REJECTED_GATE] {msg}")
        return 1

    gen_id = f"gen_{len(data['generations']):04d}"
    verdict = "BASELINE"
    if data["generations"]:
        verdict = _compare_pareto(metrics, data["generations"][0]["metrics"])

    entry = {
        "id": gen_id,
        "timestamp": datetime.now(UTC).isoformat(),
        "note": getattr(args, "note", "baseline") if not is_init else "baseline",
        "verdict": verdict,
        "metrics": {
            "facts": {
                "bce_idx_kept": metrics["facts"]["bce_idx_kept"],
                "bce_sl_kept": metrics["facts"]["bce_sl_kept"],
                "bce_kept_total": metrics["facts"]["bce_kept_total"],
                "main_stacks": metrics["facts"]["main_stacks"],
            },
            "sloc": {
                "sloc": metrics["sloc"]["sloc"],
                "pack": metrics["sloc"]["pack"],
                "smells": metrics["sloc"]["smells"],
            },
            "bench": metrics["bench"],
        },
    }
    data["generations"].append(entry)
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

    b = metrics["bench"]
    jt = b["timings_us"]["jit"]
    print(f"[{verdict}] {gen_id} ({entry['note']})")
    print(
        f"  JIT (us)   : fib={jt.get('fib_rec')} sieve={jt.get('sieve')} "
        f"mandel={jt.get('mandelbrot')} arx={jt.get('arx_mem')} "
        f"geo={b['jit_geo_us']} cold={b['cold_start_jit_us']}"
    )
    print(
        f"  Compiler   : bce_kept={metrics['facts']['bce_kept_total']} "
        f"stacks={metrics['facts']['main_stacks']} smells={metrics['sloc']['smells']} "
        f"sloc={metrics['sloc']['sloc']} bin={b['bin_kb']}KB"
    )
    return 0


def cmd_status(args: argparse.Namespace) -> int:
    path, data = _load_campaign(args.campaign)
    if not data["generations"]:
        print(f"No generations recorded for campaign '{args.campaign}'.")
        return 0
    print(f"Campaign: {args.campaign} ({path})")
    print(
        f"{'GEN':<9} {'VERDICT':<16} {'JIT_GEO':>8} {'COLD':>7} {'FIB':>8} "
        f"{'SIEVE':>7} {'MANDEL':>8} {'ARX':>7} {'BCE':>5} {'STK':>4} {'SML':>4}  NOTE"
    )
    for g in data["generations"]:
        m = g["metrics"]
        jt = m["bench"]["timings_us"]["jit"]
        print(
            f"{g['id']:<9} {g['verdict']:<16} {m['bench']['jit_geo_us']:>8.1f} "
            f"{m['bench']['cold_start_jit_us']:>7.1f} {jt.get('fib_rec', 0):>8.1f} "
            f"{jt.get('sieve', 0):>7.1f} {jt.get('mandelbrot', 0):>8.1f} "
            f"{jt.get('arx_mem', 0):>7.1f} {m['facts']['bce_kept_total']:>5d} "
            f"{m['facts']['main_stacks']:>4d} {m['sloc']['smells']:>4d}  {g['note']}"
        )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Goose-native Pareto evolution tool for gosling.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_an = sub.add_parser("analyze", help="Inspect BCE kept checks, data stacks, and smells.")
    p_an.add_argument("--entry", default="bench/run_gosling.goose")

    p_init = sub.add_parser("init", help="Record gen_0000 baseline for a campaign.")
    p_init.add_argument("campaign")
    p_init.add_argument("--quick", action="store_true", help="Run fast JIT+realworld tests only.")

    p_ev = sub.add_parser("eval", help="Evaluate current edits against gates and Pareto frontier.")
    p_ev.add_argument("campaign")
    p_ev.add_argument("--note", default="candidate")
    p_ev.add_argument("--quick", action="store_true", help="Run fast JIT+realworld tests only.")

    p_st = sub.add_parser("status", help="Show campaign Pareto history.")
    p_st.add_argument("campaign")

    args = parser.parse_args()
    if args.cmd == "analyze":
        return cmd_analyze(args)
    if args.cmd == "init":
        return cmd_init_or_eval(args, is_init=True)
    if args.cmd == "eval":
        return cmd_init_or_eval(args, is_init=False)
    if args.cmd == "status":
        return cmd_status(args)
    return 1


if __name__ == "__main__":
    sys.exit(main())
