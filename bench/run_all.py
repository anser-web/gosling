# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors
"""Cross-runtime benchmark harness measuring speed and OS peak memory on Windows."""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / "bench" / "build"


class PROCESS_MEMORY_COUNTERS_EX(ctypes.Structure):
    _fields_ = [
        ("cb", wt.DWORD),
        ("PageFaultCount", wt.DWORD),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
        ("PrivateUsage", ctypes.c_size_t),
    ]


psapi = ctypes.WinDLL("psapi.dll")
psapi.GetProcessMemoryInfo.argtypes = [
    wt.HANDLE,
    ctypes.POINTER(PROCESS_MEMORY_COUNTERS_EX),
    wt.DWORD,
]
psapi.GetProcessMemoryInfo.restype = wt.BOOL


def run_and_measure(cmd: list[str]) -> tuple[list[tuple[str, str, int, int, int, int]], int, int]:
    """Run command, parse RESULT lines, and collect exact OS peak RSS & private commit (bytes)."""
    proc = subprocess.Popen(
        cmd,
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    stdout, stderr = proc.communicate()
    pmc = PROCESS_MEMORY_COUNTERS_EX()
    pmc.cb = ctypes.sizeof(pmc)
    peak_rss = 0
    peak_private = 0
    if hasattr(proc, "_handle") and proc._handle:
        if psapi.GetProcessMemoryInfo(int(proc._handle), ctypes.byref(pmc), pmc.cb):
            peak_rss = int(pmc.PeakWorkingSetSize)
            peak_private = int(pmc.PeakPagefileUsage)

    if proc.returncode != 0:
        print(f"FAILED ({proc.returncode}): {' '.join(cmd)}", file=sys.stderr)
        print(stdout, file=sys.stderr)
        print(stderr, file=sys.stderr)
        sys.exit(1)

    rows = []
    for line in stdout.splitlines():
        if line.startswith("RESULT|"):
            parts = line.split("|")
            rows.append((parts[1], parts[2], int(parts[3]), int(parts[4]), int(parts[5]), int(parts[6])))
        elif line.startswith("ERROR"):
            print(f"RUNNER ERROR ({' '.join(cmd)}): {line}", file=sys.stderr)
            sys.exit(1)
    return rows, peak_rss, peak_private


def fmt_time(ns: int) -> str:
    if ns >= 1_000_000:
        return f"{ns / 1_000_000:7.2f} ms"
    return f"{ns / 1_000:7.1f} us"


def main() -> None:
    runners: list[tuple[str, list[str], Path | None]] = [
        ("gosling", [str(BUILD / "run_gosling.exe")], BUILD / "run_gosling.exe"),
        ("gosling-fuel", [str(BUILD / "run_gosling.exe"), "--fuel"], BUILD / "run_gosling.exe"),
        ("gosling-jit", [str(BUILD / "run_gosling.exe"), "--jit"], BUILD / "run_gosling.exe"),
        ("gosling-jit-fl", [str(BUILD / "run_gosling.exe"), "--jit", "--fuel"], BUILD / "run_gosling.exe"),
        ("wasm3", [str(BUILD / "run_wasm3.exe")], BUILD / "run_wasm3.exe"),
        ("wasm3-gas", [str(BUILD / "run_wasm3.exe"), "--gas"], BUILD / "run_wasm3.exe"),
    ]
    if (BUILD / "run_wamr.exe").exists():
        runners.append(("wamr-fast", [str(BUILD / "run_wamr.exe")], BUILD / "run_wamr.exe"))
    if (BUILD / "run_wazero.exe").exists():
        runners.append(
            ("wazero-interp", [str(BUILD / "run_wazero.exe"), "-engine=interp"], BUILD / "run_wazero.exe")
        )
        runners.append(
            ("wazero-jit", [str(BUILD / "run_wazero.exe"), "-engine=compiler"], BUILD / "run_wazero.exe")
        )
    if "--with-bun" in sys.argv:
        runners.append(("bun-jsc-jit", ["bun", "bench/run_bun.js"], None))

    benches = ["fib_rec", "sieve", "mandelbrot", "arx_mem", "cold_start"]
    table: dict[str, dict[str, int]] = {}
    checksums: dict[str, dict[str, int]] = {}
    mem_stats: dict[str, tuple[int, int, int]] = {}

    for name, cmd, bin_path in runners:
        rows, peak_rss, peak_priv = run_and_measure(cmd)
        bin_kb = int(bin_path.stat().st_size // 1024) if bin_path and bin_path.exists() else 0
        mem_stats[name] = (peak_rss // 1024, peak_priv // 1024, bin_kb)
        table[name] = {}
        for _, bench, res, med_ns, _, _ in rows:
            table[name][bench] = med_ns
            checksums.setdefault(bench, {})[name] = res

    # Verify identical checksums across every runtime
    mismatch = False
    for b in benches:
        vals = set(checksums.get(b, {}).values())
        if len(vals) != 1:
            print(f"CHECKSUM MISMATCH on {b}: {checksums.get(b)}", file=sys.stderr)
            mismatch = True
    if mismatch:
        sys.exit(2)

    print("=== Checksums (all runtimes verified identical) ===")
    for b in benches:
        val = next(iter(checksums[b].values()))
        print(f"  {b:12s} = {val}")

    print("\n=== Execution Latency (median; lower is better) ===")
    header = f"{'Runtime':15s} | " + " | ".join(f"{b:>10s}" for b in benches)
    print(header)
    print("-" * len(header))
    for name, _, _ in runners:
        cols = " | ".join(fmt_time(table[name][b]) for b in benches)
        print(f"{name:15s} | {cols}")

    print("\n=== Speedup vs gosling (<1.0x = gosling faster, >1.0x = competitor faster) ===")
    g = table["gosling"]
    print(header)
    print("-" * len(header))
    for name, _, _ in runners:
        if name == "gosling":
            continue
        cols = " | ".join(f"{g[b] / max(table[name][b], 1):9.2f}x" for b in benches)
        print(f"{name:15s} | {cols}")

    print("\n=== Economy: Peak RSS, Peak Private Commit, Binary Size ===")
    print(f"{'Runtime':15s} | {'Peak RSS':>10s} | {'Peak Priv':>10s} | {'Binary':>10s}")
    print("-" * 55)
    for name, _, _ in runners:
        rss_kb, priv_kb, bin_kb = mem_stats[name]
        bstr = f"{bin_kb:7d} KB" if bin_kb else "       n/a"
        print(f"{name:15s} | {rss_kb:7d} KB | {priv_kb:7d} KB | {bstr}")


if __name__ == "__main__":
    main()
