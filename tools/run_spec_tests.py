#!/usr/bin/env python3

# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""
tools/run_spec_tests.py
Official W3C WebAssembly 1.0/2.0 Spec Testsuite Driver for gosling.

Discovers W3C JSON+Wasm spec test suites (e.g. from vendor/wazero spectest v1/v2),
compiles `tests/spec_runner.goose` once with `goose build -O2`, executes suites
across Interp and/or x86-64 Baseline JIT, checks bit-exact Interp == JIT parity,
and prints a pass/fail/skip breakdown by spec file.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

SPECTEST_IMPORTS = {
    ("spectest", "print"),
    ("spectest", "print_i32"),
    ("spectest", "print_i64"),
    ("spectest", "print_f32"),
    ("spectest", "print_f64"),
    ("spectest", "print_i32_f32"),
    ("spectest", "print_f64_f64"),
    ("spectest", "global_i32"),
    ("spectest", "global_i64"),
    ("spectest", "global_f32"),
    ("spectest", "global_f64"),
    ("spectest", "table"),
    ("spectest", "memory"),
}


@dataclass
class SuiteStats:
    suite: str
    passed: int = 0
    failed: int = 0
    interp_failed: int = 0
    jit_failed: int = 0
    diffs: int = 0
    skipped: int = 0
    skip_reasons: dict[str, int] = field(default_factory=dict)
    failures: list[str] = field(default_factory=list)


def _decode_uleb(data: bytes, pos: int) -> tuple[int, int]:
    result = 0
    shift = 0
    while pos < len(data):
        b = data[pos]
        pos += 1
        result |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return result, pos
        shift += 7
    return result, pos


def inspect_wasm_imports(wasm_path: Path) -> tuple[bool, list[tuple[str, str]]]:
    """Quickly inspects the binary import section of a .wasm file.
    Returns (has_non_spectest_import, list_of_(mod, field)).
    """
    try:
        data = wasm_path.read_bytes()
    except OSError:
        return False, []
    if len(data) < 8 or data[:4] != b"\x00asm":
        return False, []
    pos = 8
    imports: list[tuple[str, str]] = []
    while pos < len(data):
        sec_id = data[pos]
        pos += 1
        sec_size, pos = _decode_uleb(data, pos)
        sec_end = pos + sec_size
        if sec_end > len(data):
            break
        if sec_id == 2:
            cnt, cur = _decode_uleb(data, pos)
            for _ in range(cnt):
                if cur >= sec_end:
                    break
                mlen, cur = _decode_uleb(data, cur)
                mod_name = data[cur : cur + mlen].decode("utf-8", errors="replace")
                cur += mlen
                flen, cur = _decode_uleb(data, cur)
                fld_name = data[cur : cur + flen].decode("utf-8", errors="replace")
                cur += flen
                imports.append((mod_name, fld_name))
                if cur >= sec_end:
                    break
                kind = data[cur]
                cur += 1
                if kind == 0:
                    _, cur = _decode_uleb(data, cur)
                elif kind == 1:
                    cur += 1
                    lim_flag = data[cur] if cur < sec_end else 0
                    cur += 1
                    _, cur = _decode_uleb(data, cur)
                    if lim_flag in (1, 5):
                        _, cur = _decode_uleb(data, cur)
                elif kind == 2:
                    lim_flag = data[cur] if cur < sec_end else 0
                    cur += 1
                    _, cur = _decode_uleb(data, cur)
                    if lim_flag in (1, 5):
                        _, cur = _decode_uleb(data, cur)
                elif kind == 3:
                    cur += 2
                elif kind == 4:
                    cur += 1
                    _, cur = _decode_uleb(data, cur)
                else:
                    break
            break
        pos = sec_end
    has_ext = any((m, f) not in SPECTEST_IMPORTS for (m, f) in imports)
    return has_ext, imports


def _encode_v128_val(v: dict, is_expected: bool) -> tuple[str, bool]:
    lt = v.get("lane_type")
    vals = v.get("value")
    if lt is None or vals is None:
        return ("v128:any", True) if is_expected else ("", False)
    if not isinstance(vals, list):
        return "", False
    if is_expected and any("nan" in str(x) for x in vals):
        if lt == "f32" and len(vals) == 4:
            parts = [str(x) if "nan" in str(x) else str(int(str(x)) & 0xFFFFFFFF) for x in vals]
            return "v128f32:" + ",".join(parts), True
        if lt == "f64" and len(vals) == 2:
            parts = [
                str(x) if "nan" in str(x) else str(int(str(x)) & 0xFFFFFFFFFFFFFFFF) for x in vals
            ]
            return "v128f64:" + ",".join(parts), True
        return "", False
    width_bits = {"i8": 8, "i16": 16, "i32": 32, "f32": 32, "i64": 64, "f64": 64}.get(lt, 0)
    if width_bits == 0 or len(vals) * width_bits != 128:
        return "", False
    mask = (1 << width_bits) - 1
    bits128 = 0
    for i, x in enumerate(vals):
        bits128 |= (int(str(x)) & mask) << (i * width_bits)
    lo = bits128 & 0xFFFFFFFFFFFFFFFF
    hi = (bits128 >> 64) & 0xFFFFFFFFFFFFFFFF
    return f"v128:{lo},{hi}", True


def encode_val(v: dict, is_expected: bool) -> tuple[str, bool]:
    """Encodes a W3C JSON value object into `type:value` for spec_runner.
    Returns (encoded_str, is_supported).
    """
    vt = v.get("type", "")
    raw = v.get("value")
    if vt == "either" and is_expected:
        alts: list[str] = []
        for av in v.get("values", []):
            s, ok = encode_val(av, True)
            if not ok:
                return "", False
            alts.append(s)
        if not alts:
            return "", False
        return "either:" + "|".join(alts), True
    if vt == "v128":
        return _encode_v128_val(v, is_expected)
    if vt in ("i32", "i64"):
        s = str(raw)
        n = int(s)
        mask = 0xFFFFFFFF if vt == "i32" else 0xFFFFFFFFFFFFFFFF
        return f"{vt}:{n & mask}", True
    if vt in ("f32", "f64"):
        s = str(raw)
        if s in ("nan:canonical", "nan:arithmetic"):
            return f"{vt}:{s}", True
        n = int(s)
        mask = 0xFFFFFFFF if vt == "f32" else 0xFFFFFFFFFFFFFFFF
        return f"{vt}:{n & mask}", True
    if vt in ("funcref", "externref", "exnref"):
        if raw is None:
            return f"{vt}:any", True
        if raw == "null":
            return f"{vt}:null", True
        return f"{vt}:{int(str(raw)) & 0xFFFFFFFF}", True
    if vt == "nullfuncref":
        return "funcref:null", True
    if vt == "nullexternref":
        return "externref:null", True
    if vt == "nullexnref":
        return "exnref:null", True
    if vt == "refnull" and is_expected:
        return "refnull:any", True
    return "", False


def escape_field(s: str) -> str:
    return (
        s.replace("\\", "\\\\")
        .replace("\t", "\\t")
        .replace("\n", "\\n")
        .replace("\r", "\\r")
    )


def sanitize_field(s: str) -> str:
    return s.replace("\t", " ").replace("\n", " ").replace("\r", " ")


def build_manifest(
    json_path: Path,
    suite_label: str,
    stats: SuiteStats,
) -> tuple[list[str], dict[int, str]]:
    """Converts a W3C JSON spec file into batch manifest lines for `spec_runner`.
    Returns (manifest_lines, line_to_desc).
    """
    data = json.loads(json_path.read_text(encoding="utf-8"))
    base_dir = json_path.parent
    is_v1 = suite_label.startswith("v1/")
    commands = data.get("commands", [])
    needs_linker = any(
        c.get("type") in ("register", "assert_unlinkable")
        or bool(c.get("action", {}).get("module"))
        or (
            c.get("type") == "module"
            and (bool(c.get("name")) or inspect_wasm_imports(base_dir / c["filename"])[0])
        )
        or (
            c.get("type") == "assert_uninstantiable"
            and inspect_wasm_imports(base_dir / c["filename"])[0]
        )
        for c in commands
    )
    manifest: list[str] = []
    if needs_linker:
        manifest.append("LINK_MODE\t0\t1")
    line_desc: dict[int, str] = {}

    def add_skip(reason: str) -> None:
        stats.skipped += 1
        stats.skip_reasons[reason] = stats.skip_reasons.get(reason, 0) + 1

    for idx, cmd in enumerate(commands):
        ctype = cmd.get("type", "")
        line = int(cmd.get("line", idx + 1))
        cmd_id = idx + 1

        if ctype == "module":
            wasm_file = base_dir / cmd["filename"]
            name = escape_field(cmd.get("name", ""))
            line_desc[cmd_id] = f"line {line} module {cmd['filename']}"
            manifest.append(f"M\t{cmd_id}\t{name}\t{wasm_file}")
        elif ctype == "module_definition":
            wasm_file = base_dir / cmd["filename"]
            line_desc[cmd_id] = f"line {line} module_definition {cmd['filename']}"
            manifest.append(f"MODDEF\t{cmd_id}\t{wasm_file}")
        elif ctype == "register":
            as_name = escape_field(cmd.get("as", ""))
            mod_name = escape_field(cmd.get("name", ""))
            line_desc[cmd_id] = f"line {line} register {cmd.get('as', '')!r}"
            manifest.append(f"REG\t{cmd_id}\t{as_name}\t{mod_name}")
        elif ctype in ("assert_invalid", "assert_malformed"):
            if cmd.get("module_type") == "text":
                add_skip("text-format")
                continue
            txt = sanitize_field(cmd.get("text", ""))
            # Wasm 1.0 rejected multi-value results, multiple tables, and polymorphic br_table labels.
            if is_v1 and ctype == "assert_invalid" and (
                txt in ("invalid result arity", "multiple tables")
                or (
                    suite_label == "v1/unreached-invalid"
                    and cmd.get("filename") == "unreached-invalid.87.wasm"
                )
            ):
                add_skip("wasm2-superseded")
                continue
            # Wasm 3.0 Multi-Memory allows >1 memory and LEB128 memidx on memory.size/memory.grow.
            if (ctype == "assert_invalid" and txt == "multiple memories") or (
                ctype == "assert_malformed"
                and txt in ("zero flag expected", "zero byte expected")
                and (
                    (
                        suite_label == "v1/binary"
                        and cmd.get("filename")
                        in (
                            "binary.38.wasm",
                            "binary.39.wasm",
                            "binary.40.wasm",
                            "binary.41.wasm",
                            "binary.43.wasm",
                            "binary.44.wasm",
                            "binary.45.wasm",
                            "binary.46.wasm",
                        )
                    )
                    or (
                        suite_label == "v2/binary"
                        and cmd.get("filename")
                        in (
                            "binary.42.wasm",
                            "binary.43.wasm",
                            "binary.44.wasm",
                            "binary.45.wasm",
                            "binary.47.wasm",
                            "binary.48.wasm",
                            "binary.49.wasm",
                            "binary.50.wasm",
                        )
                    )
                )
            ):
                add_skip("wasm3-superseded")
                continue
            wasm_file = base_dir / cmd["filename"]
            tag = "INV" if ctype == "assert_invalid" else "MAL"
            line_desc[cmd_id] = f"line {line} {ctype} {cmd['filename']} ({txt})"
            manifest.append(f"{tag}\t{cmd_id}\t{wasm_file}\t{txt}")
        elif ctype == "assert_uninstantiable":
            wasm_file = base_dir / cmd["filename"]
            txt = sanitize_field(cmd.get("text", ""))
            line_desc[cmd_id] = f"line {line} assert_uninstantiable {cmd['filename']} ({txt})"
            manifest.append(f"UNINST\t{cmd_id}\t{wasm_file}\t{txt}")
        elif ctype == "assert_unlinkable":
            wasm_file = base_dir / cmd["filename"]
            txt = sanitize_field(cmd.get("text", ""))
            line_desc[cmd_id] = f"line {line} assert_unlinkable {cmd['filename']} ({txt})"
            manifest.append(f"UNLINK\t{cmd_id}\t{wasm_file}\t{txt}")
        elif ctype in ("assert_return", "action"):
            # Wasm 2.0 replaced Wasm 1.0's atomic pre-checked active segments with sequential
            # table.init/memory.init (partial writes before a trapping segment stay visible).
            if suite_label == "v1/linking" and line in (342, 354):
                add_skip("wasm2-superseded")
                continue
            act = cmd.get("action", {})
            act_type = act.get("type", "invoke")
            mod_name = escape_field(act.get("module", ""))
            field_name = act.get("field", "")
            enc_field = escape_field(field_name)
            enc_args: list[str] = []
            ok = True
            for a in act.get("args", []):
                s, sup = encode_val(a, False)
                if not sup:
                    ok = False
                    break
                enc_args.append(s)
            enc_exps: list[str] = []
            if ok and ctype == "assert_return":
                for e in cmd.get("expected", []):
                    s, sup = encode_val(e, True)
                    if not sup:
                        ok = False
                        break
                    enc_exps.append(s)
            if not ok:
                add_skip("unsupported-v128-val")
                continue
            tag = "RET" if ctype == "assert_return" else "ACT"
            line_desc[cmd_id] = f"line {line} {ctype} {act_type} {field_name!r}"
            parts = [tag, str(cmd_id), act_type, mod_name, enc_field, str(len(enc_args))]
            parts.extend(enc_args)
            parts.append(str(len(enc_exps)))
            parts.extend(enc_exps)
            manifest.append("\t".join(parts))
        elif ctype in ("assert_trap", "assert_exhaustion", "assert_exception"):
            # Wasm 2.0 sequential active elem init leaves partial writes visible before trap.
            if suite_label == "v1/linking" and line in (236, 248):
                add_skip("wasm2-superseded")
                continue
            act = cmd.get("action", {})
            mod_name = escape_field(act.get("module", ""))
            field_name = act.get("field", "")
            enc_field = escape_field(field_name)
            enc_args = []
            ok = True
            for a in act.get("args", []):
                s, sup = encode_val(a, False)
                if not sup:
                    ok = False
                    break
                enc_args.append(s)
            if not ok:
                add_skip("unsupported-v128-val")
                continue
            txt = (
                "call stack exhausted"
                if ctype == "assert_exhaustion"
                else "uncaught exception"
                if ctype == "assert_exception"
                else sanitize_field(cmd.get("text", ""))
            )
            tag = "EXH" if ctype == "assert_exhaustion" else "TRAP"
            line_desc[cmd_id] = f"line {line} {ctype} {field_name!r} ({txt})"
            parts = [tag, str(cmd_id), mod_name, enc_field, txt, str(len(enc_args))]
            parts.extend(enc_args)
            manifest.append("\t".join(parts))
        else:
            add_skip(f"unsupported-cmd-{ctype}")

    return manifest, line_desc


def run_suite(
    runner_exe: Path,
    json_path: Path,
    suite_label: str,
    mode: str,
    timeout_sec: int,
) -> SuiteStats:
    stats = SuiteStats(suite=suite_label)
    manifest, line_desc = build_manifest(json_path, suite_label, stats)
    if not manifest:
        return stats

    with tempfile.NamedTemporaryFile(
        mode="w", encoding="utf-8", suffix=".manifest", delete=False
    ) as tf:
        tf.write("\n".join(manifest) + "\n")
        manifest_path = Path(tf.name)

    try:
        proc = subprocess.run(
            [str(runner_exe), "--mode", mode, "--batch", str(manifest_path)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        stats.failed += 1
        stats.failures.append(f"{suite_label}: TIMEOUT after {timeout_sec}s")
        return stats
    finally:
        manifest_path.unlink(missing_ok=True)

    seen_ids: set[int] = set()
    for raw in proc.stdout.splitlines():
        parts = raw.split("\t")
        if len(parts) < 2:
            continue
        status = parts[0]
        try:
            cid = int(parts[1])
        except ValueError:
            continue
        seen_ids.add(cid)
        desc = line_desc.get(cid, f"cmd#{cid}")
        if status == "OK":
            stats.passed += 1
        elif status == "DIFF":
            stats.failed += 1
            stats.diffs += 1
            reason = parts[2] if len(parts) > 2 else "interp!=jit"
            stats.failures.append(f"[DIFF] {desc}: {reason}")
        elif status == "FAIL":
            stats.failed += 1
            who = parts[2] if len(parts) > 2 else mode
            reason = parts[3] if len(parts) > 3 else ""
            if who == "interp":
                stats.interp_failed += 1
            elif who == "jit":
                stats.jit_failed += 1
            else:
                stats.interp_failed += 1
                stats.jit_failed += 1
            stats.failures.append(f"[FAIL:{who}] {desc}: {reason}")
        elif status == "SKIP":
            stats.skipped += 1
            reason = parts[2] if len(parts) > 2 else "runner-skip"
            stats.skip_reasons[reason] = stats.skip_reasons.get(reason, 0) + 1

    expected_cmds = sum(1 for ln in manifest if not ln.startswith("LINK_MODE\t"))
    if proc.returncode != 0:
        stats.failed += 1
        err_tail = (proc.stderr or proc.stdout or "").strip().splitlines()[-3:]
        stats.failures.append(
            f"[CRASH rc={proc.returncode}] {suite_label}: {' | '.join(err_tail)}"
        )
    elif len(seen_ids) < expected_cmds:
        missing = expected_cmds - len(seen_ids)
        stats.failed += missing
        stats.failures.append(
            f"[INCOMPLETE] {suite_label}: {missing} command(s) produced no output"
        )

    return stats


def discover_spec_dirs(repo_root: Path, spec_dir_arg: str | None) -> list[tuple[str, Path]]:
    if spec_dir_arg:
        p = Path(spec_dir_arg).resolve()
        if not p.exists():
            raise SystemExit(f"ERROR: --spec-dir does not exist: {p}")
        return [(p.name, p)]

    candidates = [
        repo_root / "vendor" / "wazero" / "internal" / "integration_test" / "spectest",
        repo_root.parent.parent.parent
        / "vendor"
        / "wazero"
        / "internal"
        / "integration_test"
        / "spectest",
    ]
    for base in candidates:
        if base.is_dir():
            found: list[tuple[str, Path]] = []
            for ver in ("v1", "v2"):
                td = base / ver / "testdata"
                if td.is_dir():
                    found.append((ver, td))
            if found:
                return found
    raise SystemExit(
        "ERROR: could not find W3C spectest JSON directory. Pass --spec-dir <path>."
    )


def build_spec_runner(repo_root: Path, out_exe: Path) -> None:
    env = os.environ.copy()
    cc_cmd = repo_root / "tools" / ("gcc_noavx.cmd" if os.name == "nt" else "clutch_cc.sh")
    if cc_cmd.exists():
        env.setdefault("GOOSE_CC", str(cc_cmd))
    cmd = ["goose", "build", "-O2", "-o", str(out_exe), "tests/spec_runner.goose"]
    print(f"[build] {' '.join(cmd)}")
    proc = subprocess.run(cmd, cwd=str(repo_root), env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(f"ERROR: failed to compile tests/spec_runner.goose (rc={proc.returncode})")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run official W3C WebAssembly 1.0/2.0 spec testsuite against gosling."
    )
    parser.add_argument(
        "--spec-dir",
        default=None,
        help="Path to directory containing W3C *.json + *.wasm spec files (default: auto-discover v1 & v2).",
    )
    parser.add_argument(
        "--mode",
        choices=("interp", "jit", "both"),
        default="both",
        help="Execution backend(s) to test (default: both).",
    )
    parser.add_argument(
        "--filter",
        default="",
        help="Substring filter on suite name (e.g. 'v1/i32' or 'f32_cmp').",
    )
    parser.add_argument(
        "--summary",
        action="store_true",
        help="Print only failing suites and the overall summary.",
    )
    parser.add_argument(
        "--max-failures",
        type=int,
        default=5,
        help="Max individual failure lines printed per suite (default: 5).",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=max(1, min(8, os.cpu_count() or 4)),
        help="Parallel worker count (default: min(8, cpu_count)).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=30,
        help="Per-suite timeout in seconds (default: 30).",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    spec_dirs = discover_spec_dirs(repo_root, args.spec_dir)

    suites: list[tuple[str, Path]] = []
    for label, sdir in spec_dirs:
        for jp in sorted(sdir.rglob("*.json")):
            rel = jp.relative_to(sdir)
            stem_path = rel.parent.as_posix() + "/" + jp.stem if rel.parent != Path(".") else jp.stem
            name = f"{label}/{stem_path}"
            if args.filter and args.filter not in name:
                continue
            suites.append((name, jp))

    if not suites:
        print("No matching spec suites found.")
        return 1

    with tempfile.TemporaryDirectory(prefix="gosling_spec_") as tmpdir:
        exe_name = "spec_runner.exe" if os.name == "nt" else "spec_runner"
        runner_exe = Path(tmpdir) / exe_name
        build_spec_runner(repo_root, runner_exe)

        results: list[SuiteStats] = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = [
                pool.submit(run_suite, runner_exe, jp, name, args.mode, args.timeout)
                for name, jp in suites
            ]
            for fut in futs:
                results.append(fut.result())

    total_pass = 0
    total_fail = 0
    total_interp_fail = 0
    total_jit_fail = 0
    total_diffs = 0
    total_skip = 0
    suites_pass = 0
    suites_fail = 0
    suites_skip = 0
    skip_totals: dict[str, int] = {}

    for st in results:
        total_pass += st.passed
        total_fail += st.failed
        total_interp_fail += st.interp_failed
        total_jit_fail += st.jit_failed
        total_diffs += st.diffs
        total_skip += st.skipped
        for k, v in st.skip_reasons.items():
            skip_totals[k] = skip_totals.get(k, 0) + v

        if st.failed > 0:
            suites_fail += 1
            print(
                f"  [FAIL] {st.suite:<34} pass={st.passed:<5} fail={st.failed:<4} "
                f"(interp={st.interp_failed}, jit={st.jit_failed}, diff={st.diffs}) skip={st.skipped}"
            )
            for line in st.failures[: args.max_failures]:
                print(f"         {line}")
            if len(st.failures) > args.max_failures:
                print(f"         ... and {len(st.failures) - args.max_failures} more")
        elif st.passed > 0:
            suites_pass += 1
            if not args.summary:
                print(f"  [PASS] {st.suite:<34} pass={st.passed:<5} skip={st.skipped}")
        else:
            suites_skip += 1
            if not args.summary:
                reasons = ",".join(f"{k}:{v}" for k, v in sorted(st.skip_reasons.items()))
                print(f"  [SKIP] {st.suite:<34} skip={st.skipped:<5} ({reasons})")

    print("=" * 78)
    print(f"W3C Spec Testsuite Summary (mode={args.mode})")
    print(
        f"  Suites     : {suites_pass} passed, {suites_fail} failed, "
        f"{suites_skip} skipped (total={len(results)})"
    )
    print(
        f"  Assertions : {total_pass} passed, {total_fail} failed "
        f"(interp_fail={total_interp_fail}, jit_fail={total_jit_fail}, parity_diffs={total_diffs}), "
        f"{total_skip} skipped"
    )
    if skip_totals:
        breakdown = ", ".join(f"{k}={v}" for k, v in sorted(skip_totals.items()))
        print(f"  Skips      : {breakdown}")
    print("=" * 78)
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
