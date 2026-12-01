# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""Wasm 1.0/2.0/3.0 binary assembler and differential harness runner."""

from __future__ import annotations

import shutil
import struct
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

# ---- LEB128 ----


def uleb(n: int) -> bytes:
    assert n >= 0
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)


def sleb(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if (n == 0 and (b & 0x40) == 0) or (n == -1 and (b & 0x40) != 0):
            out.append(b)
            break
        out.append(b | 0x80)
    return bytes(out)


def sleb32(n: int) -> bytes:
    n &= 0xFFFFFFFF
    if n >= 0x80000000:
        n -= 0x100000000
    return sleb(n)


def sleb64(n: int) -> bytes:
    n &= 0xFFFFFFFFFFFFFFFF
    if n >= 0x8000000000000000:
        n -= 0x10000000000000000
    return sleb(n)


# ---- Types ----

T_I32 = b"\x7f"
T_I64 = b"\x7e"
T_F32 = b"\x7d"
T_F64 = b"\x7c"
T_V128 = b"\x7b"
T_FUNCREF = b"\x70"
T_EXTERNREF = b"\x6f"
T_EXNREF = b"\x69"
T_VOID = b"\x40"


def t_ref_null(ht: int) -> bytes:
    return b"\x63" + sleb(ht)


def t_ref(ht: int) -> bytes:
    return b"\x64" + sleb(ht)


def vec(items: list[bytes]) -> bytes:
    return uleb(len(items)) + b"".join(items)


def name(s: str | bytes) -> bytes:
    b = s.encode("utf-8") if isinstance(s, str) else s
    return uleb(len(b)) + b


def section(sec_id: int, payload: bytes) -> bytes:
    return bytes([sec_id]) + uleb(len(payload)) + payload


def func_type(params: list[bytes], results: list[bytes]) -> bytes:
    return b"\x60" + vec(params) + vec(results)


def sub_type(supers: list[int], comptype: bytes, final: bool = False) -> bytes:
    tag = b"\x4f" if final else b"\x50"
    return tag + uleb(len(supers)) + b"".join(uleb(s) for s in supers) + comptype


def rec_group(subtypes: list[bytes]) -> bytes:
    return b"\x4e" + vec(subtypes)


def limits(min_v: int, max_v: int | None = None, is64: bool = False) -> bytes:
    flags = (4 if is64 else 0) | (1 if max_v is not None else 0)
    out = bytes([flags]) + uleb(min_v)
    if max_v is not None:
        out += uleb(max_v)
    return out


def table_type(
    reftype: bytes,
    min_v: int,
    max_v: int | None = None,
    is64: bool = False,
    init_expr: bytes | None = None,
) -> bytes:
    if init_expr is not None:
        return b"\x40\x00" + reftype + limits(min_v, max_v, is64) + init_expr + b"\x0b"
    return reftype + limits(min_v, max_v, is64)


def memarg(align: int, offset: int, mem_idx: int = 0) -> bytes:
    if mem_idx == 0:
        return uleb(align) + uleb(offset)
    return uleb(align | 0x40) + uleb(mem_idx) + uleb(offset)


def func_body(locals_list: list[tuple[int, bytes]], code: bytes) -> bytes:
    loc_bytes = uleb(len(locals_list)) + b"".join(uleb(cnt) + ty for cnt, ty in locals_list)
    body = loc_bytes + code + b"\x0b"
    return uleb(len(body)) + body


def build_module(
    types: list[bytes] | None = None,
    imports: list[bytes] | None = None,
    funcs: list[int] | None = None,
    tables: list[bytes] | None = None,
    memories: list[bytes] | None = None,
    tags: list[int] | None = None,
    globals_list: list[bytes] | None = None,
    exports: list[tuple[str, int, int]] | None = None,
    start: int | None = None,
    elems: list[bytes] | None = None,
    data_count: int | None = None,
    codes: list[bytes] | None = None,
    datas: list[bytes] | None = None,
) -> bytes:
    out = bytearray(b"\x00asm\x01\x00\x00\x00")
    if types is not None:
        out += section(1, vec(types))
    if imports is not None:
        out += section(2, vec(imports))
    if funcs is not None:
        out += section(3, uleb(len(funcs)) + b"".join(uleb(f) for f in funcs))
    if tables is not None:
        out += section(4, vec(tables))
    if memories is not None:
        out += section(5, vec(memories))
    if tags is not None:
        out += section(13, uleb(len(tags)) + b"".join(b"\x00" + uleb(t) for t in tags))
    if globals_list is not None:
        out += section(6, vec(globals_list))
    if exports is not None:
        exps = [name(n) + bytes([kind]) + uleb(idx) for n, kind, idx in exports]
        out += section(7, vec(exps))
    if start is not None:
        out += section(8, uleb(start))
    if elems is not None:
        out += section(9, vec(elems))
    if data_count is not None:
        out += section(12, uleb(data_count))
    if codes is not None:
        out += section(10, vec(codes))
    if datas is not None:
        out += section(11, vec(datas))
    return bytes(out)


# ---- Common instruction builders ----


def i32_const(v: int) -> bytes:
    return b"\x41" + sleb32(v)


def i64_const(v: int) -> bytes:
    return b"\x42" + sleb64(v)


def f32_const_bits(bits: int) -> bytes:
    return b"\x43" + struct.pack("<I", bits & 0xFFFFFFFF)


def f64_const_bits(bits: int) -> bytes:
    return b"\x44" + struct.pack("<Q", bits & 0xFFFFFFFFFFFFFFFF)


def f32_const(v: float) -> bytes:
    return b"\x43" + struct.pack("<f", v)


def f64_const(v: float) -> bytes:
    return b"\x44" + struct.pack("<d", v)


def v128_const(lo: int, hi: int) -> bytes:
    return b"\xfd" + uleb(12) + struct.pack("<QQ", lo & 0xFFFFFFFFFFFFFFFF, hi & 0xFFFFFFFFFFFFFFFF)


def local_get(i: int) -> bytes:
    return b"\x20" + uleb(i)


def local_set(i: int) -> bytes:
    return b"\x21" + uleb(i)


def local_tee(i: int) -> bytes:
    return b"\x22" + uleb(i)


def global_get(i: int) -> bytes:
    return b"\x23" + uleb(i)


def global_set(i: int) -> bytes:
    return b"\x24" + uleb(i)


def br(label: int) -> bytes:
    return b"\x0c" + uleb(label)


def br_if(label: int) -> bytes:
    return b"\x0d" + uleb(label)


def call(f: int) -> bytes:
    return b"\x10" + uleb(f)


def call_indirect(ty: int, tbl: int = 0) -> bytes:
    return b"\x11" + uleb(ty) + uleb(tbl)


def return_call(f: int) -> bytes:
    return b"\x12" + uleb(f)


def return_call_indirect(ty: int, tbl: int = 0) -> bytes:
    return b"\x13" + uleb(ty) + uleb(tbl)


def call_ref(ty: int) -> bytes:
    return b"\x14" + uleb(ty)


def return_call_ref(ty: int) -> bytes:
    return b"\x15" + uleb(ty)


# ---- Differential harness runner ----


def is_f32_nan(hex8: str) -> bool:
    u = int(hex8, 16)
    return (u & 0x7F800000) == 0x7F800000 and (u & 0x007FFFFF) != 0


def is_f64_nan(hex16: str) -> bool:
    u = int(hex16, 16)
    return (u & 0x7FF0000000000000) == 0x7FF0000000000000 and (u & 0x000FFFFFFFFFFFFF) != 0


def vals_match_oracle(gosling_val: str, oracle_val: str, strict_nan_bits: bool = False) -> bool:
    if gosling_val == oracle_val:
        return True
    if gosling_val == "void" or oracle_val == "void":
        return gosling_val == oracle_val
    gp = gosling_val.split(",")
    bp = oracle_val.split(",")
    if len(gp) != len(bp):
        return False
    for g, b in zip(gp, bp, strict=True):
        if g == b:
            continue
        if strict_nan_bits:
            return False
        gt, gh = g.split(":", 1)
        bt, bh = b.split(":", 1)
        if gt != bt:
            return False
        if gt == "f32" and is_f32_nan(gh) and is_f32_nan(bh):
            continue
        if gt == "f64" and is_f64_nan(gh) and is_f64_nan(bh):
            continue
        if gt in ("funcref", "externref", "exnref") and bh == "nonnull" and gh != "ffffffff":
            continue
        return False
    return True


def parse_harness_output(stdout: str) -> dict[str, list[str]]:
    res: dict[str, list[str]] = {}
    for line in stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        res[parts[0]] = parts[1:]
    return res


def parse_outcome(
    toks: list[str],
) -> tuple[tuple[str, str, str | None, str | None], int | None, int | None]:
    kind = toks[0]
    mem_h: str | None = None
    glob_h: str | None = None
    yields: int | None = None
    rem: int | None = None
    val_parts: list[str] = []
    for tok in toks[1:]:
        if tok.startswith("mem="):
            mem_h = tok
        elif tok.startswith("glob="):
            glob_h = tok
        elif tok.startswith("yields="):
            yields = int(tok[7:])
        elif tok.startswith("rem="):
            rem = int(tok[4:])
        else:
            val_parts.append(tok)
    return (kind, " ".join(val_parts), mem_h, glob_h), yields, rem


@dataclass
class AuditCaseResult:
    suite: str
    name: str
    issues: list[str] = field(default_factory=list)
    gosling_status: str = ""
    oracle_status: str = ""

    @property
    def passed(self) -> bool:
        return len(self.issues) == 0


class HarnessRunner:
    """Executes Wasm test modules against the compiled gosling harness and optional Bun oracle."""

    def __init__(self, harness_exe: Path, work_dir: Path, oracle_mode: str = "auto") -> None:
        self.harness_exe = str(harness_exe)
        self.work_dir = work_dir
        self.work_dir.mkdir(parents=True, exist_ok=True)
        self.bun_script = str(Path(__file__).parent / "bun_oracle.mjs")
        bun_path = shutil.which("bun")
        if oracle_mode == "none":
            self.bun_bin: str | None = None
        elif oracle_mode == "bun":
            if not bun_path:
                raise RuntimeError("--oracle bun requested, but `bun` was not found on PATH")
            self.bun_bin = bun_path
        else:
            self.bun_bin = bun_path

    def write_case(self, case_name: str, wasm_bytes: bytes) -> Path:
        safe = "".join(c if (c.isalnum() or c in "_-.") else "_" for c in case_name)
        p = self.work_dir / f"{safe}.wasm"
        p.write_bytes(wasm_bytes)
        return p

    def run_validate(
        self,
        suite: str,
        case_name: str,
        wasm_bytes: bytes,
        expect_valid: bool | None = None,
        check_oracle: bool = True,
    ) -> AuditCaseResult:
        p = self.write_case(case_name, wasm_bytes)
        res = AuditCaseResult(suite=suite, name=case_name)
        try:
            proc = subprocess.run(
                [self.harness_exe, "validate", str(p)],
                capture_output=True,
                text=True,
                timeout=10,
            )
        except subprocess.TimeoutExpired:
            res.issues.append("HANG during gosling validate (>10s)")
            return res

        if proc.returncode != 0:
            res.issues.append(f"CRASH rc={proc.returncode} stderr={proc.stderr[:200]}")
            return res

        out = proc.stdout.strip()
        res.gosling_status = out
        g_valid = out.startswith("VALID_OK")
        if expect_valid is not None and g_valid != expect_valid:
            res.issues.append(f"EXPECTED valid={expect_valid}, got {out}")

        if check_oracle and self.bun_bin:
            try:
                rb = subprocess.run(
                    [self.bun_bin, self.bun_script, "validate", str(p)],
                    capture_output=True,
                    text=True,
                    timeout=10,
                )
                bout = rb.stdout.strip()
                res.oracle_status = bout
                b_valid = bout.startswith("BUN_VALID_OK")
                if g_valid != b_valid and expect_valid is None:
                    res.issues.append(f"ORACLE_DIFF: gosling={out} | bun={bout}")
            except subprocess.TimeoutExpired:
                res.oracle_status = "BUN_TIMEOUT"

        return res

    def run_diff(
        self,
        suite: str,
        case_name: str,
        wasm_bytes: bytes,
        export_name: str = "main",
        args: list[str] | None = None,
        ret_types: list[str] | None = None,
        fuel_slices: bool = True,
        check_oracle: bool = True,
        expect_trap: bool = False,
        expect_val: str | None = None,
        extra_flags: list[str] | None = None,
        timeout_s: float = 15.0,
    ) -> AuditCaseResult:
        args = args or []
        ret_types = ret_types if ret_types is not None else ["i32"]
        extra_flags = extra_flags or []
        p = self.write_case(case_name, wasm_bytes)
        res = AuditCaseResult(suite=suite, name=case_name)

        cmd = [self.harness_exe, "run", str(p), export_name, *args, *extra_flags]
        if not fuel_slices:
            cmd.append("--no-fuel")

        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        except subprocess.TimeoutExpired:
            res.issues.append(f"HANG in harness (>{timeout_s}s)")
            return res

        if proc.returncode != 0:
            res.issues.append(f"CRASH rc={proc.returncode} stderr={proc.stderr[:250]}")
            return res

        parsed = parse_harness_output(proc.stdout)
        if "DECODE_ERR" in parsed or "VALIDATE_ERR" in parsed:
            err = " ".join(parsed.get("DECODE_ERR") or parsed.get("VALIDATE_ERR") or [])
            res.gosling_status = f"ERR {err}"
            res.issues.append(f"UNEXPECTED_REJECT: {err}")
            return res

        interp = parsed.get("INTERP") or parsed.get("INTERP_INST")
        jit = parsed.get("JIT") or parsed.get("JIT_INST")
        if not interp or not jit:
            res.issues.append(f"MISSING_OUTPUT: {proc.stdout[:250]}")
            return res

        i_sig, _, _ = parse_outcome(interp)
        j_sig, _, _ = parse_outcome(jit)
        res.gosling_status = f"{i_sig[0]} {i_sig[1]}"

        if i_sig != j_sig:
            res.issues.append(f"INTERP_VS_JIT: INTERP={i_sig} != JIT={j_sig}")
        if expect_trap and i_sig[0] != "TRAP":
            res.issues.append(f"EXPECTED_TRAP but got {i_sig}")
        if expect_val is not None and (i_sig[0] != "OK" or i_sig[1] != expect_val):
            res.issues.append(f"EXPECTED_VAL {expect_val}, got {i_sig[0]} {i_sig[1]}")

        ifd = parsed.get("INTERP_FUEL_DIRECT")
        jfd = parsed.get("JIT_FUEL_DIRECT")
        ifd_sig, _, ifd_rem = parse_outcome(ifd) if ifd else (None, None, None)
        jfd_sig, _, jfd_rem = parse_outcome(jfd) if jfd else (None, None, None)

        if ifd_rem is not None and ifd_rem > 10**15:
            res.issues.append(f"FUEL_U64_UNDERFLOW in INTERP_FUEL_DIRECT: rem={ifd_rem}")
        if jfd_rem is not None and jfd_rem > 10**15:
            res.issues.append(f"FUEL_U64_UNDERFLOW in JIT_FUEL_DIRECT: rem={jfd_rem}")
        if ifd_sig is not None and jfd_sig is not None and ifd_sig != jfd_sig:
            res.issues.append(f"INTERP_FUEL_VS_JIT_FUEL: {ifd_sig} != {jfd_sig}")
        if (
            jfd_sig is not None
            and not (jfd_sig[0] == "TRAP" and jfd_sig[1] == "execution fuel exhausted")
            and jfd_sig != i_sig
        ):
            res.issues.append(f"JIT_FUEL_MISMATCH: INTERP={i_sig} != JIT_FUEL={jfd_sig}")

        if fuel_slices:
            for sl in (1, 2, 3, 5, 10, 50, 1000000):
                for prefix in ("STEP_INTERP", "STEP_JIT"):
                    row = parsed.get(f"{prefix}_{sl}")
                    if not row:
                        continue
                    if row[0] == "STALL":
                        res.issues.append(f"{prefix}_{sl}_STALL: {row}")
                    else:
                        sig, _, rem = parse_outcome(row)
                        if rem is not None and rem > 10**15:
                            res.issues.append(f"FUEL_U64_UNDERFLOW in {prefix}_{sl}: rem={rem}")
                        if sig != i_sig:
                            res.issues.append(f"{prefix}_{sl}_MISMATCH: INTERP={i_sig} != {sig}")

        if check_oracle and self.bun_bin:
            try:
                rb = subprocess.run(
                    [
                        self.bun_bin,
                        self.bun_script,
                        "run",
                        str(p),
                        export_name,
                        *args,
                        "--ret",
                        ",".join(ret_types),
                    ],
                    capture_output=True,
                    text=True,
                    timeout=10,
                )
                bout = rb.stdout.strip()
                res.oracle_status = bout
                if bout.startswith("BUN OK "):
                    bval = bout[len("BUN OK ") :].strip()
                    if i_sig[0] != "OK":
                        res.issues.append(
                            f"GOSLING_TRAPPED_ORACLE_OK: gosling={i_sig} | bun={bout}"
                        )
                    elif not vals_match_oracle(i_sig[1], bval, strict_nan_bits=False):
                        res.issues.append(f"ORACLE_VALUE_DIFF: gosling={i_sig[1]} | bun={bval}")
                elif bout.startswith(("BUN TRAP ", "BUN_INST_TRAP ")):
                    if i_sig[0] != "TRAP":
                        res.issues.append(
                            f"GOSLING_OK_ORACLE_TRAPPED: gosling={i_sig} | bun={bout}"
                        )
            except subprocess.TimeoutExpired:
                res.oracle_status = "BUN_TIMEOUT"

        return res

    def run_linker_diff(
        self,
        suite: str,
        case_name: str,
        wasm_a: bytes,
        wasm_b: bytes,
        export_name: str = "main",
        args: list[str] | None = None,
        expect_val: str | None = None,
        expect_trap: bool = False,
    ) -> AuditCaseResult:
        args = args or []
        pa = self.write_case(f"{case_name}_a", wasm_a)
        pb = self.write_case(f"{case_name}_b", wasm_b)
        res = AuditCaseResult(suite=suite, name=case_name)
        proc = subprocess.run(
            [self.harness_exe, "linker", str(pa), str(pb), export_name, *args],
            capture_output=True,
            text=True,
            timeout=15,
        )
        if proc.returncode != 0:
            res.issues.append(f"CRASH rc={proc.returncode} stderr={proc.stderr[:250]}")
            return res
        parsed = parse_harness_output(proc.stdout)
        li = parsed.get("LINKER_INTERP")
        lj = parsed.get("LINKER_JIT")
        if not li or not lj:
            res.issues.append(f"MISSING_LINKER_OUT: {proc.stdout[:250]}")
            return res
        si, _, _ = parse_outcome(li)
        sj, _, _ = parse_outcome(lj)
        res.gosling_status = f"{si[0]} {si[1]}"
        if si != sj:
            res.issues.append(f"LINKER_INTERP_VS_JIT: {si} != {sj}")
        if expect_trap and si[0] != "TRAP":
            res.issues.append(f"EXPECTED_TRAP got {si}")
        if expect_val is not None and (si[0] != "OK" or si[1] != expect_val):
            res.issues.append(f"EXPECTED_VAL {expect_val}, got {si[0]} {si[1]}")
        return res
