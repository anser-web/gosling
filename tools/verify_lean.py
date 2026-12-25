#!/usr/bin/env python3

# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""Generate or verify Lean 4 models from gosling Goose source files using hiss."""

from __future__ import annotations

import argparse
import difflib
import hashlib
import os
import platform
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile
from pathlib import Path

HISS_VERSION = "v0.4.1"
HISS_RELEASE_BASE = f"https://github.com/Lemon4ksan/hiss/releases/download/{HISS_VERSION}"
HISS_ASSETS: dict[str, tuple[str, str]] = {
    "linux-x64": (
        f"hiss-{HISS_VERSION}-linux-x64.tar.gz",
        "13ab498e275f7b3eec30b4f26a54d6011d1d4b281b8d31016f2bee5e65570baf",
    ),
    "macos-arm64": (
        f"hiss-{HISS_VERSION}-macos-arm64.tar.gz",
        "1e09b785a8f0b7844fe92d5bb56ca5931cfbb06ea600f9da663fea5516a04077",
    ),
    "windows-x64": (
        f"hiss-{HISS_VERSION}-windows-x64.zip",
        "4f59db48324dc286951dc3f23a85db523b91550ee4bf76e8e275a5ca226ed5d6",
    ),
}

# (source_path, lean_namespace, output_filename, extra_hiss_args)
TARGETS: list[tuple[str, str, str, list[str]]] = [
    ("core/math/ct.goose", "GoslingProofs.Gen.Ct", "Ct.lean", []),
    (
        "core/math/arithmetic.goose",
        "GoslingProofs.Gen.Arithmetic",
        "Arithmetic.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "add_sat_*",
                    "sub_sat_*",
                    "mul_sat_u32",
                    "shl_sat_u64",
                    "add_checked_*",
                    "rem_euclid_i64",
                    "div_euclid_i64",
                    "fast_mod_reduce_i32",
                    "mul_wide_u64",
                    "wymum",
                ]
            ),
        ],
    ),
    (
        "core/math/bits.goose",
        "GoslingProofs.Gen.Bits",
        "Bits.lean",
        [
            "--fn",
            ",".join(
                [
                    "rotl32",
                    "rotr32",
                    "rotl64",
                    "rotr64",
                    "is_pow2_u32",
                    "is_pow2_u64",
                    "next_pow2_u32",
                    "next_pow2_u64",
                    "bswap16",
                    "bswap32",
                    "bswap64",
                    "read_le_*",
                    "read_be_*",
                    "write_be_u16",
                    "write_be_u32",
                    "write_be_u64",
                    "write_be_u16_at",
                    "write_be_u32_at",
                    "write_be_u64_at",
                    "write_le_u16",
                    "write_le_u32",
                    "write_le_u64",
                ]
            ),
        ],
    ),
    (
        "core/math/random.goose",
        "GoslingProofs.Gen.Random",
        "Random.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "splitmix64",
                    "new_wyrand",
                    "new_xoroshiro64_star_star",
                    "new_xoroshiro64",
                    "next_star_u32",
                    "next_u64",
                    "w1rand_next",
                    "fast_range_biased_u32",
                    "fast_range_biased_u64",
                    "fast_range_unbiased_u64",
                ]
            ),
        ],
    ),
    (
        "core/bytes/utf8.goose",
        "GoslingProofs.Gen.Bytes",
        "Bytes.lean",
        ["--follow-imports", "--bounded-loops", "--fn", "is_pure_ascii,find_crlf,validate_utf8"],
    ),
    (
        "wasm/leb128.goose",
        "GoslingProofs.Gen.Leb128",
        "Leb128.lean",
        ["--fn", "decode_*,encode_*"],
    ),
    (
        "wasm/decode.goose",
        "GoslingProofs.Gen.Decode",
        "Decode.lean",
        ["--follow-imports", "--fn", "section_order_rank,parse_global_type"],
    ),
    (
        "wasm/types.goose",
        "GoslingProofs.Gen.Types",
        "Types.lean",
        [
            "--fn",
            ",".join(
                [
                    "is_ref_type",
                    "parse_val_type",
                    "val_i32",
                    "val_u32",
                    "val_i64",
                    "val_u64",
                    "val_funcref",
                    "val_externref",
                    "val_null_ref",
                    "func_type_equals",
                    "as_i32",
                    "as_u32",
                    "as_i64",
                    "as_u64",
                ]
            ),
        ],
    ),
    (
        "wasm/state.goose",
        "GoslingProofs.Gen.State",
        "State.lean",
        [
            "--follow-imports",
            "--fn",
            "wasm_div_rem_i32_s,wasm_div_rem_i64_s,trunc_status_to_trap,charge_fuel,"
            "externref_get,externref_free",
        ],
    ),
    (
        "wasm/host.goose",
        "GoslingProofs.Gen.Host",
        "Host.lean",
        ["--follow-imports", "--fn", "hash_host_route,host_lookup_handler"],
    ),
    (
        "wasm/module.goose",
        "GoslingProofs.Gen.Module",
        "Module.lean",
        [
            "--follow-imports",
            "--fn",
            "hash_export_name,decode_heap_type,decode_val_type_ext,parse_limits",
        ],
    ),
    (
        "wasm/ir_builder.goose",
        "GoslingProofs.Gen.IrBuilder",
        "IrBuilder.lean",
        [
            "--follow-imports",
            "--fn",
            "mem_natural_align_log2,ir_fuel_byte,decode_memarg,ctrl_branch_arity",
        ],
    ),
    (
        "wasm/compile_simd.goose",
        "GoslingProofs.Gen.CompileSimd",
        "CompileSimd.lean",
        ["--follow-imports", "--fn", "simd_mem_align_and_lanes"],
    ),
    (
        "wasm/simd_exec.goose",
        "GoslingProofs.Gen.SimdExec",
        "SimdExec.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "v128_get_*",
                    "v128_set_*",
                    "pack_u32_pair",
                    "sat_i8",
                    "sat_u8",
                    "sat_i16",
                    "sat_u16",
                    "lane8_*",
                    "v128_i8x16_*",
                    "v128_i16x8_*",
                    "v128_i32x4_*",
                    "v128_shuffle",
                    "v128_swizzle",
                    "eval_i8_lane_*",
                    "eval_i16_lane_*",
                ]
            ),
        ],
    ),
    (
        "wasm/linker.goose",
        "GoslingProofs.Gen.Linker",
        "Linker.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "mem0_load_kind",
                    "mem0_store_kind",
                    "remap_ref_qual",
                    "map_u32",
                    "linker_lookup_reg",
                    "linker_find_module",
                    "linker_find_mod_export",
                ]
            ),
        ],
    ),
    (
        "wasm/jit.goose",
        "GoslingProofs.Gen.Jit",
        "Jit.lean",
        [
            "--follow-imports",
            "--fn",
            "jit_is_cold_op,jit_op_category,jit_is_leader,jit_is_loop_head",
        ],
    ),
    (
        "wasm/jit_loop.goose",
        "GoslingProofs.Gen.JitLoop",
        "JitLoop.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "jit_is_cond_branch_op",
                    "jit_mem_op_width",
                    "jit_plan_has_pinned_gpr",
                    "jit_rearm_loop_rc",
                    "jit_count_unpinned_in_op",
                ]
            ),
        ],
    ),
    (
        "wasm/jit_regcache.goose",
        "GoslingProofs.Gen.JitRegcache",
        "JitRegcache.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "rc_reg_off",
                    "rc_bit",
                    "rc_ctz_slot",
                    "rc_gpr_phys",
                    "rc_gpr_prot_bit",
                    "rc_xmm_phys",
                    "rc_xmm_prot_bit",
                    "rc_store_xmm",
                    "rc_pick_slot",
                    "rc_xmm_is_f64",
                    "rc_find_gpr",
                    "rc_find_xmm",
                    "rc_invalidate_mchk",
                    "rc_mark_gpr_dirty",
                    "rc_pin_gpr",
                    "rc_pin_xmm",
                    "rc_clear_no_flush",
                    "rc_flush_masks",
                ]
            ),
        ],
    ),
    (
        "wasm/jit_emit.goose",
        "GoslingProofs.Gen.JitEmit",
        "JitEmit.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "jit_reg_off",
                    "jit_load_const64",
                    "jit_load_const_f64",
                    "jit_emit_update_fast_csp_limit",
                    "jit_emit_frame_ptr",
                    "jit_emit_jmp_pc_eax",
                    "jit_callee_zero_mask",
                ]
            ),
        ],
    ),
    (
        "wasm/jit_x64.goose",
        "GoslingProofs.Gen.JitX64",
        "JitX64.lean",
        [
            "--fn",
            ",".join(
                [
                    "emit_*",
                    "x64_align_nops",
                    "x64_push*",
                    "x64_pop*",
                    "x64_ret",
                    "x64_mov*",
                    "x64_load*",
                    "x64_store*",
                    "x64_lea*",
                    "x64_alu*",
                    "x64_cmp*",
                    "x64_cmovcc",
                    "x64_test*",
                    "x64_imul*",
                    "x64_shift*",
                    "x64_cdq",
                    "x64_div*",
                    "x64_bsr",
                    "x64_bsf",
                    "x64_popcnt",
                    "x64_setcc",
                    "x64_call_rel32",
                    "x64_jcc*",
                    "x64_jmp_rel32",
                    "x64_jmp_reg",
                    "x64_xmm*",
                    "x64_ucomi*",
                    "x64_cvt*",
                    "x64_vzeroupper",
                    "x64_vex*",
                ]
            ),
        ],
    ),
    (
        "wasm/wasi.goose",
        "GoslingProofs.Gen.Wasi",
        "Wasi.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "wasi_fd_close",
                    "wasi_fd_seek",
                    "wasi_poll_oneoff",
                    "wasi_sock_recv",
                    "wasi_sock_send",
                    "wasi_sock_shutdown",
                    "new_wasi_context",
                    "wasi_set_deterministic_rng",
                    "wasi_proc_exit",
                ]
            ),
        ],
    ),
    (
        "wasm/vfs.goose",
        "GoslingProofs.Gen.Vfs",
        "Vfs.lean",
        [
            "--follow-imports",
            "--bounded-loops",
            "--fn",
            "vfs_validate_rel_path,vfs_check_iovs",
        ],
    ),
    (
        "wasm/interp.goose",
        "GoslingProofs.Gen.Interp",
        "Interp.lean",
        ["--follow-imports", "--fn", "interp_const64"],
    ),
    (
        "wasm/interp_cold.goose",
        "GoslingProofs.Gen.InterpCold",
        "InterpCold.lean",
        ["--follow-imports", "--fn", "charge_bulk_fuel,fail_exec"],
    ),
    (
        "wasm/memory.goose",
        "GoslingProofs.Gen.Memory",
        "Memory.lean",
        [
            "--follow-imports",
            "--fn",
            ",".join(
                [
                    "memory_size",
                    "check_bounds",
                    "load_u8",
                    "load_i8_s",
                    "load_u16_le",
                    "load_i16_s",
                    "load_u32_le",
                    "load_i32",
                    "load_u64_le",
                    "load_i64",
                    "store_u8",
                    "load_v128",
                    "mem_load_by_kind",
                ]
            ),
        ],
    ),
    (
        "wasm/table.goose",
        "GoslingProofs.Gen.Table",
        "Table.lean",
        ["--follow-imports", "--fn", "table_size,table_get_raw,table_get,table_set"],
    ),
    (
        "wasm/stack.goose",
        "GoslingProofs.Gen.Stack",
        "Stack.lean",
        ["--follow-imports", "--fn", "init_value_stack,init_control_stack"],
    ),
    (
        "wasm/snapshot.goose",
        "GoslingProofs.Gen.Snapshot",
        "Snapshot.lean",
        ["--follow-imports", "--fn", "clamp_table_limit,clamp_memory_limit"],
    ),
    (
        "wasm/exec.goose",
        "GoslingProofs.Gen.Exec",
        "Exec.lean",
        ["--follow-imports", "--fn", "jit_code_to_trap"],
    ),
]


def detect_platform_key() -> str:
    system = sys.platform
    machine = platform.machine().lower()
    if system.startswith("linux") and machine in ("x86_64", "amd64"):
        return "linux-x64"
    if system == "darwin" and machine in ("arm64", "aarch64"):
        return "macos-arm64"
    if system == "win32" and machine in ("amd64", "x86_64"):
        return "windows-x64"
    raise RuntimeError(f"Unsupported platform for prebuilt hiss binary: {system}/{machine}")


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            digest.update(chunk)
    return digest.hexdigest()


def download_hiss(cache_dir: Path) -> Path:
    key = detect_platform_key()
    archive_name, expected_sha = HISS_ASSETS[key]
    exe_name = "hiss.exe" if key == "windows-x64" else "hiss"
    install_dir = cache_dir / f"hiss-{HISS_VERSION}-{key}"
    exe_path = install_dir / exe_name
    if exe_path.is_file():
        return exe_path

    cache_dir.mkdir(parents=True, exist_ok=True)
    archive_path = cache_dir / archive_name
    url = f"{HISS_RELEASE_BASE}/{archive_name}"
    print(f"Downloading {url}")
    urllib.request.urlretrieve(url, archive_path)

    actual_sha = sha256_file(archive_path)
    if actual_sha != expected_sha:
        archive_path.unlink(missing_ok=True)
        raise RuntimeError(
            f"SHA-256 mismatch for {archive_name}: expected {expected_sha}, got {actual_sha}"
        )

    extract_tmp = cache_dir / f".extract-{key}"
    if extract_tmp.exists():
        shutil.rmtree(extract_tmp)
    extract_tmp.mkdir(parents=True)
    if archive_name.endswith(".tar.gz"):
        with tarfile.open(archive_path, "r:gz") as tf:
            tf.extractall(extract_tmp, filter="data")
    else:
        with zipfile.ZipFile(archive_path, "r") as zf:
            zf.extractall(extract_tmp)

    matches = list(extract_tmp.rglob(exe_name))
    if not matches:
        shutil.rmtree(extract_tmp, ignore_errors=True)
        raise RuntimeError(f"Could not find {exe_name} inside {archive_name}")

    install_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(matches[0], exe_path)
    if key != "windows-x64":
        exe_path.chmod(exe_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    shutil.rmtree(extract_tmp, ignore_errors=True)
    archive_path.unlink(missing_ok=True)
    return exe_path


def find_hiss_bin(repo_root: Path, allow_download: bool) -> Path:
    env_bin = os.environ.get("HISS_BIN")
    if env_bin:
        p = Path(env_bin)
        if not p.is_file():
            raise FileNotFoundError(f"HISS_BIN points to missing file: {p}")
        return p

    exe_name = "hiss.exe" if os.name == "nt" else "hiss"
    local_bin = repo_root / "bin" / exe_name
    if local_bin.is_file():
        return local_bin

    if allow_download:
        cache_dir = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "gosling-hiss"
        return download_hiss(cache_dir)

    raise FileNotFoundError(
        "hiss binary not found. Set HISS_BIN, place it in bin/hiss, or omit --no-download."
    )


def run_target(
    hiss_bin: Path,
    repo_root: Path,
    rel_src: str,
    namespace: str,
    out_path: Path,
    extra_args: list[str],
) -> None:
    rel_posix = rel_src.replace("\\", "/")
    cmd = [
        str(hiss_bin),
        "lean",
        rel_posix,
        "--namespace",
        namespace,
        "--strict",
        "-o",
        str(out_path),
    ]
    if "--follow-imports" in extra_args:
        cmd.extend(["--root", "."])
    cmd.extend(extra_args)
    res = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True, encoding="utf-8")
    if res.returncode != 0:
        raise RuntimeError(
            f"hiss failed for {rel_src} (exit {res.returncode}):\n{res.stdout}{res.stderr}"
        )


def main() -> int:
    parser = argparse.ArgumentParser(description="Translate gosling kernels to Lean 4 with hiss")
    parser.add_argument("--check", action="store_true", help="Fail if committed Gen files differ")
    parser.add_argument(
        "--no-download",
        action="store_true",
        help="Do not download prebuilt hiss release binary if missing",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    hiss_bin = find_hiss_bin(repo_root, allow_download=not args.no_download)
    gen_dir = repo_root / "lean" / "GoslingProofs" / "Gen"
    gen_dir.mkdir(parents=True, exist_ok=True)

    if args.check:
        mismatches = 0
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for rel_src, ns, out_name, extra in TARGETS:
                expected_path = gen_dir / out_name
                actual_path = tmp_dir / out_name
                run_target(hiss_bin, repo_root, rel_src, ns, actual_path, extra)
                if not expected_path.is_file():
                    print(f"MISSING GENERATED: {expected_path.relative_to(repo_root)}")
                    mismatches += 1
                    continue
                exp = expected_path.read_text(encoding="utf-8")
                act = actual_path.read_text(encoding="utf-8")
                if exp != act:
                    diff = difflib.unified_diff(
                        exp.splitlines(keepends=True),
                        act.splitlines(keepends=True),
                        fromfile=str(expected_path.relative_to(repo_root)),
                        tofile=f"generated/{out_name}",
                    )
                    sys.stdout.writelines(diff)
                    mismatches += 1
        expected_names = {out_name for _, _, out_name, _ in TARGETS}
        for extra_file in sorted(gen_dir.glob("*.lean")):
            if extra_file.name not in expected_names:
                print(f"UNEXPECTED GENERATED: {extra_file.relative_to(repo_root)}")
                mismatches += 1
        if mismatches:
            print(f"\nFAIL: {mismatches} generated Lean file(s) out of date.")
            return 1
        print(f"OK: all {len(TARGETS)} generated Lean file(s) match hiss {HISS_VERSION}.")
        return 0

    for rel_src, ns, out_name, extra in TARGETS:
        out_path = gen_dir / out_name
        run_target(hiss_bin, repo_root, rel_src, ns, out_path, extra)
        print(f"Generated {out_path.relative_to(repo_root)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
