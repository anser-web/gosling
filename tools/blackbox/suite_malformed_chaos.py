# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""Suite 3: Malformed binary decoder, LEB128, UTF-8, limits, and deterministic byte chaos."""

from __future__ import annotations

import random
from collections.abc import Callable

from .wasm_asm import (
    T_FUNCREF,
    T_I32,
    AuditCaseResult,
    HarnessRunner,
    build_module,
    func_body,
    func_type,
    i32_const,
    i64_const,
    limits,
    local_get,
    name,
    section,
    uleb,
)


def build_cases(runner: HarnessRunner, chaos_count: int = 120, seed: int = 20261129) -> list[Callable[[], AuditCaseResult]]:
    suite = "malformed_chaos"
    tasks: list[Callable[[], AuditCaseResult]] = []

    def add_mal(case_name: str, wasm: bytes, expect_valid: bool | None = False) -> None:
        tasks.append(
            lambda n=case_name, w=wasm, e=expect_valid: runner.run_validate(
                suite, n, w, expect_valid=e, check_oracle=False
            )
        )

    # 1. Header & truncation
    for idx, raw in enumerate(
        [
            b"",
            b"\x00",
            b"\x00asm",
            b"\x00asm\x01\x00\x00",
            b"\x00asm\x02\x00\x00\x00",
            b"\x00asm\x00\x00\x00\x00",
            b"BAD!\x01\x00\x00\x00",
            b"\x00asm\x01\x00\x00\x00\x01\x05\x01\x60",
            b"\x00asm\x01\x00\x00\x00\x0e\x00",  # unknown section 14
            b"\x00asm\x01\x00\x00\x00\x03\x01\x00\x01\x01\x00",  # out-of-order sections
        ]
    ):
        add_mal(f"mal_hdr_{idx:02d}", raw, expect_valid=False)

    # 2. Overlong & malformed LEB128
    for idx, raw in enumerate(
        [
            b"\x00asm\x01\x00\x00\x00\x01\x81\x80\x80\x80\x80\x00",  # 6-byte u32 LEB
            b"\x00asm\x01\x00\x00\x00\x01\x06\x01\x60\x00\x00\x80\x80",
            build_module(
                types=[func_type([], [T_I32])],
                funcs=[0],
                codes=[func_body([], b"\x41\x80\x80\x80\x80\x10")],  # bad sign bits in 5th byte of sleb32
            ),
            build_module(
                types=[func_type([], [T_I32])],
                funcs=[0],
                codes=[func_body([], b"\x41\x80\x80\x80\x80\x80\x00")],  # 6-byte sleb32
            ),
        ]
    ):
        add_mal(f"mal_leb_{idx:02d}", raw, expect_valid=False)

    # 3. Invalid UTF-8 in export/import names
    for idx, bad_bytes in enumerate(
        [
            b"\x80",
            b"\xc0\xaf",
            b"\xe0\x80\xaf",
            b"\xed\xa0\x80",  # UTF-16 surrogate U+D800
            b"\xf4\x90\x80\x80",  # > U+10FFFF
            b"\xff",
        ]
    ):
        m_utf = b"\x00asm\x01\x00\x00\x00" + section(1, b"\x01\x60\x00\x00") + section(3, b"\x01\x00") + section(
            7, b"\x01" + name(bad_bytes) + b"\x00\x00"
        ) + section(10, b"\x01\x02\x00\x0b")
        add_mal(f"mal_utf8_{idx:02d}", m_utf, expect_valid=False)

    # 4. Validator soundness edge cases
    add_mal(
        "mal_unreachable_i64_to_i32add",
        build_module(types=[func_type([], [T_I32])], funcs=[0], codes=[func_body([], b"\x00" + i64_const(1) + b"\x6a")]),
        expect_valid=False,
    )
    add_mal(
        "mal_unreachable_select_mismatch",
        build_module(
            types=[func_type([], [T_I32])],
            funcs=[0],
            codes=[func_body([], b"\x00" + i32_const(1) + i64_const(2) + i32_const(0) + b"\x1b")],
        ),
        expect_valid=False,
    )
    add_mal(
        "mal_untyped_select_funcref",
        build_module(
            types=[func_type([], [T_FUNCREF])],
            funcs=[0],
            codes=[func_body([], b"\xd0\x70\xd0\x70" + i32_const(1) + b"\x1b")],
        ),
        expect_valid=False,
    )
    add_mal(
        "mal_start_with_result",
        build_module(types=[func_type([], [T_I32])], funcs=[0], start=0, codes=[func_body([], i32_const(0))]),
        expect_valid=False,
    )
    add_mal(
        "mal_mem_min_gt_max",
        build_module(memories=[limits(5, 2)]),
        expect_valid=False,
    )
    add_mal(
        "mal_mem32_gt_65536",
        build_module(memories=[limits(65537)]),
        expect_valid=False,
    )
    add_mal(
        "mal_datacount_mismatch",
        build_module(memories=[limits(1)], data_count=2, datas=[b"\x01\x00"]),
        expect_valid=False,
    )

    # 5. Deterministic byte-mutation chaos over rich seed modules (must never crash/hang)
    seeds = [
        build_module(
            types=[func_type([T_I32], [T_I32])],
            funcs=[0],
            memories=[limits(1, 2)],
            exports=[("main", 0, 0)],
            codes=[func_body([(2, T_I32)], local_get(0) + i32_const(7) + b"\x6a")],
        ),
        build_module(
            types=[func_type([], [T_I32])],
            funcs=[0],
            tables=[b"\x70\x00\x02"],
            exports=[("main", 0, 0)],
            elems=[b"\x00" + i32_const(0) + b"\x0b\x01\x00"],
            codes=[func_body([], i32_const(0) + b"\x11\x00\x00")],
        ),
        build_module(
            types=[func_type([], [])],
            funcs=[0],
            tags=[0],
            codes=[func_body([], b"\x02\x40\x1f\x40\x01\x00\x00\x00\x08\x00\x0b\x0b")],
        ),
    ]
    rng = random.Random(seed)
    for i in range(chaos_count):
        base = bytearray(rng.choice(seeds))
        op = rng.randint(0, 3)
        if op == 0 and len(base) > 8:
            # Flip 1..3 bytes
            for _ in range(rng.randint(1, 3)):
                pos = rng.randint(8, len(base) - 1)
                base[pos] ^= rng.randint(1, 255)
        elif op == 1 and len(base) > 9:
            # Truncate
            base = base[: rng.randint(8, len(base) - 1)]
        elif op == 2:
            # Splice random bytes
            pos = rng.randint(8, len(base))
            base[pos:pos] = bytes(rng.randint(0, 255) for _ in range(rng.randint(1, 8)))
        else:
            # Corrupt section length
            if len(base) > 10:
                base[9] = rng.choice([0, 1, 0x7F, 0x80, 0xFF])
        add_mal(f"chaos_{i:03d}", bytes(base), expect_valid=None)

    _ = uleb
    return tasks
