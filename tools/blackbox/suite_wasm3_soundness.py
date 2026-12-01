# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""Suite 2: Wasm 3.0 type soundness, rec groups, subtyping, table64/mem64, and EH."""

from __future__ import annotations

from collections.abc import Callable

from .wasm_asm import (
    T_EXNREF,
    T_FUNCREF,
    T_I32,
    T_I64,
    AuditCaseResult,
    HarnessRunner,
    build_module,
    call,
    call_ref,
    func_body,
    func_type,
    i32_const,
    i64_const,
    limits,
    local_get,
    local_set,
    memarg,
    rec_group,
    return_call_ref,
    sleb,
    sub_type,
    t_ref,
    t_ref_null,
    table_type,
    uleb,
)


def build_cases(runner: HarnessRunner) -> list[Callable[[], AuditCaseResult]]:
    suite = "wasm3_soundness"
    tasks: list[Callable[[], AuditCaseResult]] = []

    def add_val(name: str, wasm: bytes, expect_valid: bool, check_oracle: bool = True) -> None:
        tasks.append(
            lambda n=name, w=wasm, e=expect_valid, o=check_oracle: runner.run_validate(
                suite, n, w, expect_valid=e, check_oracle=o
            )
        )

    def add_diff(name: str, wasm: bytes, **kw) -> None:
        tasks.append(lambda n=name, w=wasm, k=kw: runner.run_diff(suite, n, w, **k))

    # --- A. Validator soundness attacks (24+ cases) ---
    t_void = func_type([], [])
    t_i32 = func_type([], [T_I32])
    t_i64 = func_type([], [T_I64])
    t_id = func_type([T_I32], [T_I32])

    # 1. Non-nullable table without init expr -> MUST REJECT
    add_val(
        "w3_tbl_nonnull_no_init",
        build_module(types=[t_void], tables=[table_type(t_ref(0), 0)]),
        expect_valid=False,
    )
    # 2. Non-nullable table with ref.null init expr -> MUST REJECT
    add_val(
        "w3_tbl_nonnull_null_init",
        build_module(types=[t_void], tables=[table_type(t_ref(0), 1, init_expr=b"\xd0\x00")]),
        expect_valid=False,
    )
    # 3. Non-nullable table with valid (ref.func 0) init expr (0x40 0x00) -> MUST PASS & RUN
    m_tbl_init_ok = build_module(
        types=[t_i32],
        funcs=[0, 0],
        tables=[table_type(t_ref(0), 4, init_expr=b"\xd2\x00")],
        exports=[("main", 0, 1)],
        codes=[
            func_body([], i32_const(77)),
            func_body([], i32_const(3) + b"\x25\x00" + call_ref(0)),
        ],
    )
    add_diff("w3_tbl_nonnull_valid_init_exec", m_tbl_init_ok, expect_val="i32:0000004d")

    # 4. table.set / table.grow / table.fill null into non-nullable table -> MUST REJECT
    for op_name, code in [
        ("table_set_null", i32_const(0) + b"\xd0\x00\x26\x00"),
        ("table_grow_null", b"\xd0\x00" + i32_const(1) + b"\xfc" + uleb(15) + uleb(0) + b"\x1a"),
        ("table_fill_null", i32_const(0) + b"\xd0\x00" + i32_const(1) + b"\xfc" + uleb(17) + uleb(0)),
    ]:
        add_val(
            f"w3_{op_name}",
            build_module(
                types=[t_void],
                funcs=[0],
                tables=[table_type(t_ref(0), 1, init_expr=b"\xd2\x00")],
                codes=[func_body([], code)],
            ),
            expect_valid=False,
        )

    # 5. Non-nullable global initialized/set with null or wrong concrete type -> MUST REJECT
    add_val(
        "w3_global_nonnull_init_null",
        build_module(types=[t_void], globals_list=[t_ref(0) + b"\x00\xd0\x00\x0b"]),
        expect_valid=False,
    )
    add_val(
        "w3_global_wrong_concrete_init",
        build_module(
            types=[t_i32, t_i64],
            funcs=[0],
            globals_list=[t_ref(1) + b"\x00\xd2\x00\x0b"],
            codes=[func_body([], i32_const(1))],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_global_ref_func_oob",
        build_module(globals_list=[T_FUNCREF + b"\x00\xd2" + uleb(0xFFFFFFFF) + b"\x0b"]),
        expect_valid=False,
    )

    # 6. Lexical local definite assignment: <256 and >=256 (Black-Box #3) + >512 undo log stress!
    add_val(
        "w3_local_nonnull_loop_escape",
        build_module(
            types=[t_void],
            funcs=[0],
            elems=[b"\x03\x00\x01\x00"],
            codes=[func_body([(1, t_ref(0))], b"\x03\x40\xd2\x00" + local_set(0) + b"\x0b" + local_get(0) + b"\x1a")],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_local_256_nonnull_uninit",
        build_module(
            types=[t_i32],
            funcs=[0],
            codes=[func_body([(256, T_I32), (1, t_ref(0))], local_get(256) + call_ref(0))],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_local_256_nonnull_block_escape",
        build_module(
            types=[t_i32],
            funcs=[0],
            elems=[b"\x03\x00\x01\x00"],
            codes=[
                func_body(
                    [(256, T_I32), (1, t_ref(0))],
                    b"\x02\x40\xd2\x00" + local_set(256) + b"\x0b" + local_get(256) + call_ref(0),
                )
            ],
        ),
        expect_valid=False,
    )
    # Wave 2 stress: initialize 600 extended non-null locals (256..855) INSIDE a block, then read local 800 AFTER block!
    # Tests whether ext_init_undo (cap 512) safely rejects or accurately restores!
    init_600 = b"".join(b"\xd2\x00" + local_set(256 + i) for i in range(600))
    add_val(
        "w3_w2_local_800_undo_overflow_block_escape",
        build_module(
            types=[t_i32],
            funcs=[0],
            elems=[b"\x03\x00\x01\x00"],
            codes=[
                func_body(
                    [(256, T_I32), (600, t_ref(0))],
                    b"\x02\x40" + init_600 + b"\x0b" + local_get(800) + call_ref(0),
                )
            ],
        ),
        expect_valid=False,
    )
    # W2-B5 positive: initializing 600 extended non-null locals (256..855) and reading 855 INSIDE block MUST PASS!
    m_600_ok = build_module(
        types=[t_i32],
        funcs=[0, 0],
        exports=[("main", 0, 1)],
        elems=[b"\x03\x00\x01\x00"],
        codes=[
            func_body([], i32_const(91)),
            func_body(
                [(256, T_I32), (600, t_ref(0))],
                b"\x02" + T_I32 + init_600 + local_get(855) + call_ref(0) + b"\x0b",
            ),
        ],
    )
    add_diff("w3_w2_b5_600_ext_nonnull_locals_valid", m_600_ok, expect_val="i32:0000005b")

    # 7. call_ref / return_call_ref / table.copy / table.init / elem type mismatches -> MUST REJECT
    add_val(
        "w3_call_ref_type_mismatch",
        build_module(
            types=[t_i32, t_i64],
            funcs=[0, 1],
            elems=[b"\x03\x00\x01\x00"],
            codes=[func_body([], i32_const(1)), func_body([], b"\xd2\x00" + call_ref(1))],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_return_call_ref_result_mismatch",
        build_module(
            types=[t_i32, t_i64],
            funcs=[0, 1],
            elems=[b"\x03\x00\x01\x00"],
            codes=[func_body([], i32_const(1)), func_body([], b"\xd2\x00" + return_call_ref(0))],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_table_copy_diff_concrete",
        build_module(
            types=[t_i32, t_i64],
            funcs=[0],
            tables=[table_type(t_ref_null(0), 2), table_type(t_ref_null(1), 2)],
            codes=[func_body([], i32_const(0) + i32_const(0) + i32_const(1) + b"\xfc" + uleb(14) + uleb(1) + uleb(0) + i32_const(0))],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_table_init_wrong_elem_type",
        build_module(
            types=[t_i32, t_i64],
            funcs=[0],
            tables=[table_type(t_ref_null(1), 2)],
            elems=[b"\x05" + t_ref(0) + uleb(1) + b"\xd2\x00\x0b"],
            codes=[func_body([], i32_const(0) + i32_const(0) + i32_const(1) + b"\xfc" + uleb(12) + uleb(0) + uleb(0) + i32_const(0))],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_elem_nullable_into_nonnull_tbl",
        build_module(
            types=[t_i32],
            funcs=[0],
            tables=[table_type(t_ref(0), 2, init_expr=b"\xd2\x00")],
            elems=[b"\x06" + uleb(0) + i32_const(0) + b"\x0b" + t_ref_null(0) + uleb(1) + b"\xd0\x00\x0b"],
            codes=[func_body([], i32_const(1))],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_throw_ref_on_funcref",
        build_module(types=[t_void], funcs=[0], codes=[func_body([], b"\xd0\x70\x0a")]),
        expect_valid=False,
    )
    add_val(
        "w3_trytable_catch_type_mismatch",
        build_module(
            types=[t_void, func_type([T_I64], [])],
            funcs=[0],
            tags=[1],
            codes=[func_body([], b"\x02" + T_I32 + b"\x1f\x40\x01\x00\x00\x00\x0b" + i32_const(0) + b"\x0b\x1a")],
        ),
        expect_valid=False,
    )
    add_val(
        "w3_typed_select_nullable_as_nonnull",
        build_module(
            types=[t_void, func_type([], [t_ref(0)])],
            funcs=[0, 1],
            elems=[b"\x03\x00\x01\x00"],
            codes=[
                func_body([], b""),
                func_body([], b"\xd2\x00\xd0\x00" + i32_const(1) + b"\x1c\x01" + t_ref(0)),
            ],
        ),
        expect_valid=False,
    )

    # --- B. Wasm 3.0 rec groups & sub single-inheritance (positive + negative) ---
    # 1. Two identical mutually recursive rec groups -> cross-group call_ref works!
    m_rec_ok = build_module(
        types=[
            rec_group([func_type([], [t_ref_null(1)]), func_type([], [T_I32])]),
            rec_group([func_type([], [t_ref_null(3)]), func_type([], [T_I32])]),
        ],
        funcs=[0, 1, 3],
        exports=[("main", 0, 2)],
        elems=[b"\x03\x00\x02\x00\x01"],
        codes=[
            func_body([], b"\xd2\x01"),
            func_body([], i32_const(33)),
            func_body([], b"\xd2\x00" + call_ref(2) + call_ref(3)),
        ],
    )
    add_diff("w3_rec_group_mutual_equiv", m_rec_ok, expect_val="i32:00000021")

    # 2. 3-level sub chain: T0 (super) <- T1 <- T2 (final), covariant non-null return!
    m_sub3 = build_module(
        types=[
            sub_type([], func_type([t_ref(0)], [T_I32]), final=False),  # 0
            sub_type([0], func_type([t_ref_null(0)], [T_I32]), final=False),  # 1 (contravariant param!)
            sub_type([1], func_type([T_FUNCREF], [T_I32]), final=True),  # 2 (contravariant param!)
            func_type([], [T_I32]),  # 3
        ],
        funcs=[2, 3],
        exports=[("main", 0, 1)],
        elems=[b"\x03\x00\x01\x00"],
        codes=[
            func_body([], i32_const(88)),
            func_body([], b"\xd2\x00\xd2\x00" + call_ref(0)),
        ],
    )
    add_diff("w3_sub_3level_contravariant_call_ref", m_sub3, expect_val="i32:00000058")

    # 3. Extending `sub final` (0x4F) -> MUST REJECT
    add_val(
        "w3_sub_extend_final_reject",
        build_module(types=[sub_type([], t_i32, final=True), sub_type([0], t_i32, final=False)]),
        expect_valid=False,
    )
    # 4. Invalid covariance on param (sub narrows param instead of widening) -> MUST REJECT
    add_val(
        "w3_sub_covariant_param_reject",
        build_module(
            types=[
                sub_type([], func_type([T_FUNCREF], [T_I32]), final=False),
                sub_type([0], func_type([t_ref(0)], [T_I32]), final=False),
            ]
        ),
        expect_valid=False,
    )
    # 5. Subtype referencing itself (cycle) -> MUST REJECT
    add_val(
        "w3_sub_self_cycle_reject",
        build_module(types=[sub_type([0], t_i32, final=False)]),
        expect_valid=False,
    )
    # 6. W2-B11: Deep 40-level `sub` chain -> PASS & call_ref 0 works; 65-level `sub` chain (>63) -> REJECT!
    chain_40 = [sub_type([], t_i32, final=False)] + [
        sub_type([i], t_i32, final=(i == 39)) for i in range(40)
    ]
    m_sub40 = build_module(
        types=chain_40,
        funcs=[40, 0],
        exports=[("main", 0, 1)],
        elems=[b"\x03\x00\x01\x00"],
        codes=[
            func_body([], i32_const(123)),
            func_body([], b"\xd2\x00" + call_ref(0)),
        ],
    )
    add_diff("w3_w2_b11_sub_depth_40_call_ref", m_sub40, expect_val="i32:0000007b")
    chain_65 = [sub_type([], t_i32, final=False)] + [
        sub_type([i], t_i32, final=(i == 64)) for i in range(65)
    ]
    add_val("w3_w2_b11_sub_depth_65_reject", build_module(types=chain_65), expect_valid=False)

    # 7. W2-B16: Untyped `select` with unreachable polymorphic ref (`ref.as_non_null`) -> MUST REJECT!
    add_val(
        "w3_w2_b16_untyped_select_poly_ref_reject",
        build_module(
            types=[t_void],
            funcs=[0],
            codes=[func_body([], b"\x00\xd4" + i32_const(1) + i32_const(0) + b"\x1b\x1a")],
        ),
        expect_valid=False,
    )

    # --- C. Memory64 & Table64 bounds & wraparound ---
    m_m64 = build_module(
        types=[func_type([T_I64], [T_I32])],
        funcs=[0],
        memories=[limits(1, 2, is64=True)],
        exports=[("main", 0, 0)],
        codes=[func_body([], local_get(0) + b"\x28" + memarg(2, 16))],
    )
    add_diff("w3_mem64_inbounds", m_m64, args=["i64:0"], expect_val="i32:00000000", check_oracle=False)
    add_diff("w3_mem64_u64_wrap_trap", m_m64, args=["i64:0xFFFFFFFFFFFFFFF8"], expect_trap=True, check_oracle=False)
    add_diff("w3_mem64_hi32_trap", m_m64, args=["i64:0x100000000"], expect_trap=True, check_oracle=False)

    m_t64 = build_module(
        types=[t_id, func_type([T_I64], [T_I32])],
        funcs=[0, 1],
        tables=[table_type(T_FUNCREF, 4, 8, is64=True)],
        exports=[("main", 0, 1)],
        elems=[b"\x02\x00" + i64_const(0) + b"\x0b\x00\x01\x00"],
        codes=[
            func_body([], local_get(0) + i32_const(10) + b"\x6a"),
            func_body([], i32_const(5) + local_get(0) + b"\x11\x00\x00"),
        ],
    )
    add_diff("w3_table64_call_indirect_ok", m_t64, args=["i64:0"], expect_val="i32:0000000f", check_oracle=False)
    add_diff("w3_table64_call_indirect_hi32_trap", m_t64, args=["i64:0x100000000"], expect_trap=True, check_oracle=False)

    # --- D. Exception Handling with try_table + exnref + throw_ref across calls & fuel slices ---
    m_eh = build_module(
        types=[func_type([T_I32], [T_I32]), func_type([T_I32], [])],
        funcs=[0, 0],
        tags=[1],
        exports=[("main", 0, 1)],
        codes=[
            # f0(x): if x == 0 throw tag0(99); else f0(x-1)
            func_body(
                [],
                local_get(0)
                + b"\x45\x04\x40"
                + i32_const(99)
                + b"\x08\x00\x0b"
                + local_get(0)
                + i32_const(1)
                + b"\x6b"
                + call(0),
            ),
            # f1(n): catch_ref tag0 -> rethrow via throw_ref -> outer catch tag0!
            func_body(
                [(1, T_EXNREF)],
                b"\x02"
                + T_I32
                + b"\x1f\x40\x01\x00\x00\x00"
                + b"\x02"
                + sleb(1)  # block (result i32 exnref)? use local for exnref cleanly:
                + b"\x0b"
                + b"\x0b"
                + i32_const(0)
                + b"\x0b",
            ),
        ],
    )
    # Clean 2-stage catch_ref + throw_ref module:
    t_pair = func_type([], [T_I32, T_EXNREF])
    m_eh_clean = build_module(
        types=[func_type([T_I32], [T_I32]), func_type([T_I32], []), t_pair],
        funcs=[0, 0],
        tags=[1],
        exports=[("main", 0, 1)],
        codes=[
            func_body(
                [],
                local_get(0)
                + b"\x45\x04\x40"
                + i32_const(99)
                + b"\x08\x00\x0b"
                + local_get(0)
                + i32_const(1)
                + b"\x6b"
                + call(0),
            ),
            func_body(
                [(1, T_EXNREF)],
                b"\x02"
                + T_I32
                + b"\x1f\x40\x01\x00\x00\x00"  # outer catch 0 -> outer block (i32)
                + b"\x02"
                + sleb(2)  # inner block (result i32 exnref)
                + b"\x1f\x40\x01\x01\x00\x00"  # catch_ref 0 -> inner block
                + local_get(0)
                + call(0)
                + b"\x1a\x0b"
                + i32_const(0)
                + b"\xd0\x69"
                + b"\x0b"
                + local_set(1)
                + b"\x1a"
                + local_get(1)
                + b"\x0a"  # throw_ref
                + b"\x0b"
                + i32_const(0)
                + b"\x0b",
            ),
        ],
    )
    _ = m_eh
    add_diff("w3_eh_catch_ref_throw_ref_deep", m_eh_clean, args=["i32:20"], expect_val="i32:00000063")

    return tasks
