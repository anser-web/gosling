# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""Suite 1: x86-64 JIT security, bounds hoisting, fuel slicing, and register aliasing."""

from __future__ import annotations

from collections.abc import Callable

from .wasm_asm import (
    T_F32,
    T_F64,
    T_I32,
    T_I64,
    T_V128,
    AuditCaseResult,
    HarnessRunner,
    br_if,
    build_module,
    call,
    f32_const_bits,
    f64_const_bits,
    func_body,
    func_type,
    i32_const,
    limits,
    local_get,
    local_set,
    local_tee,
    memarg,
    uleb,
    v128_const,
)


def build_cases(runner: HarnessRunner) -> list[Callable[[], AuditCaseResult]]:
    suite = "jit_security"
    tasks: list[Callable[[], AuditCaseResult]] = []

    def add_diff(name: str, wasm: bytes, **kw) -> None:
        tasks.append(lambda n=name, w=wasm, k=kw: runner.run_diff(suite, n, w, **k))

    # 1. JIT-C1: vreg 255 linear-memory bounds check (must not collide with RC_NO_PROTECT)
    v255_body = (
        b"".join(i32_const(0) for _ in range(64))
        + local_get(0)
        + b"\x28"
        + memarg(2, 0)
        + local_set(1)
        + b"\x1a" * 64
        + local_get(1)
    )
    m_v255 = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        memories=[limits(1, 1)],
        exports=[("main", 0, 0)],
        codes=[func_body([(190, T_I32)], v255_body)],
    )
    add_diff("jit_c1_vreg255_inbounds", m_v255, args=["i32:65532"], expect_val="i32:00000000")
    add_diff("jit_c1_vreg255_oob_trap", m_v255, args=["i32:65536"], expect_trap=True)

    # 2. JIT-C2: HOIST_DEC_PTR double mutation inside body must NOT bypass bounds check
    m_dec_mut = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        memories=[limits(1, 1)],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [(2, T_I32)],
                i32_const(1024)
                + local_set(1)
                + b"\x03\x40"
                + local_get(2)
                + local_get(1)
                + b"\x28"
                + memarg(2, 0)
                + b"\x6a"
                + local_set(2)
                + local_get(1)
                + i32_const(4)
                + b"\x6b"
                + local_set(1)
                + local_get(0)
                + i32_const(2)
                + b"\x46\x04\x40"
                + i32_const(0x20000)
                + local_set(1)
                + b"\x0b"
                + local_get(0)
                + i32_const(1)
                + b"\x6b"
                + local_tee(0)
                + i32_const(0)
                + b"\x4a"
                + br_if(0)
                + b"\x0b"
                + local_get(2),
            )
        ],
    )
    add_diff("jit_c2_hoist_dec_ptr_double_mut", m_dec_mut, args=["i32:4"], expect_trap=True)

    # 3. JIT-C3: HOIST_INC_S with limit == 0x7FFFFFFF must NOT wrap signed i32 to OOB
    m_inc_s = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        memories=[limits(1, 1)],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [(1, T_I32)],
                b"\x03\x40"
                + local_get(1)
                + local_get(0)
                + b"\x2d"
                + memarg(0, 0)
                + b"\x6a"
                + local_set(1)
                + local_get(0)
                + i32_const(1)
                + b"\x6a"
                + local_tee(0)
                + i32_const(0x7FFFFFFF)
                + b"\x4c"
                + br_if(0)
                + b"\x0b"
                + local_get(1),
            )
        ],
    )
    add_diff("jit_c3_hoist_inc_s_7fffffff_wrap", m_inc_s, args=["i32:65530"], expect_trap=True)

    # 4. JIT-C4 + Black-Box #1/#2: Promoted loop with early exit & tight/sliced fuel
    m_fuel_loop = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [(2, T_I32)],
                b"\x03\x40"
                + local_get(2)
                + local_get(1)
                + b"\x6a"
                + local_set(2)
                + local_get(1)
                + i32_const(1)
                + b"\x6a"
                + local_tee(1)
                + local_get(0)
                + b"\x48"
                + br_if(0)
                + b"\x0b"
                + local_get(2),
            )
        ],
    )
    add_diff("jit_c4_promoted_loop_fuel_slices", m_fuel_loop, args=["i32:200"], extra_flags=["--fuel-limit", "50"])
    add_diff("jit_c4_promoted_loop_tight_fuel", m_fuel_loop, args=["i32:5000"], extra_flags=["--fuel-limit", "25"])

    # 5. Wave 2: Call + memory.grow inside counted memory loop (cached mem_base/len invalidation!)
    m_loop_grow = build_module(
        types=[func_type([T_I32], [T_I32]), func_type([], [T_I32])],
        funcs=[0, 1],
        memories=[limits(1, 4)],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [(2, T_I32)],
                b"\x03\x40"
                + local_get(1)
                + i32_const(4)
                + b"\x6c"
                + local_get(1)
                + b"\x36"
                + memarg(2, 0)
                + call(1)
                + b"\x1a"
                + local_get(2)
                + local_get(1)
                + i32_const(4)
                + b"\x6c"
                + b"\x28"
                + memarg(2, 0)
                + b"\x6a"
                + local_set(2)
                + local_get(1)
                + i32_const(1)
                + b"\x6a"
                + local_tee(1)
                + local_get(0)
                + b"\x48"
                + br_if(0)
                + b"\x0b"
                + local_get(2),
            ),
            func_body([], i32_const(1) + b"\x40\x00"),
        ],
    )
    add_diff("jit_w2_callee_memory_grow_in_loop", m_loop_grow, args=["i32:16"], check_oracle=True)

    # 6. Wave 2: memarg offset >= 0x80000000 (disp32 sign-extension hazard in x86-64 addressing!)
    for off_name, off_val in [("0x80000000", 0x80000000), ("0xFFFFFFFC", 0xFFFFFFFC), ("0xFFFFFFFF", 0xFFFFFFFF)]:
        m_off = build_module(
            types=[func_type([T_I32], [T_I32])],
            funcs=[0],
            memories=[limits(1, 1)],
            exports=[("main", 0, 0)],
            codes=[func_body([], local_get(0) + b"\x28" + memarg(2, off_val))],
        )
        add_diff(f"jit_w2_memarg_hi_offset_{off_name}_base0", m_off, args=["i32:0"], expect_trap=True)
        add_diff(f"jit_w2_memarg_hi_offset_{off_name}_base4", m_off, args=["i32:4"], expect_trap=True)

    # 7. Wave 2: Register aliasing stress (div/rem/shl/shr/rotl/rotr with r0==r1, r1==r2, INT_MIN/-1)
    for op_name, op_byte, a_val, b_val, traps in [
        ("i32_div_s_min_neg1", b"\x6d", "i32:0x80000000", "i32:0xFFFFFFFF", True),
        ("i32_rem_s_min_neg1", b"\x6f", "i32:0x80000000", "i32:0xFFFFFFFF", False),
        ("i32_div_s_zero", b"\x6d", "i32:42", "i32:0", True),
        ("i32_div_u_zero", b"\x6e", "i32:42", "i32:0", True),
        ("i32_div_s_self", b"\x6d", "i32:0x80000000", "i32:0x80000000", False),
        ("i32_rem_s_self", b"\x6f", "i32:0x80000000", "i32:0x80000000", False),
        ("i32_rotl_alias", b"\x77", "i32:0x12345678", "i32:0x12345678", False),
        ("i32_rotr_alias", b"\x78", "i32:0x87654321", "i32:0x87654321", False),
        ("i32_shl_alias", b"\x74", "i32:0x1234567F", "i32:0x1234567F", False),
        ("i32_shr_s_alias", b"\x75", "i32:0x8000001F", "i32:0x8000001F", False),
        ("i32_shr_u_alias", b"\x76", "i32:0x8000001F", "i32:0x8000001F", False),
    ]:
        # Force r0 == r1 via local.tee 0, and test both distinct and self-aliased operands
        m_al = build_module(
            types=[func_type([T_I32, T_I32], [T_I32])],
            funcs=[0],
            exports=[("main", 0, 0)],
            codes=[
                func_body(
                    [],
                    local_get(0) + local_get(1) + op_byte + local_tee(0),
                )
            ],
        )
        add_diff(f"jit_w2_{op_name}", m_al, args=[a_val, b_val], expect_trap=traps)

    for op_name, op_byte, a_val, b_val, traps in [
        ("i64_div_s_min_neg1", b"\x7f", "i64:0x8000000000000000", "i64:0xFFFFFFFFFFFFFFFF", True),
        ("i64_rem_s_min_neg1", b"\x81", "i64:0x8000000000000000", "i64:0xFFFFFFFFFFFFFFFF", False),
        ("i64_rotl_alias", b"\x89", "i64:0x0123456789ABCDEF", "i64:0x0123456789ABCDEF", False),
        ("i64_rotr_alias", b"\x8a", "i64:0xFEDCBA9876543210", "i64:0xFEDCBA9876543210", False),
        ("i64_mul_const_hi", b"\x7e", "i64:0x80000000", "i64:0xFFFFFFFF", False),
    ]:
        m_al64 = build_module(
            types=[func_type([T_I64, T_I64], [T_I64])],
            funcs=[0],
            exports=[("main", 0, 0)],
            codes=[func_body([], local_get(0) + local_get(1) + op_byte + local_tee(0))],
        )
        add_diff(f"jit_w2_{op_name}", m_al64, args=[a_val, b_val], ret_types=["i64"], expect_trap=traps)

    # 8. Wave 2: FP NaN unordered comparisons + branch-fusion + select + copysign parity
    m_fp_cmp = build_module(
        types=[func_type([T_F64, T_F64], [T_I32])],
        funcs=[0],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [(1, T_I32)],
                b"\x02\x40"
                + local_get(0)
                + local_get(1)
                + b"\x63"  # f64.lt (false on NaN!)
                + br_if(0)
                + i32_const(1)
                + local_set(2)
                + b"\x0b"
                + b"\x02\x40"
                + local_get(0)
                + local_get(1)
                + b"\x62"  # f64.ne (true on NaN!)
                + br_if(0)
                + local_get(2)
                + i32_const(2)
                + b"\x6a"
                + local_set(2)
                + b"\x0b"
                + b"\x02\x40"
                + local_get(0)
                + local_get(1)
                + b"\x65"  # f64.le (false on NaN!)
                + br_if(0)
                + local_get(2)
                + i32_const(4)
                + b"\x6a"
                + local_set(2)
                + b"\x0b"
                + b"\x02\x40"
                + local_get(0)
                + local_get(1)
                + b"\x66"  # f64.ge (false on NaN!)
                + br_if(0)
                + local_get(2)
                + i32_const(8)
                + b"\x6a"
                + local_set(2)
                + b"\x0b"
                + local_get(2),
            )
        ],
    )
    add_diff("jit_w2_f64_nan_brif_fusion", m_fp_cmp, args=["f64:0x7ff8000000001234", "f64:0x3ff0000000000000"])
    add_diff("jit_w2_f64_neg0_pos0_brif", m_fp_cmp, args=["f64:0x8000000000000000", "f64:0x0000000000000000"])

    # 9. Wave 2: Gen 1 branch-return with exact f32/f64 NaN payload & -0.0 preservation (Interp==JIT exact!)
    m_f32_ret = build_module(
        types=[func_type([T_I32], [T_F32])],
        funcs=[0],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [],
                b"\x02"
                + T_F32
                + f32_const_bits(0x7FC01234)
                + local_get(0)
                + br_if(0)
                + b"\x1a"
                + f32_const_bits(0x80000000)
                + b"\x0b",
            )
        ],
    )
    add_diff("jit_w2_gen1_f32_nan_payload_taken", m_f32_ret, args=["i32:1"], ret_types=["f32"])
    add_diff("jit_w2_gen1_f32_neg0_nottaken", m_f32_ret, args=["i32:0"], ret_types=["f32"])

    m_f64_ret = build_module(
        types=[func_type([T_I32], [T_F64])],
        funcs=[0],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [],
                b"\x02"
                + T_F64
                + f64_const_bits(0x7FF8000000001234)
                + local_get(0)
                + br_if(0)
                + b"\x1a"
                + f64_const_bits(0x8000000000000000)
                + b"\x0b",
            )
        ],
    )
    add_diff("jit_w2_gen1_f64_nan_payload_taken", m_f64_ret, args=["i32:1"], ret_types=["f64"])
    add_diff("jit_w2_gen1_f64_neg0_nottaken", m_f64_ret, args=["i32:0"], ret_types=["f64"])

    # 10. Wave 2: JIT-H1 high XMM & GPR register pressure inside promoted inner loop (10 live f64s!)
    f64_loop_code = bytearray()
    for idx in range(1, 11):
        f64_loop_code += f64_const_bits(0x3FF0000000000000 + idx * 0x0001000000000000) + local_set(idx)
    f64_loop_code += b"\x03\x40"
    for idx in range(1, 10):
        f64_loop_code += local_get(idx) + local_get(idx + 1) + b"\xa0" + local_set(idx)  # f64.add
    f64_loop_code += local_get(10) + local_get(1) + b"\xa1" + local_set(10)  # f64.sub
    f64_loop_code += local_get(0) + i32_const(1) + b"\x6b" + local_tee(0) + i32_const(0) + b"\x4a" + br_if(0)
    f64_loop_code += b"\x0b" + local_get(1) + local_get(10) + b"\xa0"
    m_xmm_press = build_module(
        types=[func_type([T_I32], [T_F64])],
        funcs=[0],
        exports=[("main", 0, 0)],
        codes=[func_body([(10, T_F64)], bytes(f64_loop_code))],
    )
    add_diff("jit_w2_high_xmm_pressure_10_f64_loop", m_xmm_press, args=["i32:25"], ret_types=["f64"])

    # 11. Wave 2: SIMD v128 inside promoted loop with fuel slices
    m_v128_loop = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        memories=[limits(1, 1)],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [(1, T_V128)],
                v128_const(0x0102030405060708, 0x090A0B0C0D0E0F10)
                + local_set(1)
                + b"\x03\x40"
                + local_get(1)
                + v128_const(1, 2)
                + b"\xfd"
                + uleb(0xAE)  # i32x4.add
                + local_set(1)
                + local_get(0)
                + i32_const(1)
                + b"\x6b"
                + local_tee(0)
                + i32_const(0)
                + b"\x4a"
                + br_if(0)
                + b"\x0b"
                + local_get(1)
                + b"\xfd"
                + uleb(0x1B)
                + b"\x00",  # i32x4.extract_lane 0
            )
        ],
    )
    add_diff("jit_w2_v128_loop_fuel_slices", m_v128_loop, args=["i32:30"])

    # 12. W2-J1: Promoted loop with PC >= 8192 (`lbits` 128*64 bitmap boundary!)
    # Preamble emits >8250 IR ops so the inner loop and its `if` branch target sit past PC 8192.
    preamble_8250 = (local_get(0) + i32_const(1) + b"\x6a" + local_set(0)) * 8250
    big_loop = (
        preamble_8250
        + b"\x03\x40"
        + local_get(1)
        + i32_const(3)
        + b"\x46\x04\x40"  # if (i == 3)
        + local_get(2)
        + i32_const(100)
        + b"\x6a"
        + local_set(2)
        + b"\x0b"
        + local_get(2)
        + local_get(1)
        + b"\x6a"
        + local_set(2)
        + local_get(1)
        + i32_const(1)
        + b"\x6a"
        + local_tee(1)
        + i32_const(10)
        + b"\x48"
        + br_if(0)
        + b"\x0b"
        + local_get(0)
        + local_get(2)
        + b"\x6a"
    )
    m_pc8192 = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        exports=[("main", 0, 0)],
        codes=[func_body([(2, T_I32)], big_loop)],
    )
    # 0 + 8250 + sum(0..9)=45 + 100 = 8395 = 0x20cb
    add_diff("jit_w2_j1_loop_past_pc_8192", m_pc8192, args=["i32:0"], expect_val="i32:000020cb")

    # 13. W2-J2 & W2-B6: Recursive CallInternal crossing 512-slot `regs` (`RUN_GROW_REGS`)
    m_grow_regs = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [(20, T_I32)],
                local_get(0)
                + b"\x45\x04\x40"
                + i32_const(0)
                + b"\x0f\x0b"
                + local_get(0)
                + local_get(0)
                + i32_const(1)
                + b"\x6b"
                + call(0)
                + b"\x6a",
            )
        ],
    )
    # sum(1..40) = 820 = 0x334; 40 frames * ~24 slots = ~960 slots > 512 initial regs
    add_diff("jit_w2_j2_b6_run_grow_regs_fuel_parity", m_grow_regs, args=["i32:40"], expect_val="i32:00000334")

    # 14. W2-B7: Dec-loop superinstruction (`I32DecBrIf`) under small cooperative fuel slices
    m_dec_loop = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        exports=[("main", 0, 0)],
        codes=[
            func_body(
                [(1, T_I32)],
                b"\x03\x40"
                + local_get(1)
                + local_get(0)
                + b"\x6a"
                + local_set(1)
                + local_get(0)
                + i32_const(1)
                + b"\x6b"
                + local_tee(0)
                + br_if(0)
                + b"\x0b"
                + local_get(1),
            )
        ],
    )
    # sum(1..80) = 3240 = 0xca8
    add_diff("jit_w2_b7_dec_loop_superop_slices", m_dec_loop, args=["i32:80"], expect_val="i32:00000ca8")

    return tasks
