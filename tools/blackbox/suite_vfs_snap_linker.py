# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""Suite 4: WASI VFS security, Snapshot/Fork isolation, and cross-module Linker Wasm 3.0 parity."""

from __future__ import annotations

import subprocess
from collections.abc import Callable

from .wasm_asm import (
    T_F64,
    T_FUNCREF,
    T_I32,
    T_I64,
    T_V128,
    AuditCaseResult,
    HarnessRunner,
    br_if,
    build_module,
    call,
    call_ref,
    f64_const,
    func_body,
    func_type,
    global_get,
    global_set,
    i32_const,
    i64_const,
    limits,
    local_get,
    local_set,
    local_tee,
    memarg,
    name,
    rec_group,
    sub_type,
    t_ref,
    t_ref_null,
    table_type,
    uleb,
    v128_const,
)


def make_wasi_attacker() -> bytes:
    t_open = func_type([T_I32, T_I32, T_I32, T_I32, T_I32, T_I64, T_I64, T_I32, T_I32], [T_I32])
    t_io = func_type([T_I32, T_I32, T_I32, T_I32], [T_I32])
    t_close = func_type([T_I32], [T_I32])
    t_seek = func_type([T_I32, T_I64, T_I32, T_I32], [T_I32])
    t_stat = func_type([T_I32, T_I32, T_I32, T_I32, T_I32], [T_I32])
    t_rand = func_type([T_I32, T_I32], [T_I32])

    imports = [
        name("wasi_snapshot_preview1") + name("path_open") + b"\x00" + uleb(0),
        name("wasi_snapshot_preview1") + name("fd_write") + b"\x00" + uleb(1),
        name("wasi_snapshot_preview1") + name("fd_read") + b"\x00" + uleb(1),
        name("wasi_snapshot_preview1") + name("fd_close") + b"\x00" + uleb(2),
        name("wasi_snapshot_preview1") + name("fd_seek") + b"\x00" + uleb(3),
        name("wasi_snapshot_preview1") + name("path_filestat_get") + b"\x00" + uleb(4),
        name("wasi_snapshot_preview1") + name("random_get") + b"\x00" + uleb(5),
    ]

    def fwd(n_args: int, imp_idx: int) -> bytes:
        c = bytearray()
        for i in range(n_args):
            c += local_get(i)
        c += call(imp_idx)
        return func_body([], bytes(c))

    return build_module(
        types=[t_open, t_io, t_close, t_seek, t_stat, t_rand],
        imports=imports,
        funcs=[0, 1, 1, 2, 3, 4, 5],
        memories=[limits(1, 2)],
        exports=[
            ("memory", 2, 0),
            ("do_path_open", 0, 7),
            ("do_fd_write", 0, 8),
            ("do_fd_read", 0, 9),
            ("do_fd_close", 0, 10),
            ("do_fd_seek", 0, 11),
            ("do_filestat", 0, 12),
            ("do_random_get", 0, 13),
        ],
        codes=[fwd(9, 0), fwd(4, 1), fwd(4, 2), fwd(1, 3), fwd(4, 4), fwd(5, 5), fwd(2, 6)],
    )


def make_snap_multi() -> bytes:
    t_void_i32 = func_type([], [T_I32])
    t_void = func_type([], [])
    t_void_i64 = func_type([], [T_I64])

    f0_dummy = func_body([], i32_const(42))
    f1_init = func_body(
        [],
        i32_const(0)
        + i32_const(0x10101010)
        + b"\x36"
        + memarg(2, 0, 0)
        + i32_const(0)
        + i32_const(0x20202020)
        + b"\x36"
        + memarg(2, 0, 1)
        + i32_const(0)
        + i32_const(0x30303030)
        + b"\x36"
        + memarg(2, 0, 2)
        + i32_const(0)
        + i32_const(0x40404040)
        + b"\x36"
        + memarg(2, 0, 3)
        + i32_const(0)
        + i32_const(0x50505050)
        + b"\x36"
        + memarg(2, 0, 4)
        + i32_const(0)
        + i32_const(0x60606060)
        + b"\x36"
        + memarg(2, 0, 5)
        + i32_const(0)
        + b"\xd2\x00\x26\x00"
        + i32_const(0)
        + b"\xd2\x00\x26\x01"
        + i32_const(0)
        + b"\xd2\x00\x26\x04"
        + i32_const(0)
        + b"\xd2\x00\x26\x05"
        + i32_const(0x11112222)
        + global_set(0)
        + i64_const(0x3333444455556666)
        + global_set(1)
        + v128_const(0xAAAABBBBCCCCDDDD, 0x123456789ABCDEF0)
        + global_set(2),
    )
    f2_mutate = func_body(
        [],
        i32_const(0)
        + i32_const(0x7D7D7D7D)
        + b"\x36"
        + memarg(2, 0, 0)
        + i32_const(0)
        + i32_const(0x7E7E7E7E)
        + b"\x36"
        + memarg(2, 0, 1)
        + i32_const(0)
        + i32_const(0x7F7F7F7F)
        + b"\x36"
        + memarg(2, 0, 2)
        + i32_const(0)
        + i32_const(0x7C7C7C7C)
        + b"\x36"
        + memarg(2, 0, 3)
        + i32_const(0)
        + i32_const(0x7B7B7B7B)
        + b"\x36"
        + memarg(2, 0, 4)
        + i32_const(0)
        + i32_const(0x7A7A7A7A)
        + b"\x36"
        + memarg(2, 0, 5)
        + i32_const(1)
        + b"\x40\x00\x1a"
        + i32_const(65536)
        + i32_const(0x55555555)
        + b"\x36"
        + memarg(2, 0, 0)
        + i32_const(1)
        + b"\x40\x04\x1a"
        + i32_const(65536)
        + i32_const(0x66666666)
        + b"\x36"
        + memarg(2, 0, 4)
        + i32_const(0)
        + b"\xd0\x70\x26\x00"
        + i32_const(0)
        + b"\xd0\x70\x26\x01"
        + i32_const(0)
        + b"\xd0\x70\x26\x04"
        + i32_const(0)
        + b"\xd0\x70\x26\x05"
        + b"\xd0\x70"
        + i32_const(2)
        + b"\xfc"
        + uleb(15)
        + uleb(0)
        + b"\x1a"
        + b"\xd0\x70"
        + i32_const(2)
        + b"\xfc"
        + uleb(15)
        + uleb(4)
        + b"\x1a"
        + i32_const(0x77778888)
        + global_set(0)
        + i64_const(0x0101010102020202)
        + global_set(1)
        + v128_const(0x1111111111111111, 0x2222222222222222)
        + global_set(2)
        + b"\xfc"
        + uleb(9)
        + uleb(0)  # data.drop 0
        + b"\xfc"
        + uleb(13)
        + uleb(0),  # elem.drop 0
    )
    f3_checksum = func_body(
        [],
        i32_const(0)
        + b"\x28"
        + memarg(2, 0, 0)
        + b"\xad"
        + i32_const(0)
        + b"\x28"
        + memarg(2, 0, 1)
        + b"\xad\x85"
        + i32_const(0)
        + b"\x28"
        + memarg(2, 0, 2)
        + b"\xad\x85"
        + i32_const(0)
        + b"\x28"
        + memarg(2, 0, 3)
        + b"\xad\x85"
        + i32_const(0)
        + b"\x28"
        + memarg(2, 0, 4)
        + b"\xad\x85"
        + i32_const(0)
        + b"\x28"
        + memarg(2, 0, 5)
        + b"\xad\x85"
        + b"\x3f\x00\xad\x85"
        + b"\x3f\x04\xad\x85"
        + b"\xfc"
        + uleb(16)
        + uleb(0)
        + b"\xad\x85"
        + b"\xfc"
        + uleb(16)
        + uleb(4)
        + b"\xad\x85"
        + i32_const(0)
        + b"\x25\x04\xd1\xad\x85"
        + global_get(0)
        + b"\xad\x85"
        + global_get(1)
        + b"\x85"
        + global_get(2)
        + b"\xfd"
        + uleb(0x1D)
        + b"\x00\x85"
        + global_get(2)
        + b"\xfd"
        + uleb(0x1D)
        + b"\x01\x85",
    )
    f4_passive = func_body(
        [],
        i32_const(100)
        + i32_const(0)
        + i32_const(10)
        + b"\xfc"
        + uleb(8)
        + uleb(0)
        + uleb(4)
        + i32_const(1)
        + i32_const(0)
        + i32_const(1)
        + b"\xfc"
        + uleb(12)
        + uleb(0)
        + uleb(4)
        + i32_const(100)
        + b"\x28"
        + memarg(2, 0, 4),
    )

    return build_module(
        types=[t_void_i32, t_void, t_void_i64],
        funcs=[0, 1, 1, 2, 0],
        tables=[table_type(T_FUNCREF, 4, 16) for _ in range(6)],
        memories=[limits(1, 4) for _ in range(6)],
        globals_list=[
            T_I32 + b"\x01" + i32_const(0) + b"\x0b",
            T_I64 + b"\x01" + i64_const(0) + b"\x0b",
            T_V128 + b"\x01" + v128_const(0, 0) + b"\x0b",
        ],
        exports=[
            ("dummy", 0, 0),
            ("init_state", 0, 1),
            ("mutate_all", 0, 2),
            ("read_checksum", 0, 3),
            ("test_passive_init", 0, 4),
        ],
        elems=[b"\x01\x00\x01\x00", b"\x03\x00\x01\x00"],
        data_count=1,
        codes=[f0_dummy, f1_init, f2_mutate, f3_checksum, f4_passive],
        datas=[b"\x01" + uleb(10) + b"PASSIVE_OK"],
    )


def build_cases(runner: HarnessRunner) -> list[Callable[[], AuditCaseResult]]:
    suite = "vfs_snap_linker"
    tasks: list[Callable[[], AuditCaseResult]] = []

    # 1. Full WASI VFS Security + Snapshot/Fork Isolation (Interp + JIT)
    def run_vfs_snap() -> AuditCaseResult:
        p_wasi = runner.write_case("wasi_attacker", make_wasi_attacker())
        p_snap = runner.write_case("snap_multi", make_snap_multi())
        res = AuditCaseResult(suite=suite, name="vfs_security_and_snapshot_fork")
        proc = subprocess.run(
            [runner.harness_exe, "vfs-snap", str(p_wasi), str(p_snap)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        res.gosling_status = proc.stdout.splitlines()[-1].strip() if proc.stdout.strip() else f"rc={proc.returncode}"
        if proc.returncode != 0 or "[FAIL]" in proc.stdout:
            fails = [ln for ln in proc.stdout.splitlines() if "[FAIL]" in ln]
            res.issues.append(f"VFS_SNAP_FAIL rc={proc.returncode} fails={fails[:5]}")
        return res

    tasks.append(run_vfs_snap)

    # 2. Cross-module Linker: Wasm 3.0 rec-group mutual equivalence across modules!
    mod_a_rec = build_module(
        types=[rec_group([func_type([], [t_ref_null(1)]), func_type([], [T_I32])])],
        funcs=[0, 1],
        exports=[("maker", 0, 0)],
        elems=[b"\x03\x00\x01\x01"],
        codes=[func_body([], b"\xd2\x01"), func_body([], i32_const(57))],
    )
    mod_b_rec = build_module(
        types=[rec_group([func_type([], [t_ref_null(1)]), func_type([], [T_I32])])],
        imports=[name("mod_a") + name("maker") + b"\x00\x00"],
        funcs=[1],
        exports=[("main", 0, 1)],
        codes=[func_body([], call(0) + call_ref(1))],
    )
    tasks.append(
        lambda: runner.run_linker_diff(
            suite, "linker_w2_rec_group_cross_module", mod_a_rec, mod_b_rec, expect_val="i32:00000039"
        )
    )

    # 3. Cross-module Linker: Wasm 3.0 `sub` subtype exported to supertype import!
    mod_a_sub = build_module(
        types=[
            sub_type([], func_type([], [T_FUNCREF]), final=False),
            sub_type([0], func_type([], [t_ref(0)]), final=False),
        ],
        funcs=[1],
        exports=[("f", 0, 0)],
        elems=[b"\x03\x00\x01\x00"],
        codes=[func_body([], b"\xd2\x00")],
    )
    mod_b_sub = build_module(
        types=[sub_type([], func_type([], [T_FUNCREF]), final=False), func_type([], [T_I32])],
        imports=[name("mod_a") + name("f") + b"\x00\x00"],
        funcs=[1],
        exports=[("main", 0, 1)],
        codes=[func_body([], call(0) + b"\xd1\x45")],  # !ref.is_null -> 1
    )
    tasks.append(
        lambda: runner.run_linker_diff(
            suite, "linker_w2_sub_covariant_export", mod_a_sub, mod_b_sub, expect_val="i32:00000001"
        )
    )

    # 4. Cross-module Linker: shared ext_mem (mem4) & alternating grow across modules!
    mod_a_extm = build_module(
        types=[func_type([T_I32], [T_I32])],
        funcs=[0],
        memories=[limits(1, 8) for _ in range(6)],
        exports=[("m4", 2, 4), ("m5", 2, 5), ("write_m4", 0, 0)],
        codes=[func_body([], i32_const(0) + local_get(0) + b"\x36" + memarg(2, 0, 4) + local_get(0))],
    )
    mod_b_extm = build_module(
        types=[func_type([T_I32], [T_I32])],
        imports=[
            name("mod_a") + name("m4") + b"\x02" + limits(1, 8),
            name("mod_a") + name("m5") + b"\x02" + limits(1, 8),
            name("mod_a") + name("write_m4") + b"\x00\x00",
        ],
        funcs=[0],
        exports=[("main", 0, 1)],
        codes=[
            func_body(
                [],
                local_get(0)
                + call(0)
                + b"\x1a"
                + i32_const(1)
                + b"\x40\x00\x1a"  # grow imported m4
                + i32_const(1)
                + b"\x40\x01\x1a"  # grow imported m5
                + i32_const(0)
                + b"\x28"
                + memarg(2, 0, 0),  # read back from m4!
            )
        ],
    )
    tasks.append(
        lambda: runner.run_linker_diff(
            suite, "linker_w2_shared_ext_mems_4_5", mod_a_extm, mod_b_extm, args=["i32:12345"], expect_val="i32:00003039"
        )
    )

    # 5. Cross-module Linker: Exception tag exported from mod_a, thrown in mod_a, caught in mod_b!
    mod_a_eh = build_module(
        types=[func_type([T_I32], [])],
        funcs=[0],
        tags=[0],
        exports=[("t", 4, 0), ("boom", 0, 0)],
        codes=[func_body([], local_get(0) + b"\x08\x00")],
    )
    mod_b_eh = build_module(
        types=[func_type([T_I32], []), func_type([T_I32], [T_I32])],
        imports=[
            name("mod_a") + name("t") + b"\x04\x00\x00",
            name("mod_a") + name("boom") + b"\x00\x00",
        ],
        funcs=[1],
        exports=[("main", 0, 1)],
        codes=[
            func_body(
                [],
                b"\x02"
                + T_I32
                + b"\x1f\x40\x01\x00\x00\x00"
                + local_get(0)
                + call(0)
                + b"\x0b"
                + i32_const(-1)
                + b"\x0b",
            )
        ],
    )
    tasks.append(
        lambda: runner.run_linker_diff(
            suite, "linker_w2_cross_module_eh_tag", mod_a_eh, mod_b_eh, args=["i32:777"], expect_val="i32:00000309"
        )
    )

    # 6. Cross-module Linker: table init expr (0x40 0x00) referencing imported funcref global!
    mod_a_tinit = build_module(
        types=[func_type([], [T_I32])],
        funcs=[0],
        globals_list=[t_ref(0) + b"\x00\xd2\x00\x0b"],
        exports=[("g", 3, 0)],
        codes=[func_body([], i32_const(64))],
    )
    mod_b_tinit = build_module(
        types=[func_type([], [T_I32])],
        imports=[name("mod_a") + name("g") + b"\x03" + t_ref(0) + b"\x00"],
        funcs=[0],
        tables=[table_type(t_ref(0), 3, init_expr=global_get(0))],
        exports=[("main", 0, 0)],
        codes=[func_body([], i32_const(2) + b"\x25\x00" + call_ref(0))],
    )
    tasks.append(
        lambda: runner.run_linker_diff(
            suite, "linker_w2_table_init_imported_global", mod_a_tinit, mod_b_tinit, expect_val="i32:00000040"
        )
    )

    # 7. W2-B3: Cross-module Linker `const64` remapping for `BrIfF64LtConst` & `F64AddBrIfGtConst`
    # mod_a populates multiple f64 constants first so mod_b's const64 base offset is non-zero!
    mod_a_f64 = build_module(
        types=[func_type([], [T_F64])],
        funcs=[0],
        exports=[("bias", 0, 0)],
        codes=[func_body([], f64_const(1.5) + f64_const(2.5) + b"\xa0" + f64_const(3.0) + b"\xa0")],
    )
    mod_b_f64 = build_module(
        types=[func_type([], [T_F64]), func_type([], [T_I32])],
        imports=[name("mod_a") + name("bias") + b"\x00\x00"],
        funcs=[1],
        exports=[("main", 0, 1)],
        codes=[
            func_body(
                [(2, T_F64), (1, T_I32)],
                # local 0 = bias() = 7.0; loop1: while x < 10.0 { x += 1.0; cnt += 1 } -> x=10.0, cnt=3
                call(0)
                + local_set(0)
                + b"\x03\x40"
                + local_get(0)
                + f64_const(1.0)
                + b"\xa0"
                + local_tee(0)
                + local_get(2)
                + i32_const(1)
                + b"\x6a"
                + local_set(2)
                + f64_const(10.0)
                + b"\x63"  # f64.lt (triggers BrIfF64LtConst!)
                + br_if(0)
                + b"\x0b"
                # loop2: local 1 = 25.0; do { y = y + (-2.0); cnt += 1 } while (y > 20.0) -> 23, 21, 19 -> +3 => cnt=6
                + f64_const(25.0)
                + local_set(1)
                + b"\x03\x40"
                + local_get(2)
                + i32_const(1)
                + b"\x6a"
                + local_set(2)
                + local_get(1)
                + f64_const(-2.0)
                + b"\xa0"
                + local_tee(1)
                + f64_const(20.0)
                + b"\x64"  # f64.gt (triggers F64AddBrIfGtConst!)
                + br_if(0)
                + b"\x0b"
                + local_get(2),
            )
        ],
    )
    tasks.append(
        lambda: runner.run_linker_diff(
            suite, "linker_w2_b3_f64_const_branch_remap", mod_a_f64, mod_b_f64, expect_val="i32:00000006"
        )
    )

    return tasks
