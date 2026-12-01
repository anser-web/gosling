# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

"""Suite 5: Deterministic structural random Wasm 1.0/2.0/3.0 differential fuzzer."""

from __future__ import annotations

import random
from collections.abc import Callable

from .wasm_asm import (
    T_F32,
    T_F64,
    T_I32,
    T_I64,
    T_V128,
    AuditCaseResult,
    HarnessRunner,
    br,
    br_if,
    build_module,
    call,
    call_ref,
    f32_const_bits,
    f64_const_bits,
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
    t_ref,
    uleb,
    v128_const,
)

EDGE_I32 = [
    0, 1, -1, 2, -2, 7, 16, 31, 32, 33, 63, 64, 127, 128, 255, 256,
    0x7FFF, 0x8000, 0xFFFF, 65532, 65535, 65536,
    0x7FFFFFFF, -0x80000000, -0x7FFFFFFF, 0x12345678, -0x21524111,
]
EDGE_I64 = [
    0, 1, -1, 2, -2, 31, 32, 33, 63, 64, 65,
    0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000,
    -2147483648, -2147483649, 2147483648,
    0x7FFFFFFFFFFFFFFF, -0x8000000000000000,
    0x0123456789ABCDEF, -0x123456789ABCDEF,
]
EDGE_F32_BITS = [
    0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x3F000000, 0xBF000000,
    0x40000000, 0xC0000000, 0x4B000000, 0x4F000000, 0x7F800000, 0xFF800000,
    0x7FC00000, 0x7FC00123, 0x00000001, 0x7F7FFFFF,
]
EDGE_F64_BITS = [
    0x0000000000000000, 0x8000000000000000, 0x3FF0000000000000, 0xBFF0000000000000,
    0x3FE0000000000000, 0xBFE0000000000000, 0x4330000000000000, 0x43E0000000000000,
    0xC3E0000000000000, 0x43F0000000000000, 0x7FF0000000000000, 0xFFF0000000000000,
    0x7FF8000000000000, 0x7FF8000000001234, 0x0000000000000001, 0x4029000000000000,
]

I32_BINOPS = [b"\x6a", b"\x6b", b"\x6c", b"\x6d", b"\x6e", b"\x6f", b"\x70", b"\x71", b"\x72", b"\x73", b"\x74", b"\x75", b"\x76", b"\x77", b"\x78"]
I32_UNOPS = [b"\x67", b"\x68", b"\x69", b"\xc0", b"\xc1"]
I32_CMPS = [b"\x46", b"\x47", b"\x48", b"\x49", b"\x4a", b"\x4b", b"\x4c", b"\x4d", b"\x4e", b"\x4f"]
I64_BINOPS = [b"\x7c", b"\x7d", b"\x7e", b"\x7f", b"\x80", b"\x81", b"\x82", b"\x83", b"\x84", b"\x85", b"\x86", b"\x87", b"\x88", b"\x89", b"\x8a"]
I64_UNOPS = [b"\x79", b"\x7a", b"\x7b", b"\xc2", b"\xc3", b"\xc4"]
I64_CMPS = [b"\x51", b"\x52", b"\x53", b"\x54", b"\x55", b"\x56", b"\x57", b"\x58", b"\x59", b"\x5a"]
F32_BINOPS = [b"\x92", b"\x93", b"\x94", b"\x95", b"\x96", b"\x97", b"\x98"]
F32_UNOPS = [b"\x8b", b"\x8c", b"\x8d", b"\x8e", b"\x8f", b"\x90", b"\x91"]
F32_CMPS = [b"\x5b", b"\x5c", b"\x5d", b"\x5e", b"\x5f", b"\x60"]
F64_BINOPS = [b"\xa0", b"\xa1", b"\xa2", b"\xa3", b"\xa4", b"\xa5", b"\xa6"]
F64_UNOPS = [b"\x99", b"\x9a", b"\x9b", b"\x9c", b"\x9d", b"\x9e", b"\x9f"]
F64_CMPS = [b"\x61", b"\x62", b"\x63", b"\x64", b"\x65", b"\x66"]
V128_BINOPS = [0xAE, 0xB1, 0xB5, 0xCE, 0xD1, 0xD5, 0x4E, 0x50, 0x51]


class StructuralWasmGen:
    """Generates well-typed random Wasm 1.0/2.0/3.0 modules for Interp vs JIT fuzzing."""

    def __init__(
        self,
        rng: random.Random,
        use_ext_locals: bool = False,
        use_eh: bool = False,
        use_simd: bool = False,
        use_call_ref: bool = False,
    ) -> None:
        self.rng = rng
        self.use_ext_locals = use_ext_locals
        self.use_eh = use_eh
        self.use_simd = use_simd
        self.use_call_ref = use_call_ref

        self.i32_locs = [0, 4, 5, 6, 7]
        self.i64_locs = [1, 8, 9, 10]
        self.f32_locs = [2, 11, 12]
        self.f64_locs = [3, 13, 14]
        self.loop_ctrs = [15, 16]
        self.v128_locs: list[int] = []
        self.local_decls: list[tuple[int, bytes]] = [
            (4, T_I32),
            (3, T_I64),
            (2, T_F32),
            (2, T_F64),
            (2, T_I32),
        ]
        next_loc = 17
        if use_simd:
            self.local_decls.append((2, T_V128))
            self.v128_locs = [next_loc, next_loc + 1]
            next_loc += 2
        if use_ext_locals:
            pad = max(1, 204 - next_loc)
            self.local_decls.extend([(pad, T_I32), (2, T_I32), (2, T_I64)])
            base = next_loc + pad
            self.i32_locs.extend([base, base + 1])
            self.i64_locs.extend([base + 2, base + 3])

    def pick_loc(self, ty: str) -> int:
        return self.rng.choice({"i32": self.i32_locs, "i64": self.i64_locs, "f32": self.f32_locs, "f64": self.f64_locs}[ty])

    def gen_addr(self) -> bytes:
        r = self.rng.random()
        if r < 0.70:
            return local_get(self.pick_loc("i32")) + i32_const(0x3FF) + b"\x71"
        if r < 0.90:
            return i32_const(self.rng.choice([0, 4, 8, 65520, 65528, 65532]))
        return local_get(self.pick_loc("i32")) + i32_const(self.rng.choice([0, 16, 65520, 0xFFFFFFF8])) + b"\x6a"

    def gen_leaf(self, ty: str) -> bytes:
        if ty == "i32":
            k = self.rng.randint(0, 4)
            if k <= 1:
                return local_get(self.pick_loc("i32"))
            if k == 2:
                return i32_const(self.rng.choice(EDGE_I32))
            if k == 3:
                return global_get(0)
            return local_get(self.pick_loc("i32")) + b"\x45"
        if ty == "i64":
            k = self.rng.randint(0, 3)
            if k <= 1:
                return local_get(self.pick_loc("i64"))
            if k == 2:
                return i64_const(self.rng.choice(EDGE_I64))
            return global_get(1)
        if ty == "f32":
            return local_get(self.pick_loc("f32")) if self.rng.random() < 0.6 else f32_const_bits(self.rng.choice(EDGE_F32_BITS))
        return local_get(self.pick_loc("f64")) if self.rng.random() < 0.6 else f64_const_bits(self.rng.choice(EDGE_F64_BITS))

    def gen_expr(self, ty: str, depth: int = 0) -> bytes:
        if depth >= 3 or self.rng.random() < 0.35:
            return self.gen_leaf(ty)
        if ty == "i32":
            k = self.rng.randint(0, 11)
            if k <= 3:
                op = self.rng.choice(I32_BINOPS)
                a = self.gen_expr("i32", depth + 1)
                b = self.gen_expr("i32", depth + 1)
                if op in (b"\x6d", b"\x6e", b"\x6f", b"\x70") and self.rng.random() < 0.75:
                    b += i32_const(1) + b"\x72"
                return a + b + op
            if k == 4:
                return self.gen_expr("i32", depth + 1) + self.rng.choice(I32_UNOPS)
            if k == 5:
                return self.gen_expr("i32", depth + 1) + self.gen_expr("i32", depth + 1) + self.rng.choice(I32_CMPS)
            if k == 6:
                return self.gen_expr("i64", depth + 1) + self.gen_expr("i64", depth + 1) + self.rng.choice(I64_CMPS)
            if k == 7:
                return self.gen_expr("f32", depth + 1) + self.gen_expr("f32", depth + 1) + self.rng.choice(F32_CMPS)
            if k == 8:
                return self.gen_expr("f64", depth + 1) + self.gen_expr("f64", depth + 1) + self.rng.choice(F64_CMPS)
            if k == 9:
                op = self.rng.choice([b"\x28", b"\x2c", b"\x2d", b"\x2e", b"\x2f"])
                return self.gen_addr() + op + memarg(0, self.rng.choice([0, 4, 8]))
            if k == 10:
                return self.gen_expr("i32", depth + 1) + self.gen_expr("i32", depth + 1) + self.gen_expr("i32", depth + 1) + b"\x1b"
            x, y = self.pick_loc("i32"), self.pick_loc("i32")
            sh = self.rng.choice([0, 1, 7, 13, 16, 31, 32, -1])
            return local_get(x) + local_get(y) + i32_const(sh) + b"\x76\x73"
        if ty == "i64":
            k = self.rng.randint(0, 6)
            if k <= 2:
                op = self.rng.choice(I64_BINOPS)
                a, b = self.gen_expr("i64", depth + 1), self.gen_expr("i64", depth + 1)
                if op in (b"\x7f", b"\x80", b"\x81", b"\x82") and self.rng.random() < 0.75:
                    b += i64_const(1) + b"\x84"
                return a + b + op
            if k == 3:
                return self.gen_expr("i64", depth + 1) + i64_const(self.rng.choice(EDGE_I64)) + b"\x7e"
            if k == 4:
                return self.gen_expr("i64", depth + 1) + self.rng.choice(I64_UNOPS)
            if k == 5:
                return self.gen_addr() + self.rng.choice([b"\x29", b"\x30", b"\x31", b"\x34", b"\x35"]) + memarg(0, self.rng.choice([0, 8]))
            return self.gen_expr("i32", depth + 1) + self.rng.choice([b"\xac", b"\xad"])
        if ty == "f32":
            k = self.rng.randint(0, 3)
            if k <= 1:
                return self.gen_expr("f32", depth + 1) + self.gen_expr("f32", depth + 1) + self.rng.choice(F32_BINOPS)
            if k == 2:
                return self.gen_expr("f32", depth + 1) + self.rng.choice(F32_UNOPS)
            return self.gen_expr("i32", depth + 1) + self.rng.choice([b"\xb2", b"\xb3", b"\xbe"])
        k = self.rng.randint(0, 3)
        if k <= 1:
            return self.gen_expr("f64", depth + 1) + self.gen_expr("f64", depth + 1) + self.rng.choice(F64_BINOPS)
        if k == 2:
            return self.gen_expr("f64", depth + 1) + self.rng.choice(F64_UNOPS)
        return self.gen_expr("i64", depth + 1) + self.rng.choice([b"\xb9", b"\xba", b"\xbf"])

    def gen_stmt(self, depth: int = 0) -> bytes:
        k = self.rng.randint(0, 10)
        if k <= 2:
            ty = self.rng.choice(["i32", "i64", "f32", "f64"])
            return self.gen_expr(ty) + local_set(self.pick_loc(ty))
        if k == 3:
            op = self.rng.choice([b"\x36", b"\x3a", b"\x3b"])
            return self.gen_addr() + self.gen_expr("i32") + op + memarg(0, self.rng.choice([0, 4]))
        if k == 4:
            return self.gen_addr() + self.gen_expr("i64") + b"\x37" + memarg(0, self.rng.choice([0, 8]))
        if k == 5:
            return (self.gen_expr("i32") + global_set(0)) if self.rng.random() < 0.5 else (self.gen_expr("i64") + global_set(1))
        if k == 6 and depth < 2:
            return self.gen_expr("i32") + b"\x04\x40" + self.gen_stmt(depth + 1) + b"\x05" + self.gen_stmt(depth + 1) + b"\x0b"
        if k == 7 and depth < 2:
            # Counted loop exercising JIT promotion + fuel bailout
            ctr = self.loop_ctrs[depth % len(self.loop_ctrs)]
            iters = self.rng.randint(2, 14)
            return (
                i32_const(iters)
                + local_set(ctr)
                + b"\x03\x40"
                + self.gen_stmt(depth + 1)
                + local_get(ctr)
                + i32_const(1)
                + b"\x6b"
                + local_tee(ctr)
                + i32_const(0)
                + b"\x4a"
                + br_if(0)
                + b"\x0b"
            )
        if k == 8 and depth < 2:
            # br_table
            return (
                b"\x02\x40\x02\x40\x02\x40"
                + local_get(self.pick_loc("i32"))
                + i32_const(3)
                + b"\x71\x0e\x02\x00\x01\x02\x0b"
                + self.gen_stmt(depth + 1)
                + br(1)
                + b"\x0b"
                + self.gen_stmt(depth + 1)
                + b"\x0b"
            )
        if k == 9 and self.use_simd and self.v128_locs:
            va, vb = self.v128_locs[0], self.v128_locs[1]
            op = self.rng.choice(V128_BINOPS)
            return (
                local_get(va)
                + local_get(vb)
                + b"\xfd"
                + uleb(op)
                + local_set(va)
                + local_get(va)
                + b"\xfd"
                + uleb(0x1B)
                + b"\x00"
                + local_set(self.pick_loc("i32"))
            )
        if k == 10 and self.use_eh and depth < 2:
            return (
                b"\x02"
                + T_I32
                + b"\x1f\x40\x01\x00\x00\x00"
                + self.gen_expr("i32")
                + b"\x08\x00\x0b"
                + i32_const(0)
                + b"\x0b"
                + local_set(self.pick_loc("i32"))
            )
        if self.use_call_ref:
            return local_get(self.pick_loc("i32")) + b"\xd2\x01" + call_ref(2) + local_set(self.pick_loc("i32"))
        return local_get(self.pick_loc("i32")) + call(1) + local_set(self.pick_loc("i32"))

    def build(self) -> bytes:
        code = bytearray()
        if self.use_simd and self.v128_locs:
            code += v128_const(self.rng.getrandbits(64), self.rng.getrandbits(64)) + local_set(self.v128_locs[0])
            code += v128_const(self.rng.getrandbits(64), self.rng.getrandbits(64)) + local_set(self.v128_locs[1])
        for _ in range(self.rng.randint(4, 9)):
            code += self.gen_stmt(0)
        # Fold all state into a single i64 digest; canonicalize NaN payloads before reinterpret
        # so W3C Section 4.3.3 non-deterministic NaN payloads match external JS/Wasm oracles.
        f32_loc = self.f32_locs[0]
        f64_loc = self.f64_locs[0]
        f32_canon_i32 = (
            local_get(f32_loc)
            + b"\xbc"
            + i32_const(0x7FC00000)
            + local_get(f32_loc)
            + local_get(f32_loc)
            + b"\x5b"  # f32.eq(x, x): 1 if not NaN, 0 if NaN
            + b"\x1b"  # select
        )
        f64_canon_i64 = (
            local_get(f64_loc)
            + b"\xbd"
            + i64_const(0x7FF8000000000000)
            + local_get(f64_loc)
            + local_get(f64_loc)
            + b"\x61"  # f64.eq(x, x): 1 if not NaN, 0 if NaN
            + b"\x1b"  # select
        )
        code += (
            local_get(self.i32_locs[0])
            + b"\xad"
            + local_get(self.i32_locs[1])
            + b"\xad\x7c"
            + local_get(self.i64_locs[0])
            + b"\x85"
            + local_get(self.i64_locs[1])
            + b"\x85"
            + f32_canon_i32
            + b"\xad\x85"
            + f64_canon_i64
            + b"\x85"
            + global_get(0)
            + b"\xad\x85"
            + global_get(1)
            + b"\x85"
        )
        helper_body = func_body([], local_get(0) + i32_const(0x9E3779B9) + b"\x6c" + i32_const(13) + b"\x76" + local_get(0) + b"\x73")
        t_main = func_type([T_I32, T_I64, T_F32, T_F64], [T_I64])
        t_tag = func_type([T_I32], [])
        t_helper = func_type([T_I32], [T_I32])
        _ = t_ref
        return build_module(
            types=[t_main, t_tag, t_helper],
            funcs=[0, 2],
            memories=[limits(1, 2)],
            tags=[1] if self.use_eh else None,
            globals_list=[
                T_I32 + b"\x01" + i32_const(self.rng.choice(EDGE_I32)) + b"\x0b",
                T_I64 + b"\x01" + i64_const(self.rng.choice(EDGE_I64)) + b"\x0b",
            ],
            exports=[("main", 0, 0)],
            elems=[b"\x03\x00\x01\x01"] if self.use_call_ref else None,
            codes=[func_body(self.local_decls, bytes(code)), helper_body],
        )


def build_cases(
    runner: HarnessRunner,
    fuzz_count: int = 120,
    seed: int = 20261129,
) -> list[Callable[[], AuditCaseResult]]:
    suite = "diff_fuzzer"
    tasks: list[Callable[[], AuditCaseResult]] = []
    master = random.Random(seed)

    for idx in range(fuzz_count):
        sub_rng = random.Random(master.getrandbits(64))
        gen = StructuralWasmGen(
            sub_rng,
            use_ext_locals=(idx % 5 == 0),
            use_eh=(idx % 3 == 0),
            use_simd=(idx % 4 == 0),
            use_call_ref=(idx % 3 == 1),
        )
        wasm = gen.build()
        a0 = f"i32:{sub_rng.choice(EDGE_I32) & 0xFFFFFFFF:#x}"
        a1 = f"i64:{sub_rng.choice(EDGE_I64) & 0xFFFFFFFFFFFFFFFF:#x}"
        a2 = f"f32:{sub_rng.choice(EDGE_F32_BITS):#x}"
        a3 = f"f64:{sub_rng.choice(EDGE_F64_BITS):#x}"
        slices = (idx % 4 == 0)
        # Note: skip Bun oracle on modules using Wasm 3.0 proposals or NaN-bit-sensitive reinterpret
        check_ora = not gen.use_eh and not gen.use_simd and not gen.use_call_ref
        tasks.append(
            lambda n=f"fuzz_{idx:04d}", w=wasm, al=[a0, a1, a2, a3], sl=slices, co=check_ora: runner.run_diff(
                suite, n, w, args=al, ret_types=["i64"], fuel_slices=sl, check_oracle=co
            )
        )

    return tasks
