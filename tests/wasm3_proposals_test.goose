// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe | %FileCheck %s

// Verifies all 5 Wasm 3.0 zero-GC proposals implemented in gosling across BOTH Interp and x86-64 JIT:
//   1. Extended Constant Expressions (`i32/i64` `add/sub/mul` + runtime `global.get` arithmetic)
//   2. Relaxed SIMD (all 20 opcodes `0xFD 0x100..0x113`)
//   3. Memory64 (`limits` 0x04/0x05, 64-bit load/store/size/grow/bulk/v128/overflow-wrap trap)
//   4. Exception Handling (`try_table`, `throw`, `throw_ref`, `exnref`, Section 13 `Tag`, cross-frame & cross-module)
//   5. Typed Function References (`call_ref`, `return_call_ref`, `ref.as_non_null`, `br_on_null`, `br_on_non_null`)

import std;
import binary;
import gosling from "..";

fn push_u32_leb(out: u8[>..]&, val_in: u32) {
    var v = val_in;
    while true {
        var b = (v & 0x7F) as! u8;
        v >>= 7;
        if v != 0 { b |= 0x80; }
        out.push(b);
        if v == 0 { break; }
    }
}

fn push_i32_leb(out: u8[>..]&, val_in: i32) {
    var v = val_in;
    while true {
        var b = (v & 0x7F) as! u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done { b |= 0x80; }
        out.push(b);
        if done { break; }
    }
}

fn push_i64_leb(out: u8[>..]&, val_in: i64) {
    var v = val_in;
    while true {
        var b = (v & 0x7F) as! u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done { b |= 0x80; }
        out.push(b);
        if done { break; }
    }
}

fn push_str(out: u8[>..]&, s: const u8[:]) {
    push_u32_leb(out, s.len as! u32);
    out.append(s);
}

fn push_sec(out: u8[>..]&, id: u8, payload: const u8[:]) {
    out.push(id);
    push_u32_leb(out, payload.len as! u32);
    out.append(payload);
}

fn push_hdr(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);
}

fn push_body(sec: u8[>..]&, locals: const u8[:], body: const u8[:]) {
    let sz = (locals.len + body.len) as! u32;
    push_u32_leb(sec, sz);
    sec.append(locals);
    sec.append(body);
}

fn push_v128_const(out: u8[>..]&, lo: u64, hi: u64) {
    out.push(0xFD);
    out.push(0x0C);
    for k in 8 { out.push(((lo >> ((k as u64) * 8)) & 0xFF) as! u8); }
    for k in 8 { out.push(((hi >> ((k as u64) * 8)) & 0xFF) as! u8); }
}

fn run_both_val(
    mod:    const gosling::Module&,
    jit:    const gosling::JitModule&,
    name:   const u8[:],
    args:   const gosling::Val[:],
    inst_i: gosling::Instance&,
    inst_j: gosling::Instance&,
) -> gosling::Val[..8], gosling::TrapCode {
    let ri, ti = gosling::call(inst_i, mod, name, args);
    let rj, tj = gosling::jit_call(inst_j, mod, jit, name, args);
    assert(ti == tj);
    assert(ri.len == rj.len);
    for k in ri.len {
        assert(ri[k].kind == rj[k].kind);
        assert(ri[k].bits == rj[k].bits);
        assert(ri[k].bits_hi == rj[k].bits_hi);
    }
    return ri, ti;
}

// 1. Extended Constant Expressions: global arithmetic + runtime imported-global expr + active data offset expr.
fn test_extended_const_expr() {
    var wasm: u8[>..] = [];
    push_hdr(wasm);

    // Type 0: () -> (i64, i32)
    var s_type: u8[>..] = [];
    s_type.push(1);
    s_type.push(0x60); s_type.push(0); s_type.push(2); s_type.push(0x7E); s_type.push(0x7F);
    push_sec(wasm, 1, s_type[..]);

    // Import 0: env.base_i64 (global i64 const), Import 1: env.off_i32 (global i32 const)
    var s_imp: u8[>..] = [];
    s_imp.push(2);
    push_str(s_imp, "env"); push_str(s_imp, "base_i64"); s_imp.push(0x03); s_imp.push(0x7E); s_imp.push(0x00);
    push_str(s_imp, "env"); push_str(s_imp, "off_i32"); s_imp.push(0x03); s_imp.push(0x7F); s_imp.push(0x00);
    push_sec(wasm, 2, s_imp[..]);

    // Func 0: type 0
    var s_fn: u8[>..] = [1, 0];
    push_sec(wasm, 3, s_fn[..]);

    // Memory 0: 1 page
    var s_mem: u8[>..] = [1, 0x00, 1];
    push_sec(wasm, 5, s_mem[..]);

    // Globals:
    //   g2 (i32 const): (6 * 7) + (10 - 2) = 50
    //   g3 (i64 const): (global.get 0 * 3) + 100
    var s_glob: u8[>..] = [];
    s_glob.push(2);
    s_glob.push(0x7F); s_glob.push(0x00);
    s_glob.push(0x41); push_i32_leb(s_glob, 6);
    s_glob.push(0x41); push_i32_leb(s_glob, 7);
    s_glob.push(0x6C); // i32.mul
    s_glob.push(0x41); push_i32_leb(s_glob, 10);
    s_glob.push(0x41); push_i32_leb(s_glob, 2);
    s_glob.push(0x6B); // i32.sub
    s_glob.push(0x6A); // i32.add
    s_glob.push(0x0B);

    s_glob.push(0x7E); s_glob.push(0x00);
    s_glob.push(0x23); s_glob.push(0); // global.get 0
    s_glob.push(0x42); push_i64_leb(s_glob, 3);
    s_glob.push(0x7E); // i64.mul
    s_glob.push(0x42); push_i64_leb(s_glob, 100);
    s_glob.push(0x7C); // i64.add
    s_glob.push(0x0B);
    push_sec(wasm, 6, s_glob[..]);

    // Export "check" -> func 0
    var s_exp: u8[>..] = [];
    s_exp.push(1);
    push_str(s_exp, "check"); s_exp.push(0x00); s_exp.push(0);
    push_sec(wasm, 7, s_exp[..]);

    // Code: return (global.get 3, global.get 2 + i32.load8_u(48) + i32.load8_u(49))
    var s_code: u8[>..] = [1];
    var body: u8[>..] = [
        0x23, 3,
        0x23, 2,
        0x41, 48, 0x2D, 0, 0, // i32.load8_u addr=48 ('W'=87)
        0x6A,
        0x41, 49, 0x2D, 0, 0, // i32.load8_u addr=49 ('3'=51)
        0x6A,
        0x0B,
    ];
    let no_loc: u8[1] = [0];
    push_body(s_code, no_loc[..], body[..]);
    push_sec(wasm, 10, s_code[..]);

    // Data segment 0: active mem 0 at (global.get 1 + 16), bytes "W3"
    var s_data: u8[>..] = [];
    s_data.push(1);
    s_data.push(0x00);
    s_data.push(0x23); s_data.push(1); // global.get 1 (=32)
    s_data.push(0x41); push_i32_leb(s_data, 16);
    s_data.push(0x6A); // i32.add (=48)
    s_data.push(0x0B);
    push_str(s_data, "W3");
    push_sec(wasm, 11, s_data[..]);

    var mod = gosling::Module { .. };
    assert(gosling::parse_module(mod, wasm[..]) == gosling::WasmError.Ok);
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    assert(gosling::jit_compile_module(jit, mod));

    let imp_globs: gosling::Val[2] = [gosling::val_i64(400), gosling::val_i32(32)];
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    assert(gosling::instantiate_with_globals(inst_i, mod, imp_globs[..]) == gosling::TrapCode.None);
    assert(gosling::instantiate_with_globals(inst_j, mod, imp_globs[..]) == gosling::TrapCode.None);

    let no_args: gosling::Val[..1] = [];
    let res, tr = run_both_val(mod, jit, "check", no_args[..], inst_i, inst_j);
    assert(tr == gosling::TrapCode.None && res.len == 2);
    assert(res[0].bits == 1300); // 400*3 + 100
    assert((res[1].bits as! u32) == (50 + 87 + 51)); // 188
    print("ext_const_ok:", res[0].bits, " ", res[1].bits as! u32, "\n");
}

// 2. Relaxed SIMD: exercises all 20 opcodes (`0xFD 0x100..0x113`) across Interp and JIT.
fn test_relaxed_simd() {
    var wasm: u8[>..] = [];
    push_hdr(wasm);

    // Type 0: () -> (i64)
    var s_type: u8[>..] = [1, 0x60, 0, 1, 0x7E];
    push_sec(wasm, 1, s_type[..]);

    var s_fn: u8[>..] = [1, 0];
    push_sec(wasm, 3, s_fn[..]);

    var s_exp: u8[>..] = [];
    s_exp.push(1);
    push_str(s_exp, "run"); s_exp.push(0x00); s_exp.push(0);
    push_sec(wasm, 7, s_exp[..]);

    // Build a function combining outputs of all 20 Relaxed SIMD opcodes into a deterministic checksum!
    var body: u8[>..] = [];
    let f2: u32 = binary::bits_of_f32(2.0);
    let f3: u32 = binary::bits_of_f32(3.0);
    let f5: u32 = binary::bits_of_f32(5.0);
    let d2: u64 = binary::bits_of_f64(2.0);
    let d3: u64 = binary::bits_of_f64(3.0);
    let d5: u64 = binary::bits_of_f64(5.0);

    // Accumulator starts at 0 (i64)
    body.push(0x42); body.push(0);

    // (1) i8x16.relaxed_swizzle (0x100): pick byte 2 (=0x33) -> lane 0
    push_v128_const(body, 0x8877665544332211, 0);
    push_v128_const(body, 2, 0);
    body.push(0xFD); push_u32_leb(body, 0x100);
    body.push(0xFD); body.push(0x16); body.push(0); // i8x16.extract_lane_u 0 (=0x33=51)
    body.push(0xAD); // i64.extend_i32_u
    body.push(0x7C); // i64.add

    // (2) i32x4.relaxed_trunc_f32x4_s (0x101): trunc(-3.5) -> -3
    let fn35: u32 = binary::bits_of_f32(-3.5);
    push_v128_const(body, fn35, 0);
    body.push(0xFD); push_u32_leb(body, 0x101);
    body.push(0xFD); body.push(0x1B); body.push(0); // i32x4.extract_lane 0 (=-3)
    body.push(0xAC); // i64.extend_i32_s
    body.push(0x7C);

    // (3) i32x4.relaxed_trunc_f32x4_u (0x102): trunc(5.0) -> 5
    push_v128_const(body, f5, 0);
    body.push(0xFD); push_u32_leb(body, 0x102);
    body.push(0xFD); body.push(0x1B); body.push(0); // =5
    body.push(0xAD);
    body.push(0x7C);

    // (4) i32x4.relaxed_trunc_f64x2_s_zero (0x103): trunc(-7.2) -> -7
    let dn72: u64 = binary::bits_of_f64(-7.2);
    push_v128_const(body, dn72, 0);
    body.push(0xFD); push_u32_leb(body, 0x103);
    body.push(0xFD); body.push(0x1B); body.push(0); // =-7
    body.push(0xAC);
    body.push(0x7C);

    // (5) i32x4.relaxed_trunc_f64x2_u_zero (0x104): trunc(9.9) -> 9
    let d99: u64 = binary::bits_of_f64(9.9);
    push_v128_const(body, d99, 0);
    body.push(0xFD); push_u32_leb(body, 0x104);
    body.push(0xFD); body.push(0x1B); body.push(0); // =9
    body.push(0xAD);
    body.push(0x7C);

    // (6) f32x4.relaxed_madd (0x105): 2*3 + 5 = 11.0 -> trunc 11
    push_v128_const(body, f2, 0);
    push_v128_const(body, f3, 0);
    push_v128_const(body, f5, 0);
    body.push(0xFD); push_u32_leb(body, 0x105);
    body.push(0xFD); body.push(0x1F); body.push(0); // f32x4.extract_lane 0
    body.push(0xA8); // i32.trunc_f32_s (=11)
    body.push(0xAC);
    body.push(0x7C);

    // (7) f32x4.relaxed_nmadd (0x106): -(2*3) + 5 = -1.0 -> -1
    push_v128_const(body, f2, 0);
    push_v128_const(body, f3, 0);
    push_v128_const(body, f5, 0);
    body.push(0xFD); push_u32_leb(body, 0x106);
    body.push(0xFD); body.push(0x1F); body.push(0);
    body.push(0xA8); // =-1
    body.push(0xAC);
    body.push(0x7C);

    // (8) f64x2.relaxed_madd (0x107): 2*3 + 5 = 11.0 -> 11
    push_v128_const(body, d2, 0);
    push_v128_const(body, d3, 0);
    push_v128_const(body, d5, 0);
    body.push(0xFD); push_u32_leb(body, 0x107);
    body.push(0xFD); body.push(0x21); body.push(0); // f64x2.extract_lane 0
    body.push(0xB0); // i64.trunc_f64_s (=11)
    body.push(0x7C);

    // (9) f64x2.relaxed_nmadd (0x108): -(2*3) + 5 = -1.0 -> -1
    push_v128_const(body, d2, 0);
    push_v128_const(body, d3, 0);
    push_v128_const(body, d5, 0);
    body.push(0xFD); push_u32_leb(body, 0x108);
    body.push(0xFD); body.push(0x21); body.push(0);
    body.push(0xB0); // =-1
    body.push(0x7C);

    // (10..13) i8x16/i16x8/i32x4/i64x2.relaxed_laneselect (0x109..0x10C): MSB=1 selects a, MSB=0 selects b
    push_v128_const(body, 10, 0);
    push_v128_const(body, 20, 0);
    push_v128_const(body, 0x80, 0);
    body.push(0xFD); push_u32_leb(body, 0x109);
    body.push(0xFD); body.push(0x16); body.push(0); // =10
    body.push(0xAD); body.push(0x7C);

    push_v128_const(body, 30, 0);
    push_v128_const(body, 40, 0);
    push_v128_const(body, 0x0000, 0);
    body.push(0xFD); push_u32_leb(body, 0x10A);
    body.push(0xFD); body.push(0x19); body.push(0); // =40
    body.push(0xAD); body.push(0x7C);

    push_v128_const(body, 50, 0);
    push_v128_const(body, 60, 0);
    push_v128_const(body, 0x80000000, 0);
    body.push(0xFD); push_u32_leb(body, 0x10B);
    body.push(0xFD); body.push(0x1B); body.push(0); // =50
    body.push(0xAD); body.push(0x7C);

    push_v128_const(body, 70, 0);
    push_v128_const(body, 80, 0);
    push_v128_const(body, 0, 0);
    body.push(0xFD); push_u32_leb(body, 0x10C);
    body.push(0xFD); body.push(0x1D); body.push(0); // =80
    body.push(0x7C);

    // (14..17) f32x4/f64x2 relaxed_min / relaxed_max (0x10D..0x110)
    push_v128_const(body, f2, 0);
    push_v128_const(body, f5, 0);
    body.push(0xFD); push_u32_leb(body, 0x10D); // min(2,5)=2
    body.push(0xFD); body.push(0x1F); body.push(0); body.push(0xA8); body.push(0xAC); body.push(0x7C);

    push_v128_const(body, f2, 0);
    push_v128_const(body, f5, 0);
    body.push(0xFD); push_u32_leb(body, 0x10E); // max(2,5)=5
    body.push(0xFD); body.push(0x1F); body.push(0); body.push(0xA8); body.push(0xAC); body.push(0x7C);

    push_v128_const(body, d2, 0);
    push_v128_const(body, d5, 0);
    body.push(0xFD); push_u32_leb(body, 0x10F); // min(2,5)=2
    body.push(0xFD); body.push(0x21); body.push(0); body.push(0xB0); body.push(0x7C);

    push_v128_const(body, d2, 0);
    push_v128_const(body, d5, 0);
    body.push(0xFD); push_u32_leb(body, 0x110); // max(2,5)=5
    body.push(0xFD); body.push(0x21); body.push(0); body.push(0xB0); body.push(0x7C);

    // (18) i16x8.relaxed_q15mulr_s (0x111): (16384 * 16384 + 16384) >> 15 = 8192
    push_v128_const(body, 16384, 0);
    push_v128_const(body, 16384, 0);
    body.push(0xFD); push_u32_leb(body, 0x111);
    body.push(0xFD); body.push(0x18); body.push(0); // =8192
    body.push(0xAC); body.push(0x7C);

    // (19) i16x8.relaxed_dot_i8x16_i7x16_s (0x112): bytes (3, 4) dot (5, 6) = 15 + 24 = 39
    push_v128_const(body, 0x0403, 0);
    push_v128_const(body, 0x0605, 0);
    body.push(0xFD); push_u32_leb(body, 0x112);
    body.push(0xFD); body.push(0x18); body.push(0); // =39
    body.push(0xAC); body.push(0x7C);

    // (20) i32x4.relaxed_dot_i8x16_i7x16_add_s (0x113): (1,2,3,4) dot (5,6,7,8) + 100 = (5+12+21+32)+100 = 170
    push_v128_const(body, 0x04030201, 0);
    push_v128_const(body, 0x08070605, 0);
    push_v128_const(body, 100, 0);
    body.push(0xFD); push_u32_leb(body, 0x113);
    body.push(0xFD); body.push(0x1B); body.push(0); // =170
    body.push(0xAC); body.push(0x7C);

    body.push(0x0B);

    var s_code: u8[>..] = [1];
    let no_loc: u8[1] = [0];
    push_body(s_code, no_loc[..], body[..]);
    push_sec(wasm, 10, s_code[..]);

    var mod = gosling::Module { .. };
    assert(gosling::parse_module(mod, wasm[..]) == gosling::WasmError.Ok);
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    assert(gosling::jit_compile_module(jit, mod));

    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    assert(gosling::instantiate(inst_i, mod) == gosling::TrapCode.None);
    assert(gosling::instantiate(inst_j, mod) == gosling::TrapCode.None);

    let no_args: gosling::Val[..1] = [];
    let res, tr = run_both_val(mod, jit, "run", no_args[..], inst_i, inst_j);
    let expect: i64 = 51 - 3 + 5 - 7 + 9 + 11 - 1 + 11 - 1 + 10 + 40 + 50 + 80 + 2 + 5 + 2 + 5 + 8192 + 39 + 170;
    assert(tr == gosling::TrapCode.None && res.len == 1);
    assert((res[0].bits as! i64) == expect);
    print("relaxed_simd_ok:", res[0].bits as! i64, "\n");
}

// 3. Memory64: 64-bit addressing, memory.size/grow, bulk fill/copy, SIMD v128 load/store, overflow-wrap trap.
fn test_memory64() {
    var wasm: u8[>..] = [];
    push_hdr(wasm);

    // Type 0: () -> (i64)
    // Type 1: (i64) -> (i64)
    var s_type: u8[>..] = [
        2,
        0x60, 0, 1, 0x7E,
        0x60, 1, 0x7E, 1, 0x7E,
    ];
    push_sec(wasm, 1, s_type[..]);

    var s_fn: u8[>..] = [2, 0, 1];
    push_sec(wasm, 3, s_fn[..]);

    // Memory 0: i64, min=1, max=4 (flag 0x05)
    var s_mem: u8[>..] = [1, 0x05, 1, 4];
    push_sec(wasm, 5, s_mem[..]);

    var s_exp: u8[>..] = [];
    s_exp.push(2);
    push_str(s_exp, "ops"); s_exp.push(0x00); s_exp.push(0);
    push_str(s_exp, "wrap"); s_exp.push(0x00); s_exp.push(1);
    push_sec(wasm, 7, s_exp[..]);

    var s_code: u8[>..] = [2];
    let no_loc: u8[1] = [0];

    // Func 0 ("ops"):
    //   - check active data at 64 ("M64!") -> i32.load(64)
    //   - memory.grow(2) -> returns 1, memory.size -> returns 3
    //   - memory.grow(10) -> returns -1 (exceeds max=4)
    //   - memory.fill(1024, 0xAB, 16), memory.copy(2048, 1024, 16)
    //   - v128.load(2048), v128.store(4096), i64.load(4096)
    var b0: u8[>..] = [];
    // memory.fill(1024, 0x22, 16)
    b0.push(0x42); push_i64_leb(b0, 1024);
    b0.push(0x41); push_i32_leb(b0, 0x22);
    b0.push(0x42); push_i64_leb(b0, 16);
    b0.push(0xFC); b0.push(11); b0.push(0);
    // memory.copy(2048, 1024, 16)
    b0.push(0x42); push_i64_leb(b0, 2048);
    b0.push(0x42); push_i64_leb(b0, 1024);
    b0.push(0x42); push_i64_leb(b0, 16);
    b0.push(0xFC); b0.push(10); b0.push(0); b0.push(0);
    // v128.store(4096, v128.load(2048))
    b0.push(0x42); push_i64_leb(b0, 4096);
    b0.push(0x42); push_i64_leb(b0, 2048);
    b0.push(0xFD); b0.push(0x00); b0.push(0); b0.push(0); // v128.load align=0 off=0
    b0.push(0xFD); b0.push(0x0B); b0.push(0); b0.push(0); // v128.store align=0 off=0
    // sum: i64.load8_u(64) ['M'=77] + memory.grow(2) [=1] + memory.size() [=3]
    //      + (memory.grow(10) == -1) [=1] + i64.load8_u(4096) [=0x22=34]
    b0.push(0x42); push_i64_leb(b0, 64); b0.push(0x31); b0.push(0); b0.push(0); // i64.load8_u(64) = 77
    b0.push(0x42); push_i64_leb(b0, 2); b0.push(0x40); b0.push(0); // memory.grow(2) = 1
    b0.push(0x7C);
    b0.push(0x3F); b0.push(0); // memory.size() = 3
    b0.push(0x7C);
    b0.push(0x42); push_i64_leb(b0, 10); b0.push(0x40); b0.push(0); // memory.grow(10) = -1
    b0.push(0x42); push_i64_leb(b0, -1);
    b0.push(0x51); // i64.eq -> 1
    b0.push(0xAD); // i64.extend_i32_u
    b0.push(0x7C);
    b0.push(0x42); push_i64_leb(b0, 4096); b0.push(0x31); b0.push(0); b0.push(0); // = 34
    b0.push(0x7C);
    b0.push(0x0B);
    push_body(s_code, no_loc[..], b0[..]);

    // Func 1 ("wrap"): i64.load align=0 offset=32 (base=local 0) -> tests 64-bit add overflow trap!
    var b1: u8[>..] = [];
    b1.push(0x20); b1.push(0); // local.get 0
    b1.push(0x29); b1.push(0); push_u32_leb(b1, 32); // i64.load off=32
    b1.push(0x0B);
    push_body(s_code, no_loc[..], b1[..]);
    push_sec(wasm, 10, s_code[..]);

    // Active data segment at i64.const 64 ("M64!")
    var s_data: u8[>..] = [];
    s_data.push(1);
    s_data.push(0x00);
    s_data.push(0x42); push_i64_leb(s_data, 64);
    s_data.push(0x0B);
    push_str(s_data, "M64!");
    push_sec(wasm, 11, s_data[..]);

    var mod = gosling::Module { .. };
    assert(gosling::parse_module(mod, wasm[..]) == gosling::WasmError.Ok);
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    assert(gosling::jit_compile_module(jit, mod));

    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    assert(gosling::instantiate(inst_i, mod) == gosling::TrapCode.None);
    assert(gosling::instantiate(inst_j, mod) == gosling::TrapCode.None);

    let no_args: gosling::Val[..1] = [];
    let res, tr = run_both_val(mod, jit, "ops", no_args[..], inst_i, inst_j);
    assert(tr == gosling::TrapCode.None && res.len == 1);
    assert(res[0].bits == (77 + 1 + 3 + 1 + 34)); // 116

    // Overflow-wrap check: (0xFFFFFFFFFFFFFFF0 + 32) must trap MemoryOutOfBounds, NOT wrap to 0x10!
    let wrap_args: gosling::Val[1] = [gosling::val_u64(0xFFFFFFFFFFFFFFF0)];
    let _, tr_w = run_both_val(mod, jit, "wrap", wrap_args[..], inst_i, inst_j);
    assert(tr_w == gosling::TrapCode.MemoryOutOfBounds);
    print("memory64_ok:", res[0].bits, "\n");
}

// 4. Exception Handling (`try_table`, `throw`, `throw_ref`, `exnref`, Section 13 `Tag`):
//    tests cross-frame unwinding (native JIT RSB flush!), nested same-PC `try_table`, `catch_ref` + `throw_ref`,
//    `catch_all`, uncaught trap, null `throw_ref` trap, AND cross-module tag catch via `Linker`.
fn test_exception_handling() {
    var wasm: u8[>..] = [];
    push_hdr(wasm);

    // Type 0: (i32) -> ()        [tag 0]
    // Type 1: (i32) -> (i32)     [exported tests]
    // Type 2: () -> (i32, exnref) [block type for catch_ref]
    // Type 3: () -> (i32)
    var s_type: u8[>..] = [
        4,
        0x60, 1, 0x7F, 0,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 0, 2, 0x7F, 0x69,
        0x60, 0, 1, 0x7F,
    ];
    push_sec(wasm, 1, s_type[..]);

    // Funcs: 0=thrower(t0), 1=mid(t0), 2=catch_xframe(t1), 3=catch_rethrow(t1), 4=uncaught(t1), 5=null_rethrow(t3)
    var s_fn: u8[>..] = [6, 0, 0, 1, 1, 1, 3];
    push_sec(wasm, 3, s_fn[..]);

    // Section 13 (Tag): 1 tag, attr=0, type_idx=0
    var s_tag: u8[>..] = [1, 0x00, 0];
    push_sec(wasm, 13, s_tag[..]);

    var s_exp: u8[>..] = [];
    s_exp.push(4);
    push_str(s_exp, "catch_xframe"); s_exp.push(0x00); s_exp.push(2);
    push_str(s_exp, "catch_rethrow"); s_exp.push(0x00); s_exp.push(3);
    push_str(s_exp, "uncaught"); s_exp.push(0x00); s_exp.push(4);
    push_str(s_exp, "null_rethrow"); s_exp.push(0x00); s_exp.push(5);
    push_sec(wasm, 7, s_exp[..]);

    var s_code: u8[>..] = [6];
    let no_loc: u8[1] = [0];

    // Func 0: local.get 0; throw 0
    var b0: u8[>..] = [0x20, 0, 0x08, 0, 0x0B];
    push_body(s_code, no_loc[..], b0[..]);

    // Func 1: local.get 0; i32.const 10; i32.add; call 0
    var b1: u8[>..] = [0x20, 0, 0x41, 10, 0x6A, 0x10, 0, 0x0B];
    push_body(s_code, no_loc[..], b1[..]);

    // Func 2 (catch_xframe):
    //   block (result i32)
    //     try_table (catch 0 0)        ;; outer catch -> returns payload
    //       try_table (catch 0 1)      ;; inner same-PC catch -> targets block 0!
    //         local.get 0; call 1      ;; throws x+10 from 2 frames deep!
    //       end
    //     end
    //     i32.const 999
    //   end
    //   i32.const 1; i32.add           ;; returns (x + 10) + 1
    var b2: u8[>..] = [
        0x02, 0x7F,                 // block (result i32)
        0x1F, 0x40, 1, 0x00, 0, 0,  // try_table () (catch 0 label=0)
        0x1F, 0x40, 1, 0x00, 0, 1,  // try_table () (catch 0 label=1 -> block!)
        0x20, 0, 0x10, 1,           // local.get 0; call 1
        0x0B,                       // end inner try_table
        0x0B,                       // end outer try_table
        0x41, 0xE7, 0x07,           // i32.const 999 (unreached)
        0x0B,                       // end block
        0x41, 1, 0x6A,              // + 1
        0x0B,
    ];
    push_body(s_code, no_loc[..], b2[..]);

    // Func 3 (catch_rethrow):
    //   block $outer (result i32)
    //     try_table (catch 0 $outer)
    //       block $inner (type 2: () -> (i32, exnref))
    //         try_table (catch_ref 0 $inner)
    //           local.get 0; call 0
    //         end
    //         unreachable
    //       end
    //       ;; stack: [i32, exnref] -> rethrow via throw_ref!
    //       throw_ref
    //     end
    //     i32.const -1
    //   end
    //   i32.const 100; i32.add
    var b3: u8[>..] = [
        0x02, 0x7F,                 // block $outer (result i32)
        0x1F, 0x40, 1, 0x00, 0, 0,  // try_table (catch 0 label=0 -> $outer)
        0x02, 0x02,                 // block $inner (type 2: result i32 exnref)
        0x1F, 0x40, 1, 0x01, 0, 0,  // try_table (catch_ref 0 label=0 -> $inner)
        0x20, 0, 0x10, 0,           // local.get 0; call 0
        0x0B,                       // end inner try_table
        0x00,                       // unreachable
        0x0B,                       // end $inner -> stack: [i32, exnref]
        0x0A,                       // throw_ref -> caught by $outer!
        0x0B,                       // end outer try_table
        0x41, 0x7F,                 // i32.const -1
        0x0B,                       // end $outer
        0x41, 0xE4, 0x00, 0x6A,     // + 100
        0x0B,
    ];
    push_body(s_code, no_loc[..], b3[..]);

    // Func 4 (uncaught): local.get 0; call 1; i32.const 0
    var b4: u8[>..] = [0x20, 0, 0x10, 1, 0x41, 0, 0x0B];
    push_body(s_code, no_loc[..], b4[..]);

    // Func 5 (null_rethrow): ref.null exn (0x69); throw_ref
    var b5: u8[>..] = [0xD0, 0x69, 0x0A, 0x0B];
    push_body(s_code, no_loc[..], b5[..]);
    push_sec(wasm, 10, s_code[..]);

    var mod = gosling::Module { .. };
    assert(gosling::parse_module(mod, wasm[..]) == gosling::WasmError.Ok);
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    assert(gosling::jit_compile_module(jit, mod));

    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    assert(gosling::instantiate(inst_i, mod) == gosling::TrapCode.None);
    assert(gosling::instantiate(inst_j, mod) == gosling::TrapCode.None);

    let a42: gosling::Val[1] = [gosling::val_i32(42)];
    let r1, t1 = run_both_val(mod, jit, "catch_xframe", a42[..], inst_i, inst_j);
    assert(t1 == gosling::TrapCode.None && (r1[0].bits as! u32) == 53);

    let r2, t2 = run_both_val(mod, jit, "catch_rethrow", a42[..], inst_i, inst_j);
    assert(t2 == gosling::TrapCode.None && (r2[0].bits as! u32) == 142);

    let _, t3 = run_both_val(mod, jit, "uncaught", a42[..], inst_i, inst_j);
    assert(t3 == gosling::TrapCode.UncaughtException);

    let no_args: gosling::Val[..1] = [];
    let _, t4 = run_both_val(mod, jit, "null_rethrow", no_args[..], inst_i, inst_j);
    assert(t4 == gosling::TrapCode.NullReference);

    // Cross-module exception tag linking via Linker!
    var mod_a_bytes: u8[>..] = [];
    push_hdr(mod_a_bytes);
    var ta: u8[>..] = [1, 0x60, 1, 0x7F, 0];
    push_sec(mod_a_bytes, 1, ta[..]);
    var fa: u8[>..] = [1, 0];
    push_sec(mod_a_bytes, 3, fa[..]);
    var tga: u8[>..] = [1, 0x00, 0];
    push_sec(mod_a_bytes, 13, tga[..]);
    var ea: u8[>..] = [];
    ea.push(2);
    push_str(ea, "err"); ea.push(0x04); ea.push(0);
    push_str(ea, "boom"); ea.push(0x00); ea.push(0);
    push_sec(mod_a_bytes, 7, ea[..]);
    var ca: u8[>..] = [1];
    var ba: u8[>..] = [0x20, 0, 0x08, 0, 0x0B];
    push_body(ca, no_loc[..], ba[..]);
    push_sec(mod_a_bytes, 10, ca[..]);

    var mod_b_bytes: u8[>..] = [];
    push_hdr(mod_b_bytes);
    var tb: u8[>..] = [2, 0x60, 1, 0x7F, 0, 0x60, 1, 0x7F, 1, 0x7F];
    push_sec(mod_b_bytes, 1, tb[..]);
    var ib: u8[>..] = [];
    ib.push(2);
    push_str(ib, "A"); push_str(ib, "err"); ib.push(0x04); ib.push(0x00); ib.push(0);
    push_str(ib, "A"); push_str(ib, "boom"); ib.push(0x00); ib.push(0);
    push_sec(mod_b_bytes, 2, ib[..]);
    var fb: u8[>..] = [1, 1];
    push_sec(mod_b_bytes, 3, fb[..]);
    var eb: u8[>..] = [];
    eb.push(1);
    push_str(eb, "catch_a"); eb.push(0x00); eb.push(1);
    push_sec(mod_b_bytes, 7, eb[..]);
    var cb: u8[>..] = [1];
    var bb: u8[>..] = [
        0x02, 0x7F,
        0x1F, 0x40, 1, 0x00, 0, 0,
        0x20, 0, 0x10, 0, // call A.boom
        0x0B,
        0x41, 0,
        0x0B,
        0x41, 1, 0x6A,
        0x0B,
    ];
    push_body(cb, no_loc[..], bb[..]);
    push_sec(mod_b_bytes, 10, cb[..]);

    var src_a = gosling::Module { .. };
    var src_b = gosling::Module { .. };
    assert(gosling::parse_module(src_a, mod_a_bytes[..], gosling::SandboxLimits { .. }, true) == gosling::WasmError.Ok);
    assert(gosling::parse_module(src_b, mod_b_bytes[..], gosling::SandboxLimits { .. }, true) == gosling::WasmError.Ok);

    var lnk = gosling::Linker { .. };
    var smod = gosling::Module { .. };
    var sinst = gosling::Instance { .. };
    var sjit = gosling::JitModule { .. };
    defer gosling::jit_free(sjit);
    gosling::linker_init(lnk, smod, sinst, sjit);
    let slot_a, tra = gosling::linker_instantiate(lnk, smod, sinst, sjit, src_a, "A");
    assert(tra == gosling::TrapCode.None && gosling::linker_register(lnk, slot_a, "A"));
    let slot_b, trb = gosling::linker_instantiate(lnk, smod, sinst, sjit, src_b, "B");
    assert(trb == gosling::TrapCode.None);

    var out_i: gosling::Val[..32] = [];
    var out_j: gosling::Val[..32] = [];
    let a777: gosling::Val[1] = [gosling::val_i32(777)];
    assert(gosling::linker_call(lnk, smod, sinst, sjit, slot_b, "catch_a", a777[..], false, out_i) == gosling::TrapCode.None);
    assert(gosling::linker_call(lnk, smod, sinst, sjit, slot_b, "catch_a", a777[..], true, out_j) == gosling::TrapCode.None);
    assert(out_i.len == 1 && out_j.len == 1 && (out_i[0].bits as! u32) == 778 && out_i[0].bits == out_j[0].bits);
    print("exn_ok:", r1[0].bits as! u32, " ", r2[0].bits as! u32, " ", out_i[0].bits as! u32, "\n");
}

// 5. Typed Function References: `call_ref`, `return_call_ref` (O(1) stack), `ref.as_non_null`,
//    `br_on_null`, `br_on_non_null`, and NullReference traps.
fn test_typed_func_refs() {
    var wasm: u8[>..] = [];
    push_hdr(wasm);

    // Type 0: (i32) -> (i32)
    // Type 1: (i32, i32) -> (i32)
    // Type 2: (i32) -> (i32)   [same sig, distinct type idx]
    var s_type: u8[>..] = [
        3,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 2, 0x7F, 0x7F, 1, 0x7F,
        0x60, 1, 0x7F, 1, 0x7F,
    ];
    push_sec(wasm, 1, s_type[..]);

    // Funcs:
    //   0: inc(x) -> x + 1 (type 0)
    //   1: tail_sum(n, acc) -> if n==0 acc else return_call_ref 1 (n-1, acc+n, ref.func 1) (type 1)
    //   2: call_ref_ok(x) -> call_ref 0 (x, ref.as_non_null(ref.func 0)) (type 0)
    //   3: call_ref_null(x) -> call_ref 0 (x, ref.null 0) -> NullReference (type 0)
    //   4: branch_refs(sel) -> tests br_on_null & br_on_non_null (type 0)
    //   5: as_non_null_trap(x) -> ref.as_non_null(ref.null func) -> NullReference (type 0)
    var s_fn: u8[>..] = [6, 0, 1, 0, 0, 0, 0];
    push_sec(wasm, 3, s_fn[..]);

    var s_exp: u8[>..] = [];
    s_exp.push(5);
    push_str(s_exp, "tail_sum"); s_exp.push(0x00); s_exp.push(1);
    push_str(s_exp, "call_ref_ok"); s_exp.push(0x00); s_exp.push(2);
    push_str(s_exp, "call_ref_null"); s_exp.push(0x00); s_exp.push(3);
    push_str(s_exp, "branch_refs"); s_exp.push(0x00); s_exp.push(4);
    push_str(s_exp, "as_non_null_trap"); s_exp.push(0x00); s_exp.push(5);
    push_sec(wasm, 7, s_exp[..]);

    // Declarative elem segment declaring funcs 0 and 1 for `ref.func`!
    var s_elem: u8[>..] = [1, 0x03, 0x00, 2, 0, 1];
    push_sec(wasm, 9, s_elem[..]);

    var s_code: u8[>..] = [6];
    let no_loc: u8[1] = [0];

    // Func 0: x + 1
    var b0: u8[>..] = [0x20, 0, 0x41, 1, 0x6A, 0x0B];
    push_body(s_code, no_loc[..], b0[..]);

    // Func 1 (tail_sum): if n == 0 return acc; else return_call_ref 1 (n - 1, acc + n, ref.func 1)
    var b1: u8[>..] = [
        0x20, 0, 0x45,              // local.get 0; i32.eqz
        0x04, 0x7F,                 // if (result i32)
        0x20, 1,                    // local.get 1 (acc)
        0x05,                       // else
        0x20, 0, 0x41, 1, 0x6B,     // n - 1
        0x20, 1, 0x20, 0, 0x6A,     // acc + n
        0xD2, 1,                    // ref.func 1
        0x15, 1,                    // return_call_ref 1
        0x0B,
        0x0B,
    ];
    push_body(s_code, no_loc[..], b1[..]);

    // Func 2 (call_ref_ok): call_ref 0 (x, ref.as_non_null(ref.func 0))
    var b2: u8[>..] = [0x20, 0, 0xD2, 0, 0xD4, 0x14, 0, 0x0B];
    push_body(s_code, no_loc[..], b2[..]);

    // Func 3 (call_ref_null): call_ref 0 (x, ref.null type=0)
    var b3: u8[>..] = [0x20, 0, 0xD0, 0, 0x14, 0, 0x0B];
    push_body(s_code, no_loc[..], b3[..]);

    // Func 4 (branch_refs):
    //   sel == 0 -> br_on_null exits $done with 111
    //   sel == 1 -> br_on_non_null exits $nonnull with ref -> call_ref 0 (20) = 21
    let b4_loc: u8[4] = [1, 1, 0x63, 0]; // 1 local of type (ref null 0)
    var b4_code: u8[>..] = [
        0x02, 0x7F,
        0x02, 0x63, 0,
        0x41, 0xEF, 0x00,           // i32.const 111
        0x20, 0,
        0x04, 0x63, 0,
        0xD2, 0,
        0x05,
        0xD0, 0,
        0x0B,
        0xD5, 1,                    // br_on_null 1 ($done)
        0xD6, 0,                    // br_on_non_null 0 ($nonnull)
        0x00,
        0x0B,                       // end $nonnull -> stack: [ref]
        0x21, 1,                    // local.set 1
        0x41, 20,                   // i32.const 20
        0x20, 1,                    // local.get 1
        0x14, 0,                    // call_ref 0 -> 21
        0x0B,                       // end $done
        0x0B,
    ];
    push_body(s_code, b4_loc[..], b4_code[..]);

    // Func 5 (as_non_null_trap): ref.null func; ref.as_non_null; drop; i32.const 0
    var b5: u8[>..] = [0xD0, 0x70, 0xD4, 0x1A, 0x41, 0, 0x0B];
    push_body(s_code, no_loc[..], b5[..]);
    push_sec(wasm, 10, s_code[..]);

    var mod = gosling::Module { .. };
    assert(gosling::parse_module(mod, wasm[..]) == gosling::WasmError.Ok);
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    assert(gosling::jit_compile_module(jit, mod));

    let tight = gosling::SandboxLimits { max_call_depth: 16, enable_fuel: false, .. };
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    assert(gosling::instantiate(inst_i, mod, tight) == gosling::TrapCode.None);
    assert(gosling::instantiate(inst_j, mod, tight) == gosling::TrapCode.None);

    // O(1) stack tail recursion: 5000 steps with max_call_depth = 16 -> sum(1..5000) = 12502500
    let a_ts: gosling::Val[2] = [gosling::val_i32(5000), gosling::val_i32(0)];
    let r_ts, t_ts = run_both_val(mod, jit, "tail_sum", a_ts[..], inst_i, inst_j);
    assert(t_ts == gosling::TrapCode.None && (r_ts[0].bits as! u32) == 12502500);

    let a41: gosling::Val[1] = [gosling::val_i32(41)];
    let r_ok, t_ok = run_both_val(mod, jit, "call_ref_ok", a41[..], inst_i, inst_j);
    assert(t_ok == gosling::TrapCode.None && (r_ok[0].bits as! u32) == 42);

    let _, t_null = run_both_val(mod, jit, "call_ref_null", a41[..], inst_i, inst_j);
    assert(t_null == gosling::TrapCode.NullReference);

    let a0: gosling::Val[1] = [gosling::val_i32(0)];
    let a1: gosling::Val[1] = [gosling::val_i32(1)];
    let r_b0, t_b0 = run_both_val(mod, jit, "branch_refs", a0[..], inst_i, inst_j);
    let r_b1, t_b1 = run_both_val(mod, jit, "branch_refs", a1[..], inst_i, inst_j);
    assert(t_b0 == gosling::TrapCode.None && (r_b0[0].bits as! u32) == 111);
    assert(t_b1 == gosling::TrapCode.None && (r_b1[0].bits as! u32) == 21);

    let _, t_ann = run_both_val(mod, jit, "as_non_null_trap", a0[..], inst_i, inst_j);
    assert(t_ann == gosling::TrapCode.NullReference);
    print("typed_funcref_ok:", r_ts[0].bits as! u32, " ", r_ok[0].bits as! u32, " ", r_b0[0].bits as! u32, " ", r_b1[0].bits as! u32, "\n");
}

// 6. Table64 (64-bit table indexing, table.size/grow/get/set/call_indirect) + strict RefQual/local_init/rec validation.
fn test_table64_and_strict_refs() {
    var wasm: u8[>..] = [];
    push_hdr(wasm);
    // Type 0: (i32) -> (i32); Type 1: () -> (i64); Type 2: (i64) -> (i32)
    var s_type: u8[>..] = [
        3,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 0, 1, 0x7E,
        0x60, 1, 0x7E, 1, 0x7F,
    ];
    push_sec(wasm, 1, s_type[..]);
    // Funcs: 0=add7(t0), 1=ops(t1), 2=oob(t2)
    var s_fn: u8[>..] = [3, 0, 1, 2];
    push_sec(wasm, 3, s_fn[..]);
    // Table 0: funcref, i64 limits min=2, max=4 (flag 0x05)
    var s_tbl: u8[>..] = [1, 0x70, 0x05, 2, 4];
    push_sec(wasm, 4, s_tbl[..]);
    var s_exp: u8[>..] = [];
    s_exp.push(2);
    push_str(s_exp, "ops"); s_exp.push(0x00); s_exp.push(1);
    push_str(s_exp, "oob"); s_exp.push(0x00); s_exp.push(2);
    push_sec(wasm, 7, s_exp[..]);
    // Active elem on table 0 at i64.const 1: [func 0]
    var s_elem: u8[>..] = [1, 0x00, 0x42, 1, 0x0B, 1, 0];
    push_sec(wasm, 9, s_elem[..]);
    var s_code: u8[>..] = [3];
    let no_loc: u8[1] = [0];
    // Func 0: x + 7
    var b0: u8[>..] = [0x20, 0, 0x41, 7, 0x6A, 0x0B];
    push_body(s_code, no_loc[..], b0[..]);
    // Func 1 ("ops"):
    //   table.grow(ref.func 0, 2) -> prev=2; table.size -> 4; table.grow(ref.null func, 1) -> -1;
    //   call_indirect type=0 tbl=0 (arg=35, idx=i64.const 3) -> 42;
    //   return prev(2) + size(4) + (grow_fail == -1 ? 1 : 0) + 42 = 49
    var b1: u8[>..] = [
        0xD2, 0, 0x42, 2, 0xFC, 15, 0,              // table.grow(ref.func 0, 2) -> 2
        0xFC, 16, 0, 0x7C,                           // + table.size(0) [=4]
        0xD0, 0x70, 0x42, 1, 0xFC, 15, 0,            // table.grow(null, 1) -> -1
        0x42, 0x7F, 0x51, 0xAD, 0x7C,                // + (== -1) [=1]
        0x41, 35, 0x42, 3, 0x11, 0, 0, 0xAD, 0x7C,   // + call_indirect(35, 3) [=42]
        0x0B,
    ];
    push_body(s_code, no_loc[..], b1[..]);
    // Func 2 ("oob"): call_indirect type=0 tbl=0 (arg=1, idx=local.get 0)
    var b2: u8[>..] = [0x41, 1, 0x20, 0, 0x11, 0, 0, 0x0B];
    push_body(s_code, no_loc[..], b2[..]);
    push_sec(wasm, 10, s_code[..]);

    var mod = gosling::Module { .. };
    assert(gosling::parse_module(mod, wasm[..]) == gosling::WasmError.Ok);
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    assert(gosling::jit_compile_module(jit, mod));
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    assert(gosling::instantiate(inst_i, mod) == gosling::TrapCode.None);
    assert(gosling::instantiate(inst_j, mod) == gosling::TrapCode.None);

    let no_args: gosling::Val[..1] = [];
    let res, tr = run_both_val(mod, jit, "ops", no_args[..], inst_i, inst_j);
    assert(tr == gosling::TrapCode.None && res.len == 1 && res[0].bits == 49);

    // 64-bit index > 0xFFFFFFFF must trap TableOutOfBounds (not truncate to 1!).
    let hi_idx: gosling::Val[1] = [gosling::val_u64(0x100000001)];
    let _, tr_oob = run_both_val(mod, jit, "oob", hi_idx[..], inst_i, inst_j);
    assert(tr_oob == gosling::TrapCode.TableOutOfBounds);

    // Negative static check: reading uninitialized non-nullable local `(local (ref 0))` must fail validation!
    var bad_init: u8[>..] = [];
    push_hdr(bad_init);
    var bt: u8[>..] = [1, 0x60, 0, 0];
    push_sec(bad_init, 1, bt[..]);
    var bf: u8[>..] = [1, 0];
    push_sec(bad_init, 3, bf[..]);
    var bc: u8[>..] = [1];
    let bad_loc:  u8[4] = [1, 1, 0x64, 0]; // 1 local of (ref 0) [non-nullable!]
    let bad_body: u8[4] = [0x20, 0, 0x1A, 0x0B]; // local.get 0; drop; end
    push_body(bc, bad_loc[..], bad_body[..]);
    push_sec(bad_init, 10, bc[..]);
    var bad_mod = gosling::Module { .. };
    assert(gosling::parse_module(bad_mod, bad_init[..]) == gosling::WasmError.TypeValidationFailed);

    print("table64_strict_ok:", res[0].bits, "\n");
}

fn main() {
    test_extended_const_expr();
    test_relaxed_simd();
    test_memory64();
    test_exception_handling();
    test_typed_func_refs();
    test_table64_and_strict_refs();
}

// CHECK: ext_const_ok:1300 188
// CHECK: relaxed_simd_ok:8670
// CHECK: memory64_ok:116
// CHECK: exn_ok:53 142 778
// CHECK: typed_funcref_ok:12502500 42 111 21
// CHECK: table64_strict_ok:49
