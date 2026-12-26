// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// Verifies bit-exact Interpreter vs x86-64 XMM JIT parity for lowered 128-bit Wasm SIMD
// opcodes (bitwise, splat, shuffle, swizzle, bitselect, select, extract, i8/i16/i32/i64,
// f32/f64 incl. NaN/sNaN/-0.0, OOB v128.load/store) and chunked StreamingCompiler behavior.
import std;
import binary;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_sec(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

fn push_body(code: u8[>..]&, body: const u8[:]) {
    gosling::encode_u32_leb(body.len as! u32, code);
    code.append(body);
}

fn push_fd(dst: u8[>..]&, sub_op: u32) {
    dst.push(0xFD);
    gosling::encode_u32_leb(sub_op, dst);
}

fn push_v128(dst: u8[>..]&, lo: u64, hi: u64) {
    push_fd(dst, gosling::OP_SIMD_V128_CONST);
    for i in 8 { dst.push(((lo >> ((i as u64) * 8)) & 0xFF) as! u8); }
    for i in 8 { dst.push(((hi >> ((i as u64) * 8)) & 0xFF) as! u8); }
}

fn add_v128_bin_fn(code: u8[>..]&, sub_op: u32) {
    var b: u8[>..] = [];
    b.push(0);
    b.push(0x20); b.push(0);
    b.push(0x20); b.push(1);
    push_fd(b, sub_op);
    b.push(0x0B);
    push_body(code, b[..]);
}

fn add_v128_un_fn(code: u8[>..]&, sub_op: u32) {
    var b: u8[>..] = [];
    b.push(0);
    b.push(0x20); b.push(0);
    push_fd(b, sub_op);
    b.push(0x0B);
    push_body(code, b[..]);
}

fn add_v128_pred_fn(code: u8[>..]&, sub_op: u32) {
    var b: u8[>..] = [];
    b.push(0);
    b.push(0x20); b.push(0);
    push_fd(b, sub_op);
    b.push(0x0B);
    push_body(code, b[..]);
}

fn build_simd_ops_wasm(out: u8[>..]&, ops: const u32[:], kind: const u8[:]) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types:
    //   0: (v128, v128) -> v128
    //   1: (v128) -> v128
    //   2: (v128) -> i32
    let types: u8[18] = [
        3,
        0x60, 2, 0x7B, 0x7B, 1, 0x7B,
        0x60, 1, 0x7B, 1, 0x7B,
        0x60, 1, 0x7B, 1, 0x7F,
        0,
    ];
    append_sec(out, 1, types[0..17]);

    var funcs: u8[>..] = [];
    gosling::encode_u32_leb(ops.len as! u32, funcs);
    for k in kind {
        funcs.push(k);
    }
    append_sec(out, 3, funcs[..]);

    var exp: u8[>..] = [];
    gosling::encode_u32_leb(ops.len as! u32, exp);
    for i in ops.len {
        var name: u8[..16] = [];
        name.push('f');
        if i >= 100 { name.push(('0' + (i / 100)) as! u8); }
        if i >= 10 { name.push(('0' + ((i / 10) % 10)) as! u8); }
        name.push(('0' + (i % 10)) as! u8);
        exp.push(name.len as! u8);
        exp.append(name[..]);
        exp.push(0x00);
        gosling::encode_u32_leb(i as! u32, exp);
    }
    append_sec(out, 7, exp[..]);

    var code: u8[>..] = [];
    gosling::encode_u32_leb(ops.len as! u32, code);
    for op, i in ops {
        if kind[i] == 0 {
            add_v128_bin_fn(code, op);
        } else if kind[i] == 1 {
            add_v128_un_fn(code, op);
        } else {
            add_v128_pred_fn(code, op);
        }
    }
    append_sec(out, 10, code[..]);
}

fn fn_name_for(idx: i64, out: u8[..16]&) {
    out.clear();
    out.push('f');
    if idx >= 100 { out.push(('0' + (idx / 100)) as! u8); }
    if idx >= 10 { out.push(('0' + ((idx / 10) % 10)) as! u8); }
    out.push(('0' + (idx % 10)) as! u8);
}

fn check_v128_parity(
    sub:    lit::T&,
    inst_i: gosling::Instance&,
    inst_j: gosling::Instance&,
    mod:    const gosling::Module&,
    jit:    const gosling::JitModule&,
    name:   const u8[:],
    args:   const gosling::Val[:],
    label:  const u8[:],
) {
    let ri, ti = gosling::call(inst_i, mod, name, args);
    let rj, tj = gosling::jit_call(inst_j, mod, jit, name, args);
    sub.assert_eq(tj, ti, label);
    guard ti == gosling::TrapCode.None && tj == gosling::TrapCode.None else { return; }
    sub.assert_eq(rj.len, ri.len, label);
    guard ri.len > 0 && rj.len == ri.len else { return; }
    sub.assert_eq(rj[0].bits, ri[0].bits, label);
    sub.assert_eq(rj[0].bits_hi, ri[0].bits_hi, label);
}

fn build_simd_misc_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types:
    //   0: (i32, v128) -> v128        (store then load / select)
    //   1: (v128, v128, v128) -> v128 (bitselect)
    //   2: (v128, v128) -> v128       (shuffle)
    //   3: (i32) -> v128              (splats / load)
    //   4: (i64) -> v128              (i64x2.splat)
    //   5: (v128) -> i32              (extract i8s/u, i16s/u, i32)
    //   6: (v128) -> i64              (extract i64)
    //   7: (i32, v128) -> i32         (store+load roundtrip with offset)
    //   8: (v128, v128, i32) -> v128  (select_v128)
    //   9: (i32) -> i32               (cold+hot loop mixing shl and add)
    var types: u8[>..] = [];
    types.push(10);
    let t0: u8[6] = [0x60, 2, 0x7F, 0x7B, 1, 0x7B]; types.append(t0[..]);
    let t1: u8[7] = [0x60, 3, 0x7B, 0x7B, 0x7B, 1, 0x7B]; types.append(t1[..]);
    let t2: u8[6] = [0x60, 2, 0x7B, 0x7B, 1, 0x7B]; types.append(t2[..]);
    let t3: u8[5] = [0x60, 1, 0x7F, 1, 0x7B]; types.append(t3[..]);
    let t4: u8[5] = [0x60, 1, 0x7E, 1, 0x7B]; types.append(t4[..]);
    let t5: u8[5] = [0x60, 1, 0x7B, 1, 0x7F]; types.append(t5[..]);
    let t6: u8[5] = [0x60, 1, 0x7B, 1, 0x7E]; types.append(t6[..]);
    let t7: u8[6] = [0x60, 2, 0x7F, 0x7B, 1, 0x7F]; types.append(t7[..]);
    let t8: u8[7] = [0x60, 3, 0x7B, 0x7B, 0x7F, 1, 0x7B]; types.append(t8[..]);
    let t9: u8[5] = [0x60, 1, 0x7F, 1, 0x7F]; types.append(t9[..]);
    append_sec(out, 1, types[..]);

    // f0: mem_rt(addr, v)      type 0 (v128.store offset=0; v128.load offset=0)
    // f1: mem_oob(addr)        type 3 (v128.load offset=8)
    // f2: bitselect(a, b, c)   type 1
    // f3: shuffle_mix(a, b)    type 2 (reads from both a and b)
    // f4: shuffle_b(a, b)      type 2 (reads only from b)
    // f5: splat_i8(x)          type 3
    // f6: splat_i16(x)         type 3
    // f7: splat_i32(x)         type 3
    // f8: splat_i64(x)         type 4
    // f9: ext_i8s_hi(v)        type 5 (lane 15)
    // f10: ext_i8u_hi(v)       type 5 (lane 9)
    // f11: ext_i16s_hi(v)      type 5 (lane 7)
    // f12: ext_i16u_lo(v)      type 5 (lane 2)
    // f13: ext_i32_hi(v)       type 5 (lane 3)
    // f14: ext_i64_hi(v)       type 6 (lane 1)
    // f15: sel_v128(a, b, c)   type 8
    // f16: mem_store_oob(a, v) type 0 (v128.store offset=8; v128.const 0)
    // f17: cold_mix(n)         type 9 (mixes lowered i32x4.add with cold i32x4.shl)
    // f18: ext_f32_hi(v)       type 5 (f32x4.extract_lane 2; i32.reinterpret_f32)
    // f19: ext_f64_lo(v)       type 6 (f64x2.extract_lane 0; i64.reinterpret_f64)
    let funcs: u8[21] = [20, 0, 3, 1, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 5, 6, 8, 0, 9, 5, 6];
    append_sec(out, 3, funcs[..]);

    let mem: u8[4] = [1, 0x01, 1, 2];
    append_sec(out, 5, mem[..]);

    var exp: u8[>..] = [];
    exp.push(20);
    let names: (const u8[:])[20] = [
        "mem_rt", "mem_oob", "bitselect", "shuffle_mix", "shuffle_b",
        "splat_i8", "splat_i16", "splat_i32", "splat_i64", "ext_i8s_hi",
        "ext_i8u_hi", "ext_i16s_hi", "ext_i16u_lo", "ext_i32_hi", "ext_i64_hi",
        "sel_v128", "mem_store_oob", "cold_mix", "ext_f32_hi", "ext_f64_lo",
    ];
    for nm, i in names {
        exp.push(nm.len as! u8);
        exp.append(nm);
        exp.push(0x00);
        exp.push(i as! u8);
    }
    append_sec(out, 7, exp[..]);

    var code: u8[>..] = [];
    code.push(20);

    // f0: mem_rt
    var b: u8[>..] = [];
    b.push(0); b.push(0x20); b.push(0); b.push(0x20); b.push(1);
    push_fd(b, gosling::OP_SIMD_V128_STORE); b.push(4); b.push(0);
    b.push(0x20); b.push(0);
    push_fd(b, gosling::OP_SIMD_V128_LOAD); b.push(4); b.push(0);
    b.push(0x0B);
    push_body(code, b[..]);

    // f1: mem_oob
    b.clear();
    b.push(0); b.push(0x20); b.push(0);
    push_fd(b, gosling::OP_SIMD_V128_LOAD); b.push(4); b.push(8);
    b.push(0x0B);
    push_body(code, b[..]);

    // f2: bitselect
    b.clear();
    b.push(0); b.push(0x20); b.push(0); b.push(0x20); b.push(1); b.push(0x20); b.push(2);
    push_fd(b, gosling::OP_SIMD_V128_BITSELECT);
    b.push(0x0B);
    push_body(code, b[..]);

    // f3: shuffle_mix
    b.clear();
    b.push(0); b.push(0x20); b.push(0); b.push(0x20); b.push(1);
    push_fd(b, gosling::OP_SIMD_I8X16_SHUFFLE);
    let m1: u8[16] = [0, 16, 15, 31, 7, 23, 8, 24, 3, 19, 12, 28, 1, 17, 14, 30];
    b.append(m1[..]);
    b.push(0x0B);
    push_body(code, b[..]);

    // f4: shuffle_b
    b.clear();
    b.push(0); b.push(0x20); b.push(0); b.push(0x20); b.push(1);
    push_fd(b, gosling::OP_SIMD_I8X16_SHUFFLE);
    let m2: u8[16] = [31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16];
    b.append(m2[..]);
    b.push(0x0B);
    push_body(code, b[..]);

    // f5..f8: splats
    let splats: u32[4] = [
        gosling::OP_SIMD_I8X16_SPLAT,
        gosling::OP_SIMD_I16X8_SPLAT,
        gosling::OP_SIMD_I32X4_SPLAT,
        gosling::OP_SIMD_I64X2_SPLAT,
    ];
    for sp in splats {
        b.clear();
        b.push(0); b.push(0x20); b.push(0);
        push_fd(b, sp);
        b.push(0x0B);
        push_body(code, b[..]);
    }

    // f9..f14: integer extracts
    let ext_ops: u32[6] = [
        gosling::OP_SIMD_I8X16_EXTRACT_S,
        gosling::OP_SIMD_I8X16_EXTRACT_U,
        gosling::OP_SIMD_I16X8_EXTRACT_S,
        gosling::OP_SIMD_I16X8_EXTRACT_U,
        gosling::OP_SIMD_I32X4_EXTRACT,
        gosling::OP_SIMD_I64X2_EXTRACT,
    ];
    let ext_lanes: u8[6] = [15, 9, 7, 2, 3, 1];
    for eo, ei in ext_ops {
        b.clear();
        b.push(0); b.push(0x20); b.push(0);
        push_fd(b, eo); b.push(ext_lanes[ei]);
        b.push(0x0B);
        push_body(code, b[..]);
    }

    // f15: sel_v128(a, b, c)
    b.clear();
    b.push(0); b.push(0x20); b.push(0); b.push(0x20); b.push(1); b.push(0x20); b.push(2);
    b.push(0x1B); // select
    b.push(0x0B);
    push_body(code, b[..]);

    // f16: mem_store_oob(addr, v)
    b.clear();
    b.push(0); b.push(0x20); b.push(0); b.push(0x20); b.push(1);
    push_fd(b, gosling::OP_SIMD_V128_STORE); b.push(4); b.push(8);
    push_v128(b, 0, 0);
    b.push(0x0B);
    push_body(code, b[..]);

    // f17: cold_mix(n)
    b.clear();
    b.push(1); b.push(1); b.push(0x7B); // local 1: v128
    push_v128(b, 0x0000000200000001, 0x0000000400000003);
    b.push(0x21); b.push(1);
    b.push(0x03); b.push(0x40);
    b.push(0x20); b.push(1);
    b.push(0x41); b.push(1);
    push_fd(b, gosling::OP_SIMD_I32X4_SHL); // RUN_COLD
    push_v128(b, 0x0000000100000001, 0x0000000100000001);
    push_fd(b, gosling::OP_SIMD_I32X4_ADD); // hot XMM
    b.push(0x21); b.push(1);
    b.push(0x20); b.push(0); b.push(0x41); b.push(1); b.push(0x6B); b.push(0x22); b.push(0);
    b.push(0x0D); b.push(0);
    b.push(0x0B);
    b.push(0x20); b.push(1);
    push_fd(b, gosling::OP_SIMD_I32X4_EXTRACT); b.push(2);
    b.push(0x0B);
    push_body(code, b[..]);

    // f18: ext_f32_hi(v)
    b.clear();
    b.push(0); b.push(0x20); b.push(0);
    push_fd(b, gosling::OP_SIMD_F32X4_EXTRACT); b.push(2);
    b.push(0xBC); // i32.reinterpret_f32
    b.push(0x0B);
    push_body(code, b[..]);

    // f19: ext_f64_lo(v)
    b.clear();
    b.push(0); b.push(0x20); b.push(0);
    push_fd(b, gosling::OP_SIMD_F64X2_EXTRACT); b.push(0);
    b.push(0xBD); // i64.reinterpret_f64
    b.push(0x0B);
    push_body(code, b[..]);

    append_sec(out, 10, code[..]);
}

fn test_simd_jit_all_lowered_ops(t: lit::T&) {
    t.run("JIT vs Interp bit-exact parity across lowered integer, float, NaN, and predicate SIMD ops") { sub =>
        let bin_ops: u32[89] = [
            gosling::OP_SIMD_V128_AND, gosling::OP_SIMD_V128_ANDNOT, gosling::OP_SIMD_V128_OR,
            gosling::OP_SIMD_V128_XOR, gosling::OP_SIMD_I8X16_SWIZZLE,
            gosling::OP_SIMD_I8X16_ADD, gosling::OP_SIMD_I8X16_SUB,
            gosling::OP_SIMD_I8X16_MIN_S, gosling::OP_SIMD_I8X16_MIN_U,
            gosling::OP_SIMD_I8X16_MAX_S, gosling::OP_SIMD_I8X16_MAX_U,
            gosling::OP_SIMD_I8X16_EQ, gosling::OP_SIMD_I8X16_NE,
            gosling::OP_SIMD_I8X16_LT_S, gosling::OP_SIMD_I8X16_LT_U,
            gosling::OP_SIMD_I8X16_GT_S, gosling::OP_SIMD_I8X16_GT_U,
            gosling::OP_SIMD_I8X16_LE_S, gosling::OP_SIMD_I8X16_LE_U,
            gosling::OP_SIMD_I8X16_GE_S, gosling::OP_SIMD_I8X16_GE_U,
            gosling::OP_SIMD_I16X8_ADD, gosling::OP_SIMD_I16X8_SUB, gosling::OP_SIMD_I16X8_MUL,
            gosling::OP_SIMD_I16X8_MIN_S, gosling::OP_SIMD_I16X8_MIN_U,
            gosling::OP_SIMD_I16X8_MAX_S, gosling::OP_SIMD_I16X8_MAX_U,
            gosling::OP_SIMD_I16X8_EQ, gosling::OP_SIMD_I16X8_NE,
            gosling::OP_SIMD_I16X8_LT_S, gosling::OP_SIMD_I16X8_LT_U,
            gosling::OP_SIMD_I16X8_GT_S, gosling::OP_SIMD_I16X8_GT_U,
            gosling::OP_SIMD_I16X8_LE_S, gosling::OP_SIMD_I16X8_LE_U,
            gosling::OP_SIMD_I16X8_GE_S, gosling::OP_SIMD_I16X8_GE_U,
            gosling::OP_SIMD_I32X4_ADD, gosling::OP_SIMD_I32X4_SUB, gosling::OP_SIMD_I32X4_MUL,
            gosling::OP_SIMD_I32X4_MIN_S, gosling::OP_SIMD_I32X4_MIN_U,
            gosling::OP_SIMD_I32X4_MAX_S, gosling::OP_SIMD_I32X4_MAX_U,
            gosling::OP_SIMD_I32X4_EQ, gosling::OP_SIMD_I32X4_NE,
            gosling::OP_SIMD_I32X4_LT_S, gosling::OP_SIMD_I32X4_LT_U,
            gosling::OP_SIMD_I32X4_GT_S, gosling::OP_SIMD_I32X4_GT_U,
            gosling::OP_SIMD_I32X4_LE_S, gosling::OP_SIMD_I32X4_LE_U,
            gosling::OP_SIMD_I32X4_GE_S, gosling::OP_SIMD_I32X4_GE_U,
            gosling::OP_SIMD_I64X2_ADD, gosling::OP_SIMD_I64X2_SUB, gosling::OP_SIMD_I64X2_MUL,
            gosling::OP_SIMD_I64X2_EQ, gosling::OP_SIMD_I64X2_NE,
            gosling::OP_SIMD_I64X2_LT_S, gosling::OP_SIMD_I64X2_GT_S,
            gosling::OP_SIMD_I64X2_LE_S, gosling::OP_SIMD_I64X2_GE_S,
            gosling::OP_SIMD_F32X4_ADD, gosling::OP_SIMD_F32X4_SUB,
            gosling::OP_SIMD_F32X4_MUL, gosling::OP_SIMD_F32X4_DIV,
            gosling::OP_SIMD_F32X4_MIN, gosling::OP_SIMD_F32X4_MAX,
            gosling::OP_SIMD_F32X4_PMIN, gosling::OP_SIMD_F32X4_PMAX,
            gosling::OP_SIMD_F32X4_EQ, gosling::OP_SIMD_F32X4_NE,
            gosling::OP_SIMD_F32X4_LT, gosling::OP_SIMD_F32X4_GT,
            gosling::OP_SIMD_F32X4_LE, gosling::OP_SIMD_F32X4_GE,
            gosling::OP_SIMD_F64X2_ADD, gosling::OP_SIMD_F64X2_SUB,
            gosling::OP_SIMD_F64X2_MUL, gosling::OP_SIMD_F64X2_DIV,
            gosling::OP_SIMD_F64X2_MIN, gosling::OP_SIMD_F64X2_MAX,
            gosling::OP_SIMD_F64X2_PMIN, gosling::OP_SIMD_F64X2_PMAX,
            gosling::OP_SIMD_F64X2_EQ, gosling::OP_SIMD_F64X2_NE,
            gosling::OP_SIMD_F64X2_LT,
        ];
        // Build combined op list including remaining f64 cmps, unaries, and predicates.
        var ops:   u32[>..] = [];
        var kinds: u8[>..]  = [];
        for op in bin_ops { ops.push(op); kinds.push(0); }
        let extra_bin: u32[3] = [
            gosling::OP_SIMD_F64X2_GT, gosling::OP_SIMD_F64X2_LE, gosling::OP_SIMD_F64X2_GE,
        ];
        for op in extra_bin { ops.push(op); kinds.push(0); }
        let un_ops: u32[15] = [
            gosling::OP_SIMD_V128_NOT,
            gosling::OP_SIMD_I8X16_NEG, gosling::OP_SIMD_I8X16_ABS,
            gosling::OP_SIMD_I16X8_NEG, gosling::OP_SIMD_I16X8_ABS,
            gosling::OP_SIMD_I32X4_NEG, gosling::OP_SIMD_I32X4_ABS,
            gosling::OP_SIMD_I64X2_NEG, gosling::OP_SIMD_I64X2_ABS,
            gosling::OP_SIMD_F32X4_NEG, gosling::OP_SIMD_F32X4_ABS, gosling::OP_SIMD_F32X4_SQRT,
            gosling::OP_SIMD_F64X2_NEG, gosling::OP_SIMD_F64X2_ABS, gosling::OP_SIMD_F64X2_SQRT,
        ];
        for op in un_ops { ops.push(op); kinds.push(1); }
        let pred_ops: u32[9] = [
            gosling::OP_SIMD_V128_ANY_TRUE,
            gosling::OP_SIMD_I8X16_ALL_TRUE, gosling::OP_SIMD_I16X8_ALL_TRUE,
            gosling::OP_SIMD_I32X4_ALL_TRUE, gosling::OP_SIMD_I64X2_ALL_TRUE,
            gosling::OP_SIMD_I8X16_BITMASK, gosling::OP_SIMD_I16X8_BITMASK,
            gosling::OP_SIMD_I32X4_BITMASK, gosling::OP_SIMD_I64X2_BITMASK,
        ];
        for op in pred_ops { ops.push(op); kinds.push(2); }

        var wasm: u8[>..] = [];
        build_simd_ops_wasm(wasm, ops[..], kinds[..]);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "simd module parses");
        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "simd module JIT compiles");

        var inst_i = gosling::Instance { .. };
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_i, mod), gosling::TrapCode.None, "inst_i ok");
        sub.assert_eq(gosling::instantiate(inst_j, mod), gosling::TrapCode.None, "inst_j ok");

        // Vectors cover INT_MIN, 0, -1, 15/16/127/128/255 (swizzle), -0.0, +0.0, qNaN, sNaN, negative floats.
        let a_lo: u64[6] = [
            0x800000007FFFFFFF,
            0x0000000080000000, // (+0.0, -0.0) in f32x4
            0x7FC012347F800001, // (sNaN, non-canon qNaN) in f32x4
            0x8000000000000000, // -0.0 in f64x2
            0x7FF0000000000001, // sNaN in f64x2
            0xFFFFFFFF00010203,
        ];
        let a_hi: u64[6] = [
            0x00FF807F01020380,
            0xBF80000040200000, // (2.5, -1.0) in f32x4
            0xFFC000007F800000, // (+Inf, -qNaN) in f32x4
            0xC024000000000000, // -10.0 in f64x2
            0xFFF8000000000042, // -qNaN payload in f64x2
            0x7F80000080000000,
        ];
        let b_lo: u64[6] = [
            0x0F107F80FF000102,
            0x8000000000000000, // (-0.0, +0.0) in f32x4
            0x3F8000003F800000, // (1.0, 1.0) in f32x4
            0x0000000000000000, // +0.0 in f64x2
            0x4008000000000000, // 3.0 in f64x2
            0x0000000000000000,
        ];
        let b_hi: u64[6] = [
            0x11050E0F7E81FE00,
            0x40000000BF800000, // (-1.0, 2.0) in f32x4
            0xFF8000007FC00000, // (qNaN, -Inf) in f32x4
            0x4024000000000000, // +10.0 in f64x2
            0x7FF8000000000000, // canon qNaN in f64x2
            0x8000000000000000,
        ];

        var nm: u8[..16] = [];
        for i in ops.len {
            fn_name_for(i, nm);
            for c in 6 {
                let va = gosling::Val { kind: gosling::ValType.V128, bits: a_lo[c], bits_hi: a_hi[c] };
                let vb = gosling::Val { kind: gosling::ValType.V128, bits: b_lo[c], bits_hi: b_hi[c] };
                if kinds[i] == 0 {
                    let args: gosling::Val[2] = [va, vb];
                    check_v128_parity(sub, inst_i, inst_j, mod, jit, nm[..], args[..], nm[..]);
                } else {
                    let args: gosling::Val[1] = [va];
                    check_v128_parity(sub, inst_i, inst_j, mod, jit, nm[..], args[..], nm[..]);
                }
            }
        }
    }
}

fn test_simd_mem_shuffle_bitselect_and_cold_mix(t: lit::T&) {
    t.run("v128 load/store/OOB, shuffle, bitselect, splat, extract, select, and RUN_COLD mix") { sub =>
        var wasm: u8[>..] = [];
        build_simd_misc_wasm(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "misc simd parses");
        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "misc simd JIT compiles");

        var inst_i = gosling::Instance { .. };
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_i, mod), gosling::TrapCode.None, "inst_i ok");
        sub.assert_eq(gosling::instantiate(inst_j, mod), gosling::TrapCode.None, "inst_j ok");

        let va = gosling::Val { kind: gosling::ValType.V128, bits: 0x0706050403020100, bits_hi: 0x8F0E0D0C0B0A0908 };
        let vb = gosling::Val { kind: gosling::ValType.V128, bits: 0xF7F6F5F4F3F2F1F0, bits_hi: 0xFFFEEEDDCCBBAA99 };
        let vc = gosling::Val { kind: gosling::ValType.V128, bits: 0x0F0F00FFAA55F0F0, bits_hi: 0xFF00FF0012345678 };

        let rt_args: gosling::Val[2] = [gosling::val_i32(65520), va];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "mem_rt", rt_args[..], "mem_rt top of page");

        // OOB load & store (65521 + 16 > 65536 and offset=8 wraparound)
        let oob1: gosling::Val[1] = [gosling::val_i32(65513)];
        let _, ti_o1 = gosling::call(inst_i, mod, "mem_oob", oob1[..]);
        let _, tj_o1 = gosling::jit_call(inst_j, mod, jit, "mem_oob", oob1[..]);
        sub.assert_eq(ti_o1, gosling::TrapCode.MemoryOutOfBounds, "interp load oob");
        sub.assert_eq(tj_o1, gosling::TrapCode.MemoryOutOfBounds, "jit load oob");

        let oob2: gosling::Val[1] = [gosling::val_u32(0xFFFFFFFF)];
        let _, tj_o2 = gosling::jit_call(inst_j, mod, jit, "mem_oob", oob2[..]);
        sub.assert_eq(tj_o2, gosling::TrapCode.MemoryOutOfBounds, "jit u32 wraparound oob");

        let soob: gosling::Val[2] = [gosling::val_i32(65520), va];
        let _, tj_so = gosling::jit_call(inst_j, mod, jit, "mem_store_oob", soob[..]);
        sub.assert_eq(tj_so, gosling::TrapCode.MemoryOutOfBounds, "jit store oob");

        let bs_args: gosling::Val[3] = [va, vb, vc];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "bitselect", bs_args[..], "bitselect");

        let sh_args: gosling::Val[2] = [va, vb];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "shuffle_mix", sh_args[..], "shuffle_mix");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "shuffle_b", sh_args[..], "shuffle_b");

        let sp8: gosling::Val[1] = [gosling::val_i32(0x12AB)];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "splat_i8", sp8[..], "splat_i8");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "splat_i16", sp8[..], "splat_i16");
        let sp32: gosling::Val[1] = [gosling::val_u32(0xDEADBEEF)];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "splat_i32", sp32[..], "splat_i32");
        let sp64: gosling::Val[1] = [gosling::val_u64(0x0123456789ABCDEF)];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "splat_i64", sp64[..], "splat_i64");

        let ext_v: gosling::Val[1] = [va];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "ext_i8s_hi", ext_v[..], "ext_i8s_hi");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "ext_i8u_hi", ext_v[..], "ext_i8u_hi");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "ext_i16s_hi", ext_v[..], "ext_i16s_hi");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "ext_i16u_lo", ext_v[..], "ext_i16u_lo");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "ext_i32_hi", ext_v[..], "ext_i32_hi");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "ext_i64_hi", ext_v[..], "ext_i64_hi");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "ext_f32_hi", ext_v[..], "ext_f32_hi");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "ext_f64_lo", ext_v[..], "ext_f64_lo");

        let sel0: gosling::Val[3] = [va, vb, gosling::val_i32(0)];
        let sel1: gosling::Val[3] = [va, vb, gosling::val_i32(7)];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "sel_v128", sel0[..], "sel_v128 false");
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "sel_v128", sel1[..], "sel_v128 true");

        let cm: gosling::Val[1] = [gosling::val_i32(10)];
        check_v128_parity(sub, inst_i, inst_j, mod, jit, "cold_mix", cm[..], "cold_mix shl+add");
    }
}

fn test_streaming_compiler(t: lit::T&) {
    t.run("StreamingCompiler handles 1-byte, 3-byte, multi-section chunks, and error rejection") { sub =>
        var wasm: u8[>..] = [];
        build_simd_misc_wasm(wasm);

        // 1-byte chunking
        var sc = gosling::StreamingCompiler { .. };
        gosling::stream_begin(sc);
        for i in wasm.len {
            let err_f = gosling::stream_feed(sc, wasm[i..i + 1]);
            sub.assert_eq(err_f, gosling::WasmError.Ok, "1-byte feed ok");
        }
        var mod1 = gosling::Module { .. };
        var jit1 = gosling::JitModule { .. };
        defer gosling::jit_free(jit1);
        sub.assert_eq(gosling::stream_finish(sc, mod1, jit1), gosling::WasmError.Ok, "1-byte finish ok");
        sub.assert_eq(jit1.ready, true, "1-byte JIT ready");

        var inst1 = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst1, mod1), gosling::TrapCode.None, "stream inst ok");
        let cm: gosling::Val[1] = [gosling::val_i32(6)];
        let r1, t1 = gosling::jit_call(inst1, mod1, jit1, "cold_mix", cm[..]);
        sub.assert_eq(t1, gosling::TrapCode.None, "stream jit_call ok");
        sub.assert_true(r1.len == 1, "stream jit_call returned value");

        // 3-byte chunking
        gosling::stream_begin(sc);
        var pos: i64 = 0;
        while pos < wasm.len {
            let end = min(pos + 3, wasm.len);
            sub.assert_eq(gosling::stream_feed(sc, wasm[pos..end]), gosling::WasmError.Ok, "3-byte feed ok");
            pos = end;
        }
        var mod3 = gosling::Module { .. };
        var jit3 = gosling::JitModule { .. };
        defer gosling::jit_free(jit3);
        sub.assert_eq(gosling::stream_finish(sc, mod3, jit3), gosling::WasmError.Ok, "3-byte finish ok");

        // Whole-buffer feed
        gosling::stream_begin(sc);
        sub.assert_eq(gosling::stream_feed(sc, wasm[..]), gosling::WasmError.Ok, "whole feed ok");
        var modw = gosling::Module { .. };
        var jitw = gosling::JitModule { .. };
        defer gosling::jit_free(jitw);
        sub.assert_eq(gosling::stream_finish(sc, modw, jitw), gosling::WasmError.Ok, "whole finish ok");

        // Bad magic detected as soon as 8 bytes arrive
        gosling::stream_begin(sc);
        let bad_magic: u8[8] = [0x01, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        sub.assert_eq(gosling::stream_feed(sc, bad_magic[0..4]), gosling::WasmError.Ok, "wait for 8 bytes");
        sub.assert_eq(gosling::stream_feed(sc, bad_magic[4..8]), gosling::WasmError.InvalidMagic, "bad magic");

        // Bad version detected at byte 8
        gosling::stream_begin(sc);
        let bad_ver: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x02, 0x00, 0x00, 0x00];
        sub.assert_eq(gosling::stream_feed(sc, bad_ver[..]), gosling::WasmError.InvalidVersion, "bad version");

        // Out-of-order sections rejected immediately in stream_feed
        gosling::stream_begin(sc);
        let bad_ord: u8[12] = [
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
            5, 0, // memory section (rank 5)
            1, 0, // type section (rank 1) -> out of order
        ];
        sub.assert_eq(gosling::stream_feed(sc, bad_ord[..]), gosling::WasmError.InvalidSectionOrder, "bad order");

        // Truncated EOF rejected at stream_finish
        gosling::stream_begin(sc);
        sub.assert_eq(gosling::stream_feed(sc, wasm[0..wasm.len - 2]), gosling::WasmError.Ok, "trunc feed ok");
        var mod_t = gosling::Module { .. };
        var jit_t = gosling::JitModule { .. };
        sub.assert_eq(gosling::stream_finish(sc, mod_t, jit_t), gosling::WasmError.UnexpectedEof, "trunc eof");

        // Oversized module rejected by max_module_bytes ceiling
        gosling::stream_begin(sc, gosling::SandboxLimits { .. }, 16);
        sub.assert_eq(gosling::stream_feed(sc, wasm[0..17]), gosling::WasmError.MemoryLimitExceeded, "oversized");

        // Forged huge section size rejected immediately before buffering body
        gosling::stream_begin(sc, gosling::SandboxLimits { .. }, 128);
        let huge_sec: u8[11] = [
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
            0, 0x80, 0x02, // custom section claiming 256 bytes > 128 cap
        ];
        sub.assert_eq(gosling::stream_feed(sc, huge_sec[..]), gosling::WasmError.MemoryLimitExceeded, "huge sec");
    }
}

fn main() {
    var runner = lit::new_runner("Gosling x86-64 JIT SIMD & Streaming Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Lowered SIMD Ops Parity", test_simd_jit_all_lowered_ops);
    lit::run_case(runner, "2. Memory, Shuffle, Bitselect & Cold Mix", test_simd_mem_shuffle_bitselect_and_cold_mix);
    lit::run_case(runner, "3. StreamingCompiler Chunked Decoding", test_streaming_compiler);
    let ok = lit::finish(runner);
    assert(ok);
}
