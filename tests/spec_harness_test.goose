// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// Self-contained W3C WebAssembly 1.0/2.0 differential conformance test suite (no vendor/ dependency).
// Verifies canonical/arithmetic NaN rules, IEEE 754-2019 min/max, integer div/rem traps, multi-value
// returns, br_table (>256 targets + nested trampolines), recursive call_indirect, bulk memory
// post-instantiation drop rules, custom section UTF-8, LEB128 boundaries, polymorphic dead code,
// and declared funcref rules across BOTH Interpreter and x86-64 Baseline JIT.
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_sec(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

fn push_wasm_hdr(dst: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    dst.append(hdr[..]);
}

fn is_f32_canonical_nan(bits: u32) -> bool {
    return (bits & 0x7FFFFFFF) == 0x7FC00000;
}

fn is_f32_arithmetic_nan(bits: u32) -> bool {
    return (bits & 0x7FC00000) == 0x7FC00000;
}

fn is_f64_canonical_nan(bits: u64) -> bool {
    return (bits & 0x7FFFFFFFFFFFFFFF) == 0x7FF8000000000000;
}

fn is_f64_arithmetic_nan(bits: u64) -> bool {
    return (bits & 0x7FF8000000000000) == 0x7FF8000000000000;
}

fn assert_parity_call(
    sub:    lit::T&,
    mod:    const gosling::Module&,
    jit:    const gosling::JitModule&,
    inst_i: gosling::Instance&,
    inst_j: gosling::Instance&,
    field:  const u8[:],
    args:   const gosling::Val[:],
    label:  const u8[:],
) -> gosling::Val[..8], gosling::TrapCode {
    let ri, ti = gosling::call(inst_i, mod, field, args);
    let rj, tj = gosling::jit_call(inst_j, mod, jit, field, args);
    sub.assert_eq(ti, tj, label);
    if ti == gosling::TrapCode.None {
        sub.assert_eq(ri.len, rj.len, label);
        for k in ri.len {
            sub.assert_eq(ri[k].bits, rj[k].bits, label);
        }
    }
    return ri, ti;
}

// Builds a Wasm module covering:
//   f0: f64_lt_zero_sel(x)   -> select(-x, x, x < 0.0)   (exercises JIT F64CmpConst)
//   f1: f64_min(a, b)        -> IEEE 754-2019 min (NaN & -0.0 vs +0.0)
//   f2: f32_add(a, b)        -> canonical NaN propagation
//   f3: i32_div_s(a, b)      -> INT32_MIN/-1 traps Overflow, /0 traps Div0
//   f4: i32_rem_s(a, b)      -> INT32_MIN%-1 == 0 without trap
//   f5: brt_const(idx)       -> block (result i32) { i32.const 2; local.get 0; br_table 0 0 }
//   f6: mv_brt(idx)          -> (i32) -> (i32, i32) multi-value nested br_table
//   f7: fac_indirect(n)      -> recursive call_indirect (tests multi-frame JIT FastCallFrame)
//   f8: mem_oob(addr)        -> i32.load offset=4
//   f9: mem_init_0(d, s, n)  -> memory.init 0 on dropped active data segment
//   f10: recurse_inf(n)      -> call stack exhaustion
fn build_core_spec_module(out: u8[>..]&) {
    push_wasm_hdr(out);

    // Types:
    //   0: (f64) -> f64
    //   1: (f64, f64) -> f64
    //   2: (f32, f32) -> f32
    //   3: (i32, i32) -> i32
    //   4: (i32) -> i32
    //   5: (i32) -> (i32, i32)
    //   6: (i64) -> i64
    //   7: (i32, i32, i32) -> ()
    let types: u8[46] = [
        8,
        0x60, 1, 0x7C, 1, 0x7C,
        0x60, 2, 0x7C, 0x7C, 1, 0x7C,
        0x60, 2, 0x7D, 0x7D, 1, 0x7D,
        0x60, 2, 0x7F, 0x7F, 1, 0x7F,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 1, 0x7F, 2, 0x7F, 0x7F,
        0x60, 1, 0x7E, 1, 0x7E,
        0x60, 3, 0x7F, 0x7F, 0x7F, 0,
    ];
    append_sec(out, 1, types[..]);

    let funcs: u8[12] = [11, 0, 1, 2, 3, 3, 4, 5, 6, 4, 7, 4];
    append_sec(out, 3, funcs[..]);

    // Table 0: funcref min=4 max=4 (slot 0 = fac_indirect, slot 1 = f3 (wrong type), slot 2 = uninit)
    let tbl: u8[5] = [1, 0x70, 0x01, 4, 4];
    append_sec(out, 4, tbl[..]);

    // Memory 0: min=1 max=2
    let mem: u8[4] = [1, 0x01, 1, 2];
    append_sec(out, 5, mem[..]);

    // Global 0: immutable i32 = 42
    let globs: u8[6] = [1, 0x7F, 0x00, 0x41, 42, 0x0B];
    append_sec(out, 6, globs[..]);

    // Exports (12: 11 functions + 1 global)
    var exp: u8[>..] = [];
    exp.push(12);
    let names: const u8[:][11] = [
        "f64_lt_zero_sel", "f64_min", "f32_add", "i32_div_s", "i32_rem_s",
        "brt_const", "mv_brt", "fac_indirect", "mem_oob", "mem_init_0", "recurse_inf",
    ];
    for nm, idx in names {
        gosling::encode_u32_leb(nm.len as! u32, exp);
        exp.append(nm);
        exp.push(0x00);
        exp.push(idx as! u8);
    }
    exp.push(4); exp.append("g_42"); exp.push(0x03); exp.push(0);
    append_sec(out, 7, exp[..]);

    // Element section: active flags=4 (Wasm 2.0 exprs) into table 0 at offset 0: [ref.func 7, ref.func 3, ref.null func]
    let elem: u8[15] = [1, 4, 0x41, 0, 0x0B, 3, 0xD2, 7, 0x0B, 0xD2, 3, 0x0B, 0xD0, 0x70, 0x0B];
    append_sec(out, 9, elem[..]);

    // DataCount section: 1 segment
    let dcnt: u8[1] = [1];
    append_sec(out, 12, dcnt[..]);

    // Code section (11 bodies)
    var code: u8[>..] = [];
    code.push(11);

    // f0: f64_lt_zero_sel(x) = select(-x, x, x < 0.0)
    var b0: u8[>..] = [];
    b0.push(0);
    b0.push(0x20); b0.push(0); b0.push(0x9A); // f64.neg
    b0.push(0x20); b0.push(0);
    b0.push(0x20); b0.push(0);
    b0.push(0x44); for _ in 8 { b0.push(0); } // f64.const 0.0
    b0.push(0x63); // f64.lt
    b0.push(0x1B); // select
    b0.push(0x0B);
    gosling::encode_u32_leb(b0.len as! u32, code); code.append(b0[..]);

    // f1: f64_min(a, b)
    let b1: u8[8] = [7, 0, 0x20, 0, 0x20, 1, 0xA4, 0x0B];
    code.append(b1[..]);

    // f2: f32_add(a, b)
    let b2: u8[8] = [7, 0, 0x20, 0, 0x20, 1, 0x92, 0x0B];
    code.append(b2[..]);

    // f3: i32_div_s(a, b)
    let b3: u8[8] = [7, 0, 0x20, 0, 0x20, 1, 0x6D, 0x0B];
    code.append(b3[..]);

    // f4: i32_rem_s(a, b)
    let b4: u8[8] = [7, 0, 0x20, 0, 0x20, 1, 0x6F, 0x0B];
    code.append(b4[..]);

    // f5: brt_const(idx): block (result i32) { i32.const 2; local.get 0; br_table 0 0 }
    let b5: u8[14] = [13, 0, 0x02, 0x7F, 0x41, 2, 0x20, 0, 0x0E, 1, 0, 0, 0x0B, 0x0B];
    code.append(b5[..]);

    // f6: mv_brt(idx) -> (50, 60) via multi-value br_table
    var b6: u8[>..] = [];
    b6.push(0);
    b6.push(0x41); b6.push(50);
    b6.push(0x41); b6.push(60);
    b6.push(0x20); b6.push(0);
    b6.push(0x0E); b6.push(2); b6.push(0); b6.push(0); b6.push(0);
    b6.push(0x0B);
    gosling::encode_u32_leb(b6.len as! u32, code); code.append(b6[..]);

    // f7: fac_indirect(n: i64) -> i64: if n == 0 { 1 } else { n * call_indirect(type=6, tbl=0)(n - 1, 0) }
    var b7: u8[>..] = [];
    b7.push(0);
    b7.push(0x20); b7.push(0); b7.push(0x50); // i64.eqz
    b7.push(0x04); b7.push(0x7E); // if (result i64)
    b7.push(0x42); b7.push(1);
    b7.push(0x05);
    b7.push(0x20); b7.push(0);
    b7.push(0x20); b7.push(0); b7.push(0x42); b7.push(1); b7.push(0x7D); // n - 1
    b7.push(0x41); b7.push(0); // table idx 0 -> fac_indirect
    b7.push(0x11); b7.push(6); b7.push(0); // call_indirect type=6 tbl=0
    b7.push(0x7E); // i64.mul
    b7.push(0x0B); b7.push(0x0B);
    gosling::encode_u32_leb(b7.len as! u32, code); code.append(b7[..]);

    // f8: mem_oob(addr): i32.load align=2 offset=4
    let b8: u8[8] = [7, 0, 0x20, 0, 0x28, 2, 4, 0x0B];
    code.append(b8[..]);

    // f9: mem_init_0(dst, src, len): memory.init 0 0
    let b9: u8[13] = [12, 0, 0x20, 0, 0x20, 1, 0x20, 2, 0xFC, 8, 0, 0, 0x0B];
    code.append(b9[..]);

    // f10: recurse_inf(n): call 10(n + 1)
    let b10: u8[10] = [9, 0, 0x20, 0, 0x41, 1, 0x6A, 0x10, 10, 0x0B];
    code.append(b10[..]);

    append_sec(out, 10, code[..]);

    // Data section: active segment 0 at offset 0 = "ABCD"
    let dsec: u8[10] = [1, 0, 0x41, 0, 0x0B, 4, 65, 66, 67, 68];
    append_sec(out, 11, dsec[..]);
}

fn test_nan_ieee754_and_arith_parity(t: lit::T&) {
    t.run("Canonical/arithmetic NaN, IEEE 754-2019 min/max, F64CmpConst, div/rem, multi-value, call_indirect, bulk drop") { sub =>
        var wasm: u8[>..] = [];
        build_core_spec_module(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "spec module parses");

        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "JIT compiles");

        let limits = gosling::SandboxLimits { max_call_depth: 64, enable_fuel: false, .. };
        var inst_i = gosling::Instance { .. };
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_i, mod, limits), gosling::TrapCode.None, "interp instantiates");
        sub.assert_eq(gosling::instantiate(inst_j, mod, limits), gosling::TrapCode.None, "jit instantiates");

        // 1. F64CmpConst parity (-0.0 vs +0.0 & NaN in select)
        let pos0 = gosling::Val { kind: gosling::ValType.F64, bits: 0x0000000000000000, bits_hi: 0 };
        let neg0 = gosling::Val { kind: gosling::ValType.F64, bits: 0x8000000000000000, bits_hi: 0 };
        let a_p0: gosling::Val[1] = [pos0];
        let a_n0: gosling::Val[1] = [neg0];
        let r_p0, _ = assert_parity_call(sub, mod, jit, inst_i, inst_j, "f64_lt_zero_sel", a_p0[..], "f64 +0.0 parity");
        let r_n0, _ = assert_parity_call(sub, mod, jit, inst_i, inst_j, "f64_lt_zero_sel", a_n0[..], "f64 -0.0 parity");
        sub.assert_eq(r_p0[0].bits, 0x0000000000000000 as u64, "+0.0 preserved");
        sub.assert_eq(r_n0[0].bits, 0x8000000000000000 as u64, "-0.0 preserved");

        // 2. IEEE 754-2019 f64.min (-0.0 vs +0.0, canonical/arithmetic NaN)
        let mm_z: gosling::Val[2] = [pos0, neg0];
        let r_mz, _ = assert_parity_call(sub, mod, jit, inst_i, inst_j, "f64_min", mm_z[..], "f64.min(+0,-0)");
        sub.assert_eq(r_mz[0].bits, 0x8000000000000000 as u64, "min(+0.0, -0.0) == -0.0");
        let qnan64 = gosling::Val { kind: gosling::ValType.F64, bits: 0x7FF8000000000000, bits_hi: 0 };
        let mm_n: gosling::Val[2] = [gosling::val_f64(1.0), qnan64];
        let r_mn, _ = assert_parity_call(sub, mod, jit, inst_i, inst_j, "f64_min", mm_n[..], "f64.min(1, NaN)");
        sub.assert_eq(is_f64_canonical_nan(r_mn[0].bits), true, "f64 canonical NaN");
        sub.assert_eq(is_f64_arithmetic_nan(r_mn[0].bits), true, "f64 arithmetic NaN");

        let snan32 = gosling::Val { kind: gosling::ValType.F32, bits: 0x7FA01234, bits_hi: 0 };
        let add_n: gosling::Val[2] = [snan32, gosling::val_f32(1.0)];
        let r_fn, _ = assert_parity_call(sub, mod, jit, inst_i, inst_j, "f32_add", add_n[..], "f32.add(sNaN, 1)");
        sub.assert_eq(is_f32_arithmetic_nan(r_fn[0].bits as! u32), true, "f32 arithmetic NaN");
        sub.assert_eq(is_f32_canonical_nan(0xFFC00000), true, "negative canonical f32 NaN recognized");

        // 3. Signed div_s vs rem_s(INT32_MIN, -1) & div/0
        let imin_m1: gosling::Val[2] = [gosling::val_i32(-2147483647 - 1), gosling::val_i32(-1)];
        let _, tr_div = assert_parity_call(sub, mod, jit, inst_i, inst_j, "i32_div_s", imin_m1[..], "div_s INT_MIN/-1");
        sub.assert_eq(tr_div, gosling::TrapCode.IntegerOverflow, "div_s(INT_MIN,-1) traps IntegerOverflow");
        let r_rem, tr_rem = assert_parity_call(sub, mod, jit, inst_i, inst_j, "i32_rem_s", imin_m1[..], "rem_s INT_MIN/-1");
        sub.assert_eq(tr_rem, gosling::TrapCode.None, "rem_s(INT_MIN,-1) does not trap");
        sub.assert_eq(gosling::as_i32(r_rem[0]), 0, "rem_s(INT_MIN,-1) == 0");

        let div0: gosling::Val[2] = [gosling::val_i32(7), gosling::val_i32(0)];
        let _, tr_d0 = assert_parity_call(sub, mod, jit, inst_i, inst_j, "i32_rem_s", div0[..], "rem_s by 0");
        sub.assert_eq(tr_d0, gosling::TrapCode.IntegerDivideByZero, "rem_s by 0 traps Div0");

        // 4. br_table default trampoline + multi-value br_table
        for idx in 3 {
            let ab: gosling::Val[1] = [gosling::val_i32(idx as! i32)];
            let rb, tb = assert_parity_call(sub, mod, jit, inst_i, inst_j, "brt_const", ab[..], "brt_const parity");
            sub.assert_eq(tb, gosling::TrapCode.None, "brt_const ok");
            sub.assert_eq(gosling::as_i32(rb[0]), 2, "brt_const returns 2 for all indices incl. default");

            let rmv, tmv = assert_parity_call(sub, mod, jit, inst_i, inst_j, "mv_brt", ab[..], "mv_brt parity");
            sub.assert_eq(tmv, gosling::TrapCode.None, "mv_brt ok");
            sub.assert_eq(rmv.len, 2 as i64, "mv_brt returns 2 values");
            sub.assert_eq(gosling::as_i32(rmv[0]), 50, "mv_brt[0] == 50");
            sub.assert_eq(gosling::as_i32(rmv[1]), 60, "mv_brt[1] == 60");
        }

        // 5. Recursive call_indirect across 6 frames (verifies FastCallFrame 12-byte Goose/JIT layout parity!)
        let afac: gosling::Val[1] = [gosling::val_i64(5)];
        let rfac, tfac = assert_parity_call(sub, mod, jit, inst_i, inst_j, "fac_indirect", afac[..], "fac_indirect(5)");
        sub.assert_eq(tfac, gosling::TrapCode.None, "fac_indirect(5) ok");
        sub.assert_eq(gosling::as_i64(rfac[0]), 120, "fac_indirect(5) == 120");

        // 6. Exported global + memory OOB + post-instantiation dropped active data segment rules
        let gv, ok_g = gosling::get_export_global(inst_i, mod, "g_42");
        sub.assert_eq(ok_g && gosling::as_i32(gv) == 42, true, "exported global == 42");
        let aoob: gosling::Val[1] = [gosling::val_u32(65536)];
        let _, toob = assert_parity_call(sub, mod, jit, inst_i, inst_j, "mem_oob", aoob[..], "mem_oob traps");
        sub.assert_eq(toob, gosling::TrapCode.MemoryOutOfBounds, "OOB load traps");

        // Active segment 0 is dropped after instantiation: len=0, src=0 succeeds; len=1 traps!
        let ok_zero: gosling::Val[3] = [gosling::val_i32(0), gosling::val_i32(0), gosling::val_i32(0)];
        let _, tmi0 = assert_parity_call(sub, mod, jit, inst_i, inst_j, "mem_init_0", ok_zero[..], "dropped mem.init 0,0,0 ok");
        sub.assert_eq(tmi0, gosling::TrapCode.None, "memory.init(0,0,0) on dropped segment succeeds");
        let bad_one: gosling::Val[3] = [gosling::val_i32(0), gosling::val_i32(0), gosling::val_i32(1)];
        let _, tmi1 = assert_parity_call(sub, mod, jit, inst_i, inst_j, "mem_init_0", bad_one[..], "dropped mem.init 0,0,1 traps");
        sub.assert_eq(tmi1, gosling::TrapCode.MemoryOutOfBounds, "memory.init(0,0,1) on dropped segment traps");

        // 7. Call stack exhaustion parity
        let aexh: gosling::Val[1] = [gosling::val_i32(0)];
        let _, texh = assert_parity_call(sub, mod, jit, inst_i, inst_j, "recurse_inf", aexh[..], "call stack exhaustion");
        sub.assert_eq(texh, gosling::TrapCode.CallStackExhausted, "infinite recursion traps CallStackExhausted");
    };
}

fn test_decoder_validator_and_polymorphism_edges(t: lit::T&) {
    t.run("Custom section UTF-8, overlong LEB128, DataCount, >256B exports, polymorphic dead code, ref.func") { sub =>
        var mod = gosling::Module { .. };

        // 1. Custom section with valid UTF-8 name + arbitrary garbage payload succeeds
        var c_ok: u8[>..] = [];
        push_wasm_hdr(c_ok);
        let c_pay: u8[7] = [3, 0x61, 0x62, 0x63, 0xFF, 0xFE, 0xFD];
        append_sec(c_ok, 0, c_pay[..]);
        sub.assert_eq(gosling::parse_module(mod, c_ok[..]), gosling::WasmError.Ok, "valid custom section payload ignored");

        // 2. Custom section with invalid UTF-8 name or empty body rejected
        var c_bad_utf8: u8[>..] = [];
        push_wasm_hdr(c_bad_utf8);
        let bad_n: u8[3] = [2, 0xFF, 0xFE];
        append_sec(c_bad_utf8, 0, bad_n[..]);
        sub.assert_eq(gosling::parse_module(mod, c_bad_utf8[..]), gosling::WasmError.InvalidUtf8, "invalid UTF-8 custom name rejected");

        var c_empty: u8[>..] = [];
        push_wasm_hdr(c_empty);
        c_empty.push(0x00); c_empty.push(0x00);
        sub.assert_eq(gosling::parse_module(mod, c_empty[..]), gosling::WasmError.UnexpectedEof, "empty custom section rejected");

        // 3. Overlong valid LEB128 (0x80 0x00 = 0) accepted; 6-byte overlong rejected
        var leb_ok: u8[>..] = [];
        push_wasm_hdr(leb_ok);
        let sec_ok: u8[2] = [0x80, 0x00]; // 0 types in 2-byte overlong LEB128
        append_sec(leb_ok, 1, sec_ok[..]);
        sub.assert_eq(gosling::parse_module(mod, leb_ok[..]), gosling::WasmError.Ok, "overlong 2-byte LEB128 accepted");

        var leb_bad: u8[>..] = [];
        push_wasm_hdr(leb_bad);
        let sec_bad: u8[6] = [0x80, 0x80, 0x80, 0x80, 0x80, 0x00];
        append_sec(leb_bad, 1, sec_bad[..]);
        sub.assert_eq(gosling::parse_module(mod, leb_bad[..]), gosling::WasmError.InvalidLeb128, "6-byte u32 LEB128 rejected");

        // 4. Missing DataCount when data.drop is used MUST fail validation
        var no_dc: u8[>..] = [];
        push_wasm_hdr(no_dc);
        let ty0: u8[4] = [1, 0x60, 0, 0];
        let fn0: u8[2] = [1, 0];
        let cd0: u8[7] = [1, 5, 0, 0xFC, 9, 0, 0x0B]; // data.drop 0
        let ds0: u8[3] = [1, 1, 0]; // 1 passive empty data segment
        append_sec(no_dc, 1, ty0[..]);
        append_sec(no_dc, 3, fn0[..]);
        append_sec(no_dc, 10, cd0[..]);
        append_sec(no_dc, 11, ds0[..]);
        sub.assert_eq(gosling::parse_module(mod, no_dc[..]), gosling::WasmError.ValidationFailed, "data.drop without DataCount rejected");

        // 5. Polymorphic dead code: nested block inside unreachable rejects empty-stack i32.eqz (unreached-invalid)
        var dead_bad: u8[>..] = [];
        push_wasm_hdr(dead_bad);
        append_sec(dead_bad, 1, ty0[..]);
        append_sec(dead_bad, 3, fn0[..]);
        // unreachable; block () { nop; i32.eqz; drop }; end
        let cd_bad: u8[11] = [1, 9, 0, 0x00, 0x02, 0x40, 0x01, 0x45, 0x1A, 0x0B, 0x0B];
        append_sec(dead_bad, 10, cd_bad[..]);
        sub.assert_eq(gosling::parse_module(mod, dead_bad[..]), gosling::WasmError.TypeValidationFailed, "nested block in unreachable checks own stack");

        // 6. Wasm 2.0 polymorphic br_table meet-bottom validates (unreached-valid)
        var meet_ok: u8[>..] = [];
        push_wasm_hdr(meet_ok);
        append_sec(meet_ok, 1, ty0[..]);
        append_sec(meet_ok, 3, fn0[..]);
        // block (f64) { block (f32) { unreachable; i32.const 1; br_table 0 1 1 }; drop; f64.const 0 }; drop; end
        let cd_m2: u8[29] = [
            1, 27, 0,
            0x02, 0x7C, 0x02, 0x7D, 0x00, 0x41, 1, 0x0E, 2, 0, 1, 1, 0x0B,
            0x1A, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x0B, 0x1A, 0x0B,
        ];
        append_sec(meet_ok, 10, cd_m2[..]);
        sub.assert_eq(gosling::parse_module(mod, meet_ok[..]), gosling::WasmError.Ok, "polymorphic br_table meet-bottom validates");

        // 7. Undeclared ref.func rejected; long >256B export name accepted; large br_table (>256 targets) accepted
        var undef_rf: u8[>..] = [];
        push_wasm_hdr(undef_rf);
        append_sec(undef_rf, 1, ty0[..]);
        append_sec(undef_rf, 3, fn0[..]);
        let cd_rf: u8[7] = [1, 5, 0, 0xD2, 0, 0x1A, 0x0B];
        append_sec(undef_rf, 10, cd_rf[..]);
        sub.assert_eq(gosling::parse_module(mod, undef_rf[..]), gosling::WasmError.ValidationFailed, "undeclared ref.func rejected");

        var long_exp_mod: u8[>..] = [];
        push_wasm_hdr(long_exp_mod);
        append_sec(long_exp_mod, 1, ty0[..]);
        append_sec(long_exp_mod, 3, fn0[..]);
        var esec: u8[>..] = [];
        esec.push(1);
        gosling::encode_u32_leb(300, esec);
        for _ in 300 { esec.push('a'); }
        esec.push(0x00); esec.push(0);
        append_sec(long_exp_mod, 7, esec[..]);
        var big_brt: u8[>..] = [];
        big_brt.push(1);
        var bbody: u8[>..] = [];
        bbody.push(0);
        bbody.push(0x41); bbody.push(0);
        bbody.push(0x0E); gosling::encode_u32_leb(300, bbody);
        for _ in 301 { bbody.push(0); }
        bbody.push(0x0B);
        gosling::encode_u32_leb(bbody.len as! u32, big_brt);
        big_brt.append(bbody[..]);
        append_sec(long_exp_mod, 10, big_brt[..]);
        sub.assert_eq(gosling::parse_module(mod, long_exp_mod[..]), gosling::WasmError.Ok, "300B export name + 300-target br_table parse ok");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling W3C Spec Harness & Conformance Edge Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. NaN, IEEE-754, Div/Rem, Multi-Value, br_table, call_indirect, Bulk Parity", test_nan_ieee754_and_arith_parity);
    lit::run_case(runner, "2. Decoder, Validator, Custom UTF-8, LEB128, DataCount, Polymorphism Edges", test_decoder_validator_and_polymorphism_edges);
    let ok = lit::finish(runner);
    assert(ok);
}
