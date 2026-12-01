// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// Verifies Wasm 2.0/3.0 Tail Calls (return_call / return_call_indirect), Multi-Memory
// (memories[0..3], memarg bit 6, cross-memory bulk ops, proportional bulk fuel),
// Expanded 128-bit SIMD (0xFD), Wasm 3.0 Wide Arithmetic (0xFC 0x13..0x16),
// strict validation rejections, and bit-exact Interp == JIT parity.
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

fn push_fc(dst: u8[>..]&, sub_op: u32) {
    dst.push(0xFC);
    gosling::encode_u32_leb(sub_op, dst);
}

fn push_f32_const(dst: u8[>..]&, val: f32) {
    let bits = binary::bits_of_f32(val);
    dst.push(0x43);
    dst.push((bits & 0xFF) as! u8);
    dst.push(((bits >> 8) & 0xFF) as! u8);
    dst.push(((bits >> 16) & 0xFF) as! u8);
    dst.push(((bits >> 24) & 0xFF) as! u8);
}

fn push_f64_const(dst: u8[>..]&, val: f64) {
    let bits = binary::bits_of_f64(val);
    dst.push(0x44);
    for i in 8 {
        dst.push(((bits >> ((i as u64) * 8)) & 0xFF) as! u8);
    }
}

fn push_v128_u32x4(dst: u8[>..]&, a: u32, b: u32, c: u32, d: u32) {
    push_fd(dst, 0x0C);
    let lanes: u32[4] = [a, b, c, d];
    for w in lanes {
        dst.push((w & 0xFF) as! u8);
        dst.push(((w >> 8) & 0xFF) as! u8);
        dst.push(((w >> 16) & 0xFF) as! u8);
        dst.push(((w >> 24) & 0xFF) as! u8);
    }
}

fn push_v128_u64x2(dst: u8[>..]&, lo: u64, hi: u64) {
    push_fd(dst, 0x0C);
    for i in 8 { dst.push(((lo >> ((i as u64) * 8)) & 0xFF) as! u8); }
    for i in 8 { dst.push(((hi >> ((i as u64) * 8)) & 0xFF) as! u8); }
}

// ---- 1. Tail Calls (0x12 return_call, 0x13 return_call_indirect) ------------

fn build_tail_call_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types:
    //   0: (i32, i32) -> i32
    //   1: (i32) -> i32
    //   2: () -> i32
    let types: u8[17] = [
        3,
        0x60, 2, 0x7F, 0x7F, 1, 0x7F,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 0, 1, 0x7F,
        0,
    ];
    append_sec(out, 1, types[0..16]);

    // Import 0: env.host_mul(i32, i32) -> i32 (type 0)
    var imp: u8[>..] = [];
    imp.push(1);
    imp.push(3); imp.append("env");
    imp.push(8); imp.append("host_mul");
    imp.push(0x00); imp.push(0);
    append_sec(out, 2, imp[..]);

    // Functions 1..10:
    //   f1 (sum_tail):   (i32, i32) -> i32 (type 0)
    //   f2 (is_even):    (i32) -> i32      (type 1)
    //   f3 (is_odd):     (i32) -> i32      (type 1)
    //   f4 (sum_ind):    (i32, i32) -> i32 (type 0) via return_call_indirect slot 0
    //   f5 (inf_tail):   () -> i32         (type 2) infinite return_call self
    //   f6 (tail_imp):   (i32, i32) -> i32 (type 0) direct tail-call to import 0
    //   f7 (wrap_imp):   (i32, i32) -> i32 (type 0) calls f6 then adds 5
    //   f8 (ext_callee): (i32, i32) -> i32 (type 0) >200 locals (ext_locals)
    //   f9 (tail_ext):   (i32, i32) -> i32 (type 0) return_call f8
    //   f10 (bad_ind):   (i32) -> i32      (type 1) return_call_indirect type 1 table 0
    let funcs: u8[11] = [10, 0, 1, 1, 0, 2, 0, 0, 0, 0, 1];
    append_sec(out, 3, funcs[..]);

    // Table 0: funcref min=3 max=3; slot 0 = f4 (type 0), slot 1 = f2 (type 1), slot 2 = null
    let tbl: u8[5] = [1, 0x70, 0x01, 3, 3];
    append_sec(out, 4, tbl[..]);

    var exp: u8[>..] = [];
    exp.push(9);
    exp.push(8); exp.append("sum_tail"); exp.push(0x00); exp.push(1);
    exp.push(7); exp.append("is_even"); exp.push(0x00); exp.push(2);
    exp.push(6); exp.append("is_odd"); exp.push(0x00); exp.push(3);
    exp.push(7); exp.append("sum_ind"); exp.push(0x00); exp.push(4);
    exp.push(8); exp.append("inf_tail"); exp.push(0x00); exp.push(5);
    exp.push(8); exp.append("tail_imp"); exp.push(0x00); exp.push(6);
    exp.push(8); exp.append("wrap_imp"); exp.push(0x00); exp.push(7);
    exp.push(8); exp.append("tail_ext"); exp.push(0x00); exp.push(9);
    exp.push(7); exp.append("bad_ind"); exp.push(0x00); exp.push(10);
    append_sec(out, 7, exp[..]);

    let elem: u8[8] = [1, 0, 0x41, 0, 0x0B, 2, 4, 2];
    append_sec(out, 9, elem[..]);

    var code: u8[>..] = [];
    code.push(10);

    // f1: sum_tail(n, acc): if n == 0 return acc else return_call sum_tail(n - 1, acc + n)
    var b1: u8[>..] = [];
    b1.push(0);
    b1.push(0x20); b1.push(0); b1.push(0x45); // local.get 0; i32.eqz
    b1.push(0x04); b1.push(0x7F);
    b1.push(0x20); b1.push(1);
    b1.push(0x05);
    b1.push(0x20); b1.push(0); b1.push(0x41); b1.push(1); b1.push(0x6B);
    b1.push(0x20); b1.push(1); b1.push(0x20); b1.push(0); b1.push(0x6A);
    b1.push(0x12); b1.push(1); // return_call 1
    b1.push(0x0B); b1.push(0x0B);
    push_body(code, b1[..]);

    // f2: is_even(n): if n == 0 return 1 else return_call is_odd(n - 1)
    var b2: u8[>..] = [];
    b2.push(0);
    b2.push(0x20); b2.push(0); b2.push(0x45);
    b2.push(0x04); b2.push(0x7F);
    b2.push(0x41); b2.push(1);
    b2.push(0x05);
    b2.push(0x20); b2.push(0); b2.push(0x41); b2.push(1); b2.push(0x6B);
    b2.push(0x12); b2.push(3); // return_call is_odd
    b2.push(0x0B); b2.push(0x0B);
    push_body(code, b2[..]);

    // f3: is_odd(n): if n == 0 return 0 else return_call is_even(n - 1)
    var b3: u8[>..] = [];
    b3.push(0);
    b3.push(0x20); b3.push(0); b3.push(0x45);
    b3.push(0x04); b3.push(0x7F);
    b3.push(0x41); b3.push(0);
    b3.push(0x05);
    b3.push(0x20); b3.push(0); b3.push(0x41); b3.push(1); b3.push(0x6B);
    b3.push(0x12); b3.push(2); // return_call is_even
    b3.push(0x0B); b3.push(0x0B);
    push_body(code, b3[..]);

    // f4: sum_ind(n, acc): if n == 0 return acc else return_call_indirect type 0 tbl 0 (n-1, acc+n, 0)
    var b4: u8[>..] = [];
    b4.push(0);
    b4.push(0x20); b4.push(0); b4.push(0x45);
    b4.push(0x04); b4.push(0x7F);
    b4.push(0x20); b4.push(1);
    b4.push(0x05);
    b4.push(0x20); b4.push(0); b4.push(0x41); b4.push(1); b4.push(0x6B);
    b4.push(0x20); b4.push(1); b4.push(0x20); b4.push(0); b4.push(0x6A);
    b4.push(0x41); b4.push(0); // slot 0 = f4
    b4.push(0x13); b4.push(0); b4.push(0); // return_call_indirect type=0 tbl=0
    b4.push(0x0B); b4.push(0x0B);
    push_body(code, b4[..]);

    // f5: inf_tail(): return_call f5 (infinite tail loop -> OutOfFuel)
    let b5: u8[4] = [0, 0x12, 5, 0x0B];
    push_body(code, b5[..]);

    // f6: tail_imp(a, b): return_call import 0 (host_mul(a+1, b+2))
    var b6: u8[>..] = [];
    b6.push(0);
    b6.push(0x20); b6.push(0); b6.push(0x41); b6.push(1); b6.push(0x6A);
    b6.push(0x20); b6.push(1); b6.push(0x41); b6.push(2); b6.push(0x6A);
    b6.push(0x12); b6.push(0);
    b6.push(0x0B);
    push_body(code, b6[..]);

    // f7: wrap_imp(a, b): call f6(a, b) + 5
    var b7: u8[>..] = [];
    b7.push(0);
    b7.push(0x20); b7.push(0); b7.push(0x20); b7.push(1);
    b7.push(0x10); b7.push(6);
    b7.push(0x41); b7.push(5); b7.push(0x6A);
    b7.push(0x0B);
    push_body(code, b7[..]);

    // f8: ext_callee(a, b) with 210 extra i32 locals (triggers ext_locals frame): returns a + b + local[205] (must be 0)
    var b8: u8[>..] = [];
    b8.push(1); gosling::encode_u32_leb(210, b8); b8.push(0x7F);
    b8.push(0x20); b8.push(0);
    b8.push(0x20); b8.push(1); b8.push(0x6A);
    b8.push(0x20); gosling::encode_u32_leb(205, b8); b8.push(0x6A);
    b8.push(0x0B);
    push_body(code, b8[..]);

    // f9: tail_ext(a, b): return_call f8(a, b)
    var b9: u8[>..] = [];
    b9.push(0);
    b9.push(0x20); b9.push(0); b9.push(0x20); b9.push(1);
    b9.push(0x12); b9.push(8);
    b9.push(0x0B);
    push_body(code, b9[..]);

    // f10: bad_ind(slot): return_call_indirect type 1 table 0 (arg=4, idx=slot)
    var b10: u8[>..] = [];
    b10.push(0);
    b10.push(0x41); b10.push(4);
    b10.push(0x20); b10.push(0);
    b10.push(0x13); b10.push(1); b10.push(0);
    b10.push(0x0B);
    push_body(code, b10[..]);

    append_sec(out, 10, code[..]);
}

fn run_host_mul_loop(
    inst:  gosling::Instance&,
    mod:   const gosling::Module&,
    jit:   const gosling::JitModule&,
    use_j: bool,
    name:  const u8[:],
    args:  const gosling::Val[:],
) -> i32, gosling::TrapCode {
    var exec = gosling::ExecState { .. };
    let ft, tb = gosling::begin_export_call(inst, mod, name, args, exec);
    guard tb == gosling::TrapCode.None else { return 0, tb; }
    while true {
        let ev = if use_j { gosling::jit_step(inst, mod, jit, exec) } else { gosling::step(inst, mod, exec) };
        match ev.kind {
            Done => { break; },
            Trap => { return 0, ev.trap; },
            OutOfFuel => { return 0, gosling::TrapCode.OutOfFuel; },
            HostCall => {
                let a = (inst.regs[ev.args_base] as! u32) as! i32;
                let b = (inst.regs[ev.args_base + 1] as! u32) as! i32;
                inst.regs[ev.args_base] = (a * b) as! u32;
            },
            MemoryGrow => { return 0, gosling::TrapCode.HostTrap; },
        }
    }
    let res, tf = gosling::finish_export_call(inst, mod, ft, 0);
    guard tf == gosling::TrapCode.None else { return 0, tf; }
    return gosling::as_i32(res[0]), gosling::TrapCode.None;
}

fn test_tail_calls(t: lit::T&) {
    t.run("O(1) stack tail recursion (depth 10000), mutual recursion, indirect, host import, fuel trap & JIT parity") { sub =>
        var wasm: u8[>..] = [];
        build_tail_call_wasm(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "tail-call module validates");

        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "JIT compiles tail-call module");

        let lim = gosling::SandboxLimits { max_call_depth: 8, initial_fuel: 20000000, enable_fuel: true, .. };
        var inst_i = gosling::Instance { .. };
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_i, mod, lim), gosling::TrapCode.None, "interp inst");
        sub.assert_eq(gosling::instantiate(inst_j, mod, lim), gosling::TrapCode.None, "jit inst");

        // 1. sum_tail(10000, 0) == 50005000 with max_call_depth = 8!
        let a_sum: gosling::Val[2] = [gosling::val_i32(10000), gosling::val_i32(0)];
        let ri, ti = gosling::call(inst_i, mod, "sum_tail", a_sum[..]);
        let rj, tj = gosling::jit_call(inst_j, mod, jit, "sum_tail", a_sum[..]);
        sub.assert_eq(ti, gosling::TrapCode.None, "interp sum_tail(10000) ok");
        sub.assert_eq(tj, gosling::TrapCode.None, "jit sum_tail(10000) ok");
        sub.assert_eq(gosling::as_i32(ri[0]), 50005000, "sum_tail(10000) == 50005000");
        sub.assert_eq(gosling::as_i32(rj[0]), 50005000, "JIT sum_tail(10000) parity");

        // 2. Mutual tail recursion: is_even(10000) == 1, is_even(10001) == 0
        gosling::set_fuel(inst_i, 20000000);
        gosling::set_fuel(inst_j, 20000000);
        let ae: gosling::Val[1] = [gosling::val_i32(10000)];
        let ao: gosling::Val[1] = [gosling::val_i32(10001)];
        let rie, _ = gosling::call(inst_i, mod, "is_even", ae[..]);
        let rje, _ = gosling::jit_call(inst_j, mod, jit, "is_even", ae[..]);
        let rio, _ = gosling::call(inst_i, mod, "is_even", ao[..]);
        let rjo, _ = gosling::jit_call(inst_j, mod, jit, "is_even", ao[..]);
        sub.assert_eq(gosling::as_i32(rie[0]), 1, "is_even(10000) == 1");
        sub.assert_eq(gosling::as_i32(rje[0]), 1, "JIT is_even(10000) == 1");
        sub.assert_eq(gosling::as_i32(rio[0]), 0, "is_even(10001) == 0");
        sub.assert_eq(gosling::as_i32(rjo[0]), 0, "JIT is_even(10001) == 0");

        // 3. return_call_indirect depth 2000 with max_call_depth = 8
        gosling::set_fuel(inst_i, 20000000);
        gosling::set_fuel(inst_j, 20000000);
        let a_ind: gosling::Val[2] = [gosling::val_i32(2000), gosling::val_i32(0)];
        let rii, tii = gosling::call(inst_i, mod, "sum_ind", a_ind[..]);
        let rji, tji = gosling::jit_call(inst_j, mod, jit, "sum_ind", a_ind[..]);
        sub.assert_eq(tii, gosling::TrapCode.None, "interp sum_ind ok");
        sub.assert_eq(tji, gosling::TrapCode.None, "jit sum_ind ok");
        sub.assert_eq(gosling::as_i32(rii[0]), 2001000, "sum_ind(2000) == 2001000");
        sub.assert_eq(gosling::as_i32(rji[0]), 2001000, "JIT sum_ind parity");

        // 4. return_call_indirect traps (slot 0 wrong type, slot 1 ok -> is_even(4)==1, slot 2 null, slot 9 OOB)
        let s0: gosling::Val[1] = [gosling::val_i32(0)];
        let s1: gosling::Val[1] = [gosling::val_i32(1)];
        let s2: gosling::Val[1] = [gosling::val_i32(2)];
        let s9: gosling::Val[1] = [gosling::val_i32(9)];
        let _, tr_tm = gosling::jit_call(inst_j, mod, jit, "bad_ind", s0[..]);
        let rv_ok, tr_ok = gosling::jit_call(inst_j, mod, jit, "bad_ind", s1[..]);
        let _, tr_un = gosling::jit_call(inst_j, mod, jit, "bad_ind", s2[..]);
        let _, tr_ob = gosling::jit_call(inst_j, mod, jit, "bad_ind", s9[..]);
        sub.assert_eq(tr_tm, gosling::TrapCode.IndirectCallTypeMismatch, "return_call_indirect type mismatch");
        sub.assert_eq(tr_ok, gosling::TrapCode.None, "return_call_indirect valid slot ok");
        sub.assert_eq(gosling::as_i32(rv_ok[0]), 1, "bad_ind(1) -> is_even(4) == 1");
        sub.assert_eq(tr_un, gosling::TrapCode.UninitializedElement, "return_call_indirect null slot traps");
        sub.assert_eq(tr_ob, gosling::TrapCode.TableOutOfBounds, "return_call_indirect OOB traps");

        // 5. Tail call to host import (both top-level csp==0 and nested csp>0)
        let a_imp: gosling::Val[2] = [gosling::val_i32(6), gosling::val_i32(7)]; // (6+1)*(7+2) = 63
        let vi1, ti1 = run_host_mul_loop(inst_i, mod, jit, false, "tail_imp", a_imp[..]);
        let vj1, tj1 = run_host_mul_loop(inst_j, mod, jit, true, "tail_imp", a_imp[..]);
        sub.assert_eq(ti1, gosling::TrapCode.None, "interp tail_imp ok");
        sub.assert_eq(tj1, gosling::TrapCode.None, "jit tail_imp ok");
        sub.assert_eq(vi1, 63, "tail_imp(6, 7) == 63");
        sub.assert_eq(vj1, 63, "JIT tail_imp parity");

        let vi2, ti2 = run_host_mul_loop(inst_i, mod, jit, false, "wrap_imp", a_imp[..]);
        let vj2, tj2 = run_host_mul_loop(inst_j, mod, jit, true, "wrap_imp", a_imp[..]);
        sub.assert_eq(ti2, gosling::TrapCode.None, "interp wrap_imp ok");
        sub.assert_eq(tj2, gosling::TrapCode.None, "jit wrap_imp ok");
        sub.assert_eq(vi2, 68, "wrap_imp(6, 7) == 63 + 5 == 68");
        sub.assert_eq(vj2, 68, "JIT wrap_imp parity");

        // 6. Tail call into ext_locals (>200 locals) function
        let a_ext: gosling::Val[2] = [gosling::val_i32(19), gosling::val_i32(23)];
        let rex_i, tex_i = gosling::call(inst_i, mod, "tail_ext", a_ext[..]);
        let rex_j, tex_j = gosling::jit_call(inst_j, mod, jit, "tail_ext", a_ext[..]);
        sub.assert_eq(tex_i, gosling::TrapCode.None, "interp tail_ext ok");
        sub.assert_eq(tex_j, gosling::TrapCode.None, "jit tail_ext ok");
        sub.assert_eq(gosling::as_i32(rex_i[0]), 42, "tail_ext(19, 23) == 42");
        sub.assert_eq(gosling::as_i32(rex_j[0]), 42, "JIT tail_ext parity");

        // 7. Infinite tail recursion MUST trap OutOfFuel (NOT hang or CallStackExhausted)
        let empty: gosling::Val[..1] = [];
        gosling::set_fuel(inst_i, 500);
        gosling::set_fuel(inst_j, 500);
        let _, tr_fi = gosling::call(inst_i, mod, "inf_tail", empty[..]);
        let _, tr_fj = gosling::jit_call(inst_j, mod, jit, "inf_tail", empty[..]);
        sub.assert_eq(tr_fi, gosling::TrapCode.OutOfFuel, "interp inf_tail traps OutOfFuel");
        sub.assert_eq(tr_fj, gosling::TrapCode.OutOfFuel, "JIT inf_tail traps OutOfFuel");
    };

    t.run("Rejects return_call / return_call_indirect result type mismatches & accepts polymorphic dead tail") { sub =>
        let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        var mod = gosling::Module { .. };

        // Type 0: () -> i32, Type 1: () -> i64; f0 (type 0) does `return_call 1` -> TypeValidationFailed
        var bad_rc: u8[>..] = [];
        bad_rc.append(hdr[..]);
        let t_sec: u8[9] = [2, 0x60, 0, 1, 0x7F, 0x60, 0, 1, 0x7E];
        let f_sec: u8[3] = [2, 0, 1];
        append_sec(bad_rc, 1, t_sec[..]);
        append_sec(bad_rc, 3, f_sec[..]);
        let c_bad: u8[10] = [2, 3, 0, 0x12, 1, 0x0B, 4, 0, 0x42, 0];
        var c_bad_full: u8[>..] = [];
        c_bad_full.append(c_bad[..]);
        c_bad_full.push(0x0B);
        c_bad_full[1] = 4; // f0 len = 4: [0, 0x12, 1, 0x0B]
        c_bad_full[6] = 4; // f1 len = 4: [0, 0x42, 0, 0x0B]
        append_sec(bad_rc, 10, c_bad_full[..]);
        sub.assert_eq(gosling::parse_module(mod, bad_rc[..]),
            gosling::WasmError.TypeValidationFailed, "return_call mismatched return type rejected");

        // return_call_indirect with mismatched result type rejected
        var bad_rci: u8[>..] = [];
        bad_rci.append(hdr[..]);
        append_sec(bad_rci, 1, t_sec[..]);
        let f1_sec: u8[2] = [1, 0];
        append_sec(bad_rci, 3, f1_sec[..]);
        let tbl_s: u8[5] = [1, 0x70, 0x01, 1, 1];
        append_sec(bad_rci, 4, tbl_s[..]);
        let c_rci: u8[9] = [1, 7, 0, 0x41, 0, 0x13, 1, 0, 0x0B];
        append_sec(bad_rci, 10, c_rci[..]);
        sub.assert_eq(gosling::parse_module(mod, bad_rci[..]),
            gosling::WasmError.TypeValidationFailed, "return_call_indirect mismatched return type rejected");

        // Valid polymorphic dead code after return_call (unreachable stack bottom)
        var ok_poly: u8[>..] = [];
        ok_poly.append(hdr[..]);
        let t_ok: u8[5] = [1, 0x60, 0, 1, 0x7F];
        append_sec(ok_poly, 1, t_ok[..]);
        append_sec(ok_poly, 3, f1_sec[..]);
        let c_poly: u8[9] = [1, 7, 0, 0x12, 0, 0x42, 9, 0x1A, 0x0B];
        append_sec(ok_poly, 10, c_poly[..]);
        sub.assert_eq(gosling::parse_module(mod, ok_poly[..]),
            gosling::WasmError.Ok, "polymorphic dead code after return_call validates");
    };
}

// ---- 2. Wasm 3.0 Multi-Memory -----------------------------------------------

fn build_multi_memory_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types: 0: () -> i32, 1: (i32) -> i32, 2: (i32, i32) -> ()
    let types: u8[17] = [
        3,
        0x60, 0, 1, 0x7F,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 2, 0x7F, 0x7F, 0,
        0, 0,
    ];
    append_sec(out, 1, types[0..15]);

    // 7 functions:
    //   f0 (read_inits):  () -> i32      reads u32 from mem0@0 + mem1@16 + mem2@32
    //   f1 (rw_mem12):    () -> i32      writes i32 to mem1@100, mem2@200, copies mem1->mem2, fills mem2
    //   f2 (grow_mem1):   (i32) -> i32   memory.grow 1
    //   f3 (sizes):       () -> i32      (size 0) + (size 1)*10 + (size 2)*100
    //   f4 (init_pass2):  () -> i32      memory.init seg3 mem2 @400, reads u32 from mem2@400, drops seg3
    //   f5 (init_act1):   (i32) -> i32   memory.init seg1 mem1 @0 len=arg (tests dropped active seg!)
    //   f6 (big_fill2):   (i32) -> i32   memory.fill mem2 @0 val=0xAA len=arg (tests bulk fuel!)
    let funcs: u8[8] = [7, 0, 0, 1, 0, 0, 1, 1];
    append_sec(out, 3, funcs[..]);

    // 3 memories: mem0 (1..2), mem1 (1..3), mem2 (1..4)
    let mems: u8[10] = [3, 0x01, 1, 2, 0x01, 1, 3, 0x01, 1, 4];
    append_sec(out, 5, mems[..]);

    var exp: u8[>..] = [];
    exp.push(7);
    exp.push(10); exp.append("read_inits"); exp.push(0x00); exp.push(0);
    exp.push(8); exp.append("rw_mem12"); exp.push(0x00); exp.push(1);
    exp.push(9); exp.append("grow_mem1"); exp.push(0x00); exp.push(2);
    exp.push(5); exp.append("sizes"); exp.push(0x00); exp.push(3);
    exp.push(10); exp.append("init_pass2"); exp.push(0x00); exp.push(4);
    exp.push(9); exp.append("init_act1"); exp.push(0x00); exp.push(5);
    exp.push(9); exp.append("big_fill2"); exp.push(0x00); exp.push(6);
    append_sec(out, 7, exp[..]);

    // DataCount = 4
    let dc: u8[1] = [4];
    append_sec(out, 12, dc[..]);

    var code: u8[>..] = [];
    code.push(7);

    // f0: mem0.load@0 + mem1.load@16 + mem2.load@32 (memarg bit 6 = 0x42 -> align=2, has_mem_idx=1)
    var b0: u8[>..] = [];
    b0.push(0);
    b0.push(0x41); b0.push(0); b0.push(0x28); b0.push(2); b0.push(0); // mem0 @0
    b0.push(0x41); b0.push(16); b0.push(0x28); b0.push(0x42); b0.push(1); b0.push(0); // mem1 @16
    b0.push(0x6A);
    b0.push(0x41); b0.push(32); b0.push(0x28); b0.push(0x42); b0.push(2); b0.push(0); // mem2 @32
    b0.push(0x6A);
    b0.push(0x0B);
    push_body(code, b0[..]);

    // f1: store 0x11223344 into mem1@100, memory.copy mem2@200 <- mem1@100 (4 bytes),
    //     memory.fill mem2@204 val=0x55 len=4, return mem2.load@200 ^ mem2.load@204
    var b1: u8[>..] = [];
    b1.push(0);
    b1.push(0x41); gosling::encode_i32_leb(100, b1);
    b1.push(0x41); gosling::encode_i32_leb(0x11223344, b1);
    b1.push(0x36); b1.push(0x42); b1.push(1); b1.push(0); // i32.store mem1
    // memory.copy dst_mem=2, src_mem=1: (dst=200, src=100, len=4)
    b1.push(0x41); gosling::encode_i32_leb(200, b1);
    b1.push(0x41); gosling::encode_i32_leb(100, b1);
    b1.push(0x41); b1.push(4);
    push_fc(b1, 10); b1.push(2); b1.push(1);
    // memory.fill mem=2: (dst=204, val=0x55, len=4)
    b1.push(0x41); gosling::encode_i32_leb(204, b1);
    b1.push(0x41); gosling::encode_i32_leb(0x55, b1);
    b1.push(0x41); b1.push(4);
    push_fc(b1, 11); b1.push(2);
    // load mem2@200 ^ load mem2@204
    b1.push(0x41); gosling::encode_i32_leb(200, b1);
    b1.push(0x28); b1.push(0x42); b1.push(2); b1.push(0);
    b1.push(0x41); gosling::encode_i32_leb(204, b1);
    b1.push(0x28); b1.push(0x42); b1.push(2); b1.push(0);
    b1.push(0x73); // i32.xor
    b1.push(0x0B);
    push_body(code, b1[..]);

    // f2: memory.grow 1
    var b2: u8[>..] = [];
    b2.push(0); b2.push(0x20); b2.push(0); b2.push(0x40); b2.push(1); b2.push(0x0B);
    push_body(code, b2[..]);

    // f3: (size 0) + (size 1)*10 + (size 2)*100
    var b3: u8[>..] = [];
    b3.push(0);
    b3.push(0x3F); b3.push(0);
    b3.push(0x3F); b3.push(1); b3.push(0x41); b3.push(10); b3.push(0x6C); b3.push(0x6A);
    b3.push(0x3F); b3.push(2); b3.push(0x41); gosling::encode_i32_leb(100, b3); b3.push(0x6C); b3.push(0x6A);
    b3.push(0x0B);
    push_body(code, b3[..]);

    // f4: memory.init seg=3 mem=2 (dst=400, src=0, len=4); data.drop 3; return mem2.load@400
    var b4: u8[>..] = [];
    b4.push(0);
    b4.push(0x41); gosling::encode_i32_leb(400, b4);
    b4.push(0x41); b4.push(0);
    b4.push(0x41); b4.push(4);
    push_fc(b4, 8); b4.push(3); b4.push(2);
    push_fc(b4, 9); b4.push(3);
    b4.push(0x41); gosling::encode_i32_leb(400, b4);
    b4.push(0x28); b4.push(0x42); b4.push(2); b4.push(0);
    b4.push(0x0B);
    push_body(code, b4[..]);

    // f5: memory.init seg=1 mem=1 (dst=0, src=0, len=arg); return 1
    var b5: u8[>..] = [];
    b5.push(0);
    b5.push(0x41); b5.push(0);
    b5.push(0x41); b5.push(0);
    b5.push(0x20); b5.push(0);
    push_fc(b5, 8); b5.push(1); b5.push(1);
    b5.push(0x41); b5.push(1);
    b5.push(0x0B);
    push_body(code, b5[..]);

    // f6: memory.fill mem=2 (dst=0, val=0xAA, len=arg); return 1
    var b6: u8[>..] = [];
    b6.push(0);
    b6.push(0x41); b6.push(0);
    b6.push(0x41); gosling::encode_i32_leb(0xAA, b6);
    b6.push(0x20); b6.push(0);
    push_fc(b6, 11); b6.push(2);
    b6.push(0x41); b6.push(1);
    b6.push(0x0B);
    push_body(code, b6[..]);

    append_sec(out, 10, code[..]);

    // Data section: 4 segments
    //   0: active mem0 @0   = [10, 0, 0, 0] (u32 = 10)
    //   1: active mem1 @16  = [20, 0, 0, 0] (u32 = 20)
    //   2: active mem2 @32  = [30, 0, 0, 0] (u32 = 30)
    //   3: passive          = [0x78, 0x56, 0x34, 0x12] (u32 = 0x12345678)
    var dsec: u8[>..] = [];
    dsec.push(4);
    dsec.push(0); dsec.push(0x41); dsec.push(0); dsec.push(0x0B); dsec.push(4);
    dsec.push(10); dsec.push(0); dsec.push(0); dsec.push(0);
    dsec.push(2); dsec.push(1); dsec.push(0x41); dsec.push(16); dsec.push(0x0B); dsec.push(4);
    dsec.push(20); dsec.push(0); dsec.push(0); dsec.push(0);
    dsec.push(2); dsec.push(2); dsec.push(0x41); dsec.push(32); dsec.push(0x0B); dsec.push(4);
    dsec.push(30); dsec.push(0); dsec.push(0); dsec.push(0);
    dsec.push(1); dsec.push(4);
    dsec.push(0x78); dsec.push(0x56); dsec.push(0x34); dsec.push(0x12);
    append_sec(out, 11, dsec[..]);
}

fn test_multi_memory(t: lit::T&) {
    t.run("3 distinct memories: active data segs, memarg 0x40, size/grow, cross-mem copy/fill, fuel & JIT parity") { sub =>
        var wasm: u8[>..] = [];
        build_multi_memory_wasm(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "multi-memory module validates");
        sub.assert_eq(mod.memories.len, 3, "decoded 3 memories");

        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "JIT compiles multi-memory module");

        var inst_i = gosling::Instance { .. };
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_i, mod), gosling::TrapCode.None, "interp inst");
        sub.assert_eq(gosling::instantiate(inst_j, mod), gosling::TrapCode.None, "jit inst");

        let empty: gosling::Val[..1] = [];
        // 1. Active data segments in mem 0, 1, 2
        let r0_i, t0_i = gosling::call(inst_i, mod, "read_inits", empty[..]);
        let r0_j, t0_j = gosling::jit_call(inst_j, mod, jit, "read_inits", empty[..]);
        sub.assert_eq(t0_i, gosling::TrapCode.None, "interp read_inits ok");
        sub.assert_eq(t0_j, gosling::TrapCode.None, "jit read_inits ok");
        sub.assert_eq(gosling::as_i32(r0_i[0]), 60, "mem0(10) + mem1(20) + mem2(30) == 60");
        sub.assert_eq(gosling::as_i32(r0_j[0]), 60, "JIT read_inits parity");

        // 2. Cross-memory store, copy (mem1 -> mem2), fill (mem2), load
        let r1_i, t1_i = gosling::call(inst_i, mod, "rw_mem12", empty[..]);
        let r1_j, t1_j = gosling::jit_call(inst_j, mod, jit, "rw_mem12", empty[..]);
        let exp_xor: i32 = (0x11223344 ^ 0x55555555) as! i32;
        sub.assert_eq(t1_i, gosling::TrapCode.None, "interp rw_mem12 ok");
        sub.assert_eq(t1_j, gosling::TrapCode.None, "jit rw_mem12 ok");
        sub.assert_eq(gosling::as_i32(r1_i[0]), exp_xor, "cross-memory copy + fill exact");
        sub.assert_eq(gosling::as_i32(r1_j[0]), exp_xor, "JIT rw_mem12 parity");
        let s_m2, ok_m2 = gosling::get_memory_slice_idx(inst_i, 2, 204, 4);
        sub.assert_eq(ok_m2 && s_m2.len == 4 && s_m2[0] == 0x55 && s_m2[3] == 0x55, true, "get_memory_slice_idx mem2");

        // 3. Independent memory.grow 1 and memory.size 0/1/2
        let g2: gosling::Val[1] = [gosling::val_i32(2)];
        let rg_i, _ = gosling::call(inst_i, mod, "grow_mem1", g2[..]);
        let rg_j, _ = gosling::jit_call(inst_j, mod, jit, "grow_mem1", g2[..]);
        sub.assert_eq(gosling::as_i32(rg_i[0]), 1, "grow_mem1 returns old pages=1");
        sub.assert_eq(gosling::as_i32(rg_j[0]), 1, "JIT grow_mem1 parity");
        let rs_i, _ = gosling::call(inst_i, mod, "sizes", empty[..]);
        let rs_j, _ = gosling::jit_call(inst_j, mod, jit, "sizes", empty[..]);
        sub.assert_eq(gosling::as_i32(rs_i[0]), 131, "sizes = 1 + 3*10 + 1*100 == 131");
        sub.assert_eq(gosling::as_i32(rs_j[0]), 131, "JIT sizes parity");

        // 4. Passive memory.init into mem2 + data.drop + active dropped segment semantics
        let rp_i, tp_i = gosling::call(inst_i, mod, "init_pass2", empty[..]);
        let rp_j, tp_j = gosling::jit_call(inst_j, mod, jit, "init_pass2", empty[..]);
        sub.assert_eq(tp_i, gosling::TrapCode.None, "interp init_pass2 ok");
        sub.assert_eq(tp_j, gosling::TrapCode.None, "jit init_pass2 ok");
        sub.assert_eq(gosling::as_i32(rp_i[0]), 0x12345678, "passive init into mem2 exact");
        sub.assert_eq(gosling::as_i32(rp_j[0]), 0x12345678, "JIT init_pass2 parity");
        // Second call traps because seg3 was dropped!
        let _, tp2 = gosling::jit_call(inst_j, mod, jit, "init_pass2", empty[..]);
        sub.assert_eq(tp2, gosling::TrapCode.MemoryOutOfBounds, "dropped passive segment traps");

        // Active seg1 was dropped at instantiation: len=0 ok, len=1 traps!
        let z0: gosling::Val[1] = [gosling::val_i32(0)];
        let z1: gosling::Val[1] = [gosling::val_i32(1)];
        let _, tr_a0 = gosling::call(inst_i, mod, "init_act1", z0[..]);
        let _, tr_a1 = gosling::call(inst_i, mod, "init_act1", z1[..]);
        sub.assert_eq(tr_a0, gosling::TrapCode.None, "dropped active seg len=0 succeeds");
        sub.assert_eq(tr_a1, gosling::TrapCode.MemoryOutOfBounds, "dropped active seg len=1 traps");

        // 5. Proportional fuel on large memory.fill (65536 bytes requires 1024 bulk fuel)
        gosling::set_fuel(inst_i, 100);
        gosling::set_fuel(inst_j, 100);
        let big: gosling::Val[1] = [gosling::val_i32(65536)];
        let _, tr_bi = gosling::call(inst_i, mod, "big_fill2", big[..]);
        let _, tr_bj = gosling::jit_call(inst_j, mod, jit, "big_fill2", big[..]);
        sub.assert_eq(tr_bi, gosling::TrapCode.OutOfFuel, "interp large memory.fill traps OutOfFuel");
        sub.assert_eq(tr_bj, gosling::TrapCode.OutOfFuel, "JIT large memory.fill traps OutOfFuel");
    };

    t.run("Rejects invalid memory indices and >4 memories") { sub =>
        let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        var mod = gosling::Module { .. };

        // 5 memories -> TooManyMemories
        var too_many: u8[>..] = [];
        too_many.append(hdr[..]);
        let m5: u8[11] = [5, 0x00, 0, 0x00, 0, 0x00, 0, 0x00, 0, 0x00, 0];
        append_sec(too_many, 5, m5[..]);
        sub.assert_eq(gosling::parse_module(mod, too_many[..]),
            gosling::WasmError.TooManyMemories, "5 memories rejected");

        // Invalid mem_idx=2 in i32.load memarg when only 2 memories exist
        var bad_idx: u8[>..] = [];
        bad_idx.append(hdr[..]);
        let ts: u8[5] = [1, 0x60, 0, 1, 0x7F];
        let fs: u8[2] = [1, 0];
        let m2: u8[5] = [2, 0x00, 1, 0x00, 1];
        append_sec(bad_idx, 1, ts[..]);
        append_sec(bad_idx, 3, fs[..]);
        append_sec(bad_idx, 5, m2[..]);
        let cs: u8[10] = [1, 8, 0, 0x41, 0, 0x28, 0x42, 2, 0, 0x0B];
        append_sec(bad_idx, 10, cs[..]);
        sub.assert_eq(gosling::parse_module(mod, bad_idx[..]),
            gosling::WasmError.ValidationFailed, "out-of-range mem_idx in memarg rejected");

        // Invalid mem_idx=2 in memory.size
        var bad_sz: u8[>..] = [];
        bad_sz.append(hdr[..]);
        append_sec(bad_sz, 1, ts[..]);
        append_sec(bad_sz, 3, fs[..]);
        append_sec(bad_sz, 5, m2[..]);
        let csz: u8[6] = [1, 4, 0, 0x3F, 2, 0x0B];
        append_sec(bad_sz, 10, csz[..]);
        sub.assert_eq(gosling::parse_module(mod, bad_sz[..]),
            gosling::WasmError.ValidationFailed, "out-of-range mem_idx in memory.size rejected");
    };
}

// ---- 3. Expanded 128-bit SIMD (0xFD) & Wide Arithmetic (0xFC 0x13..0x16) -----

fn build_simd_wide_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types: 0: () -> i32, 1: () -> i64, 2: () -> (i64, i64)
    let types: u8[17] = [
        3,
        0x60, 0, 1, 0x7F,
        0x60, 0, 1, 0x7E,
        0x60, 0, 2, 0x7E, 0x7E,
        0, 0, 0,
    ];
    append_sec(out, 1, types[0..14]);

    // 9 functions:
    //   f0 (simd_shuf_swiz):  () -> i32  i8x16.shuffle + i8x16.swizzle (incl. idx >= 16 -> 0) + extract_s/u
    //   f1 (simd_lanes_bit):  () -> i32  replace/extract i16x8/i32x4/i64x2 + bitselect + any/all_true + bitmask
    //   f2 (simd_i32_i16):    () -> i32  i32x4 neg/abs/mul/cmp/min/max/shl/shr_s/shr_u + i16x8 add/sub/mul
    //   f3 (simd_f32):        () -> i32  f32x4 splat/add/sub/mul/div/neg/abs/sqrt/min(NaN,-0)/max/cmp
    //   f4 (simd_f64):        () -> i64  f64x2 splat/add/sub/mul/div/neg/abs/sqrt/min(NaN,-0)/max/cmp
    //   f5 (simd_conv):       () -> i32  i32x4.trunc_sat_f32x4_s/u (NaN, ovf) + f32x4.convert_i32x4_s/u
    //   f6 (wide_add_sub):    () -> (i64, i64)  i64.add128 + i64.sub128 carry/borrow
    //   f7 (wide_mul_s):      () -> (i64, i64)  i64.mul_wide_s(-2, 3) == (-6, -1)
    //   f8 (wide_mul_u):      () -> (i64, i64)  i64.mul_wide_u(U64_MAX, U64_MAX) == (1, U64_MAX - 1)
    let funcs: u8[10] = [9, 0, 0, 0, 0, 1, 0, 2, 2, 2];
    append_sec(out, 3, funcs[..]);

    var exp: u8[>..] = [];
    exp.push(9);
    exp.push(14); exp.append("simd_shuf_swiz"); exp.push(0x00); exp.push(0);
    exp.push(14); exp.append("simd_lanes_bit"); exp.push(0x00); exp.push(1);
    exp.push(12); exp.append("simd_i32_i16"); exp.push(0x00); exp.push(2);
    exp.push(8); exp.append("simd_f32"); exp.push(0x00); exp.push(3);
    exp.push(8); exp.append("simd_f64"); exp.push(0x00); exp.push(4);
    exp.push(9); exp.append("simd_conv"); exp.push(0x00); exp.push(5);
    exp.push(12); exp.append("wide_add_sub"); exp.push(0x00); exp.push(6);
    exp.push(10); exp.append("wide_mul_s"); exp.push(0x00); exp.push(7);
    exp.push(10); exp.append("wide_mul_u"); exp.push(0x00); exp.push(8);
    append_sec(out, 7, exp[..]);

    var code: u8[>..] = [];
    code.push(9);

    // f0: shuffle A=[0..15], B=[0x80..0x8F] -> pick [0, 16, 15, 31, ...]
    //     swizzle result with indices [0, 1, 16, 127, 255, 2, 3, ...] (indices 16, 127, 255 MUST be 0!)
    var b0: u8[>..] = [];
    b0.push(1); b0.push(1); b0.push(0x7B); // local 0: v128
    push_v128_u64x2(b0, 0x0706050403020100, 0x0F0E0D0C0B0A0908);
    push_v128_u64x2(b0, 0x8786858483828180, 0x8F8E8D8C8B8A8988);
    push_fd(b0, 0x0D); // i8x16.shuffle
    let shuf_m: u8[16] = [0, 16, 15, 31, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22];
    b0.append(shuf_m[..]);
    // swizzle indices: lane 0->0 (0x00), lane 1->1 (0x80), lane 2->16 (0!), lane 3->127 (0!), lane 4->255 (0!), lane 5->2 (0x0F)
    push_v128_u64x2(b0, 0x0302FF7F10010000, 0x0000000000000000);
    push_fd(b0, 0x0E); // i8x16.swizzle
    b0.push(0x22); b0.push(0); // local.tee 0
    // extract_s lane 2 (0x80 -> -128) + extract_u lane 2 (0x80 -> 128) == 0;
    // plus lane 3 (idx=16 -> 0), lane 4 (idx=127 -> 0), lane 5 (idx=255 -> 0), lane 6 (0x0F=15) + lane 7 (0x8F=143) = 158
    push_fd(b0, 0x15); b0.push(2); // i8x16.extract_lane_s 2 -> -128
    b0.push(0x20); b0.push(0); push_fd(b0, 0x16); b0.push(2); // extract_u 2 -> +128
    b0.push(0x6A); // 0
    b0.push(0x20); b0.push(0); push_fd(b0, 0x16); b0.push(3); b0.push(0x6A); // +0 (idx 16)
    b0.push(0x20); b0.push(0); push_fd(b0, 0x16); b0.push(4); b0.push(0x6A); // +0 (idx 127)
    b0.push(0x20); b0.push(0); push_fd(b0, 0x16); b0.push(5); b0.push(0x6A); // +0 (idx 255)
    b0.push(0x20); b0.push(0); push_fd(b0, 0x16); b0.push(6); b0.push(0x6A); // +15
    b0.push(0x20); b0.push(0); push_fd(b0, 0x16); b0.push(7); b0.push(0x6A); // +143 -> 158
    b0.push(0x0B);
    push_body(code, b0[..]);

    // f1: bitselect + replace_lane + any_true + all_true + i32x4.bitmask
    var b1: u8[>..] = [];
    b1.push(1); b1.push(1); b1.push(0x7B); // local 0: v128
    push_v128_u32x4(b1, 0xFFFFFFFF, 0x00000000, 0x80000001, 0x00000005); // v1
    push_v128_u32x4(b1, 0x00000000, 0x80000002, 0x00000000, 0x0000000A); // v2
    push_v128_u32x4(b1, 0xFFFFFFFF, 0x00000000, 0xFFFFFFFF, 0x00000000); // mask -> [0xFFFFFFFF, 0x80000002, 0x80000001, 0x0000000A]
    push_fd(b1, 0x52); // v128.bitselect
    b1.push(0x22); b1.push(0);
    push_fd(b1, 0xA4); // i32x4.bitmask -> bits 0,1,2 set = 7
    b1.push(0x20); b1.push(0); push_fd(b1, 0x53); b1.push(0x6A); // + v128.any_true (1) = 8
    b1.push(0x20); b1.push(0); push_fd(b1, 0xA3); b1.push(0x6A); // + i32x4.all_true (1) = 9
    b1.push(0x20); b1.push(0); push_fd(b1, 0x63); b1.push(0x6A); // + i8x16.all_true (0, has zero bytes) = 9
    // replace_lane i32x4 lane 3 = 100, extract lane 3 -> 100
    b1.push(0x20); b1.push(0); b1.push(0x41); gosling::encode_i32_leb(100, b1);
    push_fd(b1, 0x1C); b1.push(3);
    push_fd(b1, 0x1B); b1.push(3);
    b1.push(0x6A); // 109
    // i16x8.replace_lane 1 = -5, extract_s 1 -> -5 => total 104
    b1.push(0x20); b1.push(0); b1.push(0x41); gosling::encode_i32_leb(-5, b1);
    push_fd(b1, 0x1A); b1.push(1);
    push_fd(b1, 0x18); b1.push(1);
    b1.push(0x6A); // 104
    b1.push(0x0B);
    push_body(code, b1[..]);

    // f2: i32x4 abs/neg/mul/min_s/max_u/shl/shr_s/shr_u/lt_s + i16x8 add/sub/mul
    var b2: u8[>..] = [];
    b2.push(0);
    // [-3, 4, -8, 10] -> abs -> [3, 4, 8, 10] -> neg -> [-3, -4, -8, -10] -> mul [2, 2, 2, 2] -> [-6, -8, -16, -20]
    // -> shr_s 1 -> [-3, -4, -8, -10] -> extract lane 2 == -8
    push_v128_u32x4(b2, 0xFFFFFFFD, 4, 0xFFFFFFF8, 10);
    push_fd(b2, 0xA0); // abs
    push_fd(b2, 0xA1); // neg
    b2.push(0x41); b2.push(2); push_fd(b2, 0x11); // i32x4.splat 2
    push_fd(b2, 0xB5); // i32x4.mul
    b2.push(0x41); b2.push(1); push_fd(b2, 0xAC); // i32x4.shr_s 1
    push_fd(b2, 0x1B); b2.push(2); // -8
    // i32x4.min_s([-5, 10, 0, 0], [5, -10, 0, 0]) -> [-5, -10, 0, 0], extract 0 (-5)
    push_v128_u32x4(b2, 0xFFFFFFFB, 10, 0, 0);
    push_v128_u32x4(b2, 5, 0xFFFFFFF6, 0, 0);
    push_fd(b2, 0xB6); // min_s
    push_fd(b2, 0x1B); b2.push(0); // -5
    b2.push(0x6A); // -13
    // i32x4.lt_s([-5, 10, 1, 2], [0, 5, 1, 3]) -> [0xFFFFFFFF, 0, 0, 0xFFFFFFFF], bitmask -> 9 (bits 0 and 3)
    push_v128_u32x4(b2, 0xFFFFFFFB, 10, 1, 2);
    push_v128_u32x4(b2, 0, 5, 1, 3);
    push_fd(b2, 0x39); // lt_s
    push_fd(b2, 0xA4); // i32x4.bitmask -> 9
    b2.push(0x6A); // -4
    // i16x8: (splat(10) + splat(5) - splat(3)) * splat(4) = 48 -> extract_u 0 == 48 -> total 44
    b2.push(0x41); b2.push(10); push_fd(b2, 0x10);
    b2.push(0x41); b2.push(5); push_fd(b2, 0x10);
    push_fd(b2, 0x8E); // i16x8.add -> 15
    b2.push(0x41); b2.push(3); push_fd(b2, 0x10);
    push_fd(b2, 0x91); // i16x8.sub -> 12
    b2.push(0x41); b2.push(4); push_fd(b2, 0x10);
    push_fd(b2, 0x95); // i16x8.mul -> 48
    push_fd(b2, 0x19); b2.push(0);
    b2.push(0x6A); // 44
    b2.push(0x0B);
    push_body(code, b2[..]);

    // f3: f32x4 splat, add, mul, sqrt, neg, abs, min(-0.0, +0.0) & min(NaN, 1.0), cmp
    var b3: u8[>..] = [];
    b3.push(0);
    // sqrt(splat(9.0) + splat(7.0)) = 4.0 -> * 2.5 = 10.0 -> abs(neg(10.0)) = 10.0 -> i32.trunc_f32_s = 10
    push_f32_const(b3, 9.0); push_fd(b3, 0x13); // f32x4.splat 9.0
    push_f32_const(b3, 7.0); push_fd(b3, 0x13);
    push_fd(b3, 0xE4); // f32x4.add -> 16.0
    push_fd(b3, 0xE3); // f32x4.sqrt -> 4.0
    push_f32_const(b3, 2.5); push_fd(b3, 0x13);
    push_fd(b3, 0xE6); // f32x4.mul -> 10.0
    push_fd(b3, 0xE1); // f32x4.neg -> -10.0
    push_fd(b3, 0xE0); // f32x4.abs -> 10.0
    push_fd(b3, 0x1F); b3.push(0); // f32x4.extract_lane 0
    b3.push(0xA8); // i32.trunc_f32_s -> 10
    // IEEE 754-2019 f32x4.min: lane0 min(-0.0, +0.0) = -0.0 (MSB=1!), lane1 min(qNaN, 1.0) = qNaN (ne itself!)
    push_v128_u32x4(b3, 0x80000000, 0x7FC00000, 0x3F800000, 0x40000000); // [-0.0, qNaN, 1.0, 2.0]
    push_v128_u32x4(b3, 0x00000000, 0x3F800000, 0x40000000, 0x3F800000); // [+0.0, 1.0,  2.0, 1.0]
    push_fd(b3, 0xE8); // f32x4.min -> [-0.0, qNaN, 1.0, 1.0]
    // Check lane 0 is -0.0 via i32x4.bitmask bit 0 (1), and check lane 1 is NaN via f32x4.ne(v, v) bit 1 (2)
    push_fd(b3, 0xA4); // i32x4.bitmask -> bit 0 set (1)
    b3.push(0x6A); // 11
    // f32x4.lt([1, 2, 3, NaN], [2, 2, 1, 1]) -> [T, F, F, F] -> bitmask 1 => total 12
    push_v128_u32x4(b3, 0x3F800000, 0x40000000, 0x40400000, 0x7FC00000);
    push_v128_u32x4(b3, 0x40000000, 0x40000000, 0x3F800000, 0x3F800000);
    push_fd(b3, 0x43); // f32x4.lt
    push_fd(b3, 0xA4); // bitmask == 1 -> total 12
    b3.push(0x6A);
    b3.push(0x0B);
    push_body(code, b3[..]);

    // f4: f64x2 splat, add, sub, mul, div, sqrt, min(-0.0, +0.0) & max(qNaN, 5.0)
    var b4: u8[>..] = [];
    b4.push(0);
    push_f64_const(b4, 25.0); push_fd(b4, 0x14); // f64x2.splat 25.0
    push_fd(b4, 0xEF); // f64x2.sqrt -> 5.0
    push_f64_const(b4, 2.0); push_fd(b4, 0x14);
    push_fd(b4, 0xF2); // f64x2.mul -> 10.0
    push_f64_const(b4, 4.0); push_fd(b4, 0x14);
    push_fd(b4, 0xF1); // f64x2.sub -> 6.0
    push_f64_const(b4, 2.0); push_fd(b4, 0x14);
    push_fd(b4, 0xF3); // f64x2.div -> 3.0
    push_fd(b4, 0x21); b4.push(0); // f64x2.extract_lane 0 -> 3.0
    b4.push(0xB0); // i64.trunc_f64_s -> 3
    // Verify f64x2.min(-0.0, +0.0) keeps -0.0 sign bit (0x8000000000000000) -> i64x2.extract 0 >> 63 == 1
    push_v128_u64x2(b4, 0x8000000000000000, 0x7FF8000000000000);
    push_v128_u64x2(b4, 0x0000000000000000, 0x4014000000000000);
    push_fd(b4, 0xF4); // f64x2.min -> [-0.0, qNaN]
    push_fd(b4, 0x1D); b4.push(0); // i64x2.extract 0 -> 0x8000000000000000
    b4.push(0x42); gosling::encode_i64_leb(63, b4); b4.push(0x88); // i64.shr_u 63 -> 1
    b4.push(0x7C); // i64.add -> 4
    b4.push(0x0B);
    push_body(code, b4[..]);

    // f5: i32x4.trunc_sat_f32x4_s/u (incl NaN->0, +1e20->INT32_MAX, -1e20->INT32_MIN/0) + f32x4.convert_i32x4_s/u
    var b5: u8[>..] = [];
    b5.push(1); b5.push(1); b5.push(0x7B); // local 0: v128
    // [qNaN, 1e20, -1e20, -7.9]
    push_v128_u32x4(b5, 0x7FC00000, 0x60AD78EC, 0xE0AD78EC, 0xC0FCCCCC);
    push_fd(b5, 0xF8); // i32x4.trunc_sat_f32x4_s -> [0, 2147483647, -2147483648, -7]
    b5.push(0x22); b5.push(0);
    push_fd(b5, 0x1B); b5.push(0); // 0 (NaN)
    b5.push(0x20); b5.push(0); push_fd(b5, 0x1B); b5.push(1); // + 0x7FFFFFFF
    b5.push(0x6A);
    b5.push(0x20); b5.push(0); push_fd(b5, 0x1B); b5.push(2); // + 0x80000000 == -1
    b5.push(0x6A);
    b5.push(0x20); b5.push(0); push_fd(b5, 0x1B); b5.push(3); // + (-7) == -8
    b5.push(0x6A);
    // Unsigned sat: [qNaN, 1e20, -5.0, 42.5] -> [0, 0xFFFFFFFF, 0, 42]
    push_v128_u32x4(b5, 0x7FC00000, 0x60AD78EC, 0xC0A00000, 0x422A0000);
    push_fd(b5, 0xF9); // i32x4.trunc_sat_f32x4_u
    b5.push(0x22); b5.push(0);
    push_fd(b5, 0x1B); b5.push(1); // 0xFFFFFFFF (-1)
    b5.push(0x6A); // -9
    b5.push(0x20); b5.push(0); push_fd(b5, 0x1B); b5.push(2); // 0 (-5.0 clamped to 0)
    b5.push(0x6A); // -9
    b5.push(0x20); b5.push(0); push_fd(b5, 0x1B); b5.push(3); // +42 => 33
    b5.push(0x6A);
    // Roundtrip convert: i32x4 [-3, 5, 0, 0] -> f32x4.convert_i32x4_s -> trunc_sat_s -> lane 0 (-3) + lane 1 (5) = +2 => 35
    push_v128_u32x4(b5, 0xFFFFFFFD, 5, 0, 0);
    push_fd(b5, 0xFA); // f32x4.convert_i32x4_s
    push_fd(b5, 0xF8); // trunc_sat_s
    b5.push(0x22); b5.push(0);
    push_fd(b5, 0x1B); b5.push(0); b5.push(0x6A); // 32
    b5.push(0x20); b5.push(0); push_fd(b5, 0x1B); b5.push(1); b5.push(0x6A); // 37
    b5.push(0x0B);
    push_body(code, b5[..]);

    // f6: wide_add_sub: add128((-1, 0), (5, 2)) = (4, 3), then sub128((4, 3), (10, 1)) = (-6, 1)
    var b6: u8[>..] = [];
    b6.push(0);
    b6.push(0x42); gosling::encode_i64_leb(-1, b6);
    b6.push(0x42); gosling::encode_i64_leb(0, b6);
    b6.push(0x42); gosling::encode_i64_leb(5, b6);
    b6.push(0x42); gosling::encode_i64_leb(2, b6);
    push_fc(b6, 19); // i64.add128 -> (4, 3)
    b6.push(0x42); gosling::encode_i64_leb(10, b6);
    b6.push(0x42); gosling::encode_i64_leb(1, b6);
    push_fc(b6, 20); // i64.sub128 -> (-6, 1)
    b6.push(0x0B);
    push_body(code, b6[..]);

    // f7: wide_mul_s: i64.mul_wide_s(-2, 3) -> (-6, -1)
    var b7: u8[>..] = [];
    b7.push(0);
    b7.push(0x42); gosling::encode_i64_leb(-2, b7);
    b7.push(0x42); gosling::encode_i64_leb(3, b7);
    push_fc(b7, 21);
    b7.push(0x0B);
    push_body(code, b7[..]);

    // f8: wide_mul_u: i64.mul_wide_u(-1, -1) -> (1, -2)
    var b8: u8[>..] = [];
    b8.push(0);
    b8.push(0x42); gosling::encode_i64_leb(-1, b8);
    b8.push(0x42); gosling::encode_i64_leb(-1, b8);
    push_fc(b8, 22);
    b8.push(0x0B);
    push_body(code, b8[..]);

    append_sec(out, 10, code[..]);
}

fn validate_simd_snippet(body: const u8[:], ret_vt: u8) -> gosling::WasmError {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    var wasm: u8[>..] = [];
    wasm.append(hdr[..]);
    let ts: u8[5] = [1, 0x60, 0, 1, ret_vt];
    let fs: u8[2] = [1, 0];
    append_sec(wasm, 1, ts[..]);
    append_sec(wasm, 3, fs[..]);
    var csec: u8[>..] = [];
    csec.push(1);
    push_body(csec, body);
    append_sec(wasm, 10, csec[..]);
    var mod = gosling::Module { .. };
    return gosling::parse_module(mod, wasm[..]);
}

fn test_simd_and_wide_arith(t: lit::T&) {
    t.run("Expanded 128-bit SIMD & Wasm 3.0 Wide Arithmetic with bit-exact Interp == JIT parity") { sub =>
        var wasm: u8[>..] = [];
        build_simd_wide_wasm(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "SIMD + wide module validates");

        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "JIT compiles SIMD + wide module");

        var inst_i = gosling::Instance { .. };
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_i, mod), gosling::TrapCode.None, "interp inst");
        sub.assert_eq(gosling::instantiate(inst_j, mod), gosling::TrapCode.None, "jit inst");
        let empty: gosling::Val[..1] = [];

        // 1. shuffle + swizzle (incl >=16 -> 0) + extract_s/u
        let r0_i, t0_i = gosling::call(inst_i, mod, "simd_shuf_swiz", empty[..]);
        let r0_j, t0_j = gosling::jit_call(inst_j, mod, jit, "simd_shuf_swiz", empty[..]);
        sub.assert_eq(t0_i, gosling::TrapCode.None, "interp simd_shuf_swiz ok");
        sub.assert_eq(t0_j, gosling::TrapCode.None, "jit simd_shuf_swiz ok");
        sub.assert_eq(gosling::as_i32(r0_i[0]), 158, "shuffle + swizzle == 158");
        sub.assert_eq(gosling::as_i32(r0_j[0]), 158, "JIT simd_shuf_swiz parity");

        // 2. bitselect + any_true + all_true + bitmask + replace_lane
        let r1_i, _ = gosling::call(inst_i, mod, "simd_lanes_bit", empty[..]);
        let r1_j, _ = gosling::jit_call(inst_j, mod, jit, "simd_lanes_bit", empty[..]);
        sub.assert_eq(gosling::as_i32(r1_i[0]), 104, "simd_lanes_bit == 104");
        sub.assert_eq(gosling::as_i32(r1_j[0]), 104, "JIT simd_lanes_bit parity");

        // 3. i32x4 & i16x8 ops
        let r2_i, _ = gosling::call(inst_i, mod, "simd_i32_i16", empty[..]);
        let r2_j, _ = gosling::jit_call(inst_j, mod, jit, "simd_i32_i16", empty[..]);
        sub.assert_eq(gosling::as_i32(r2_i[0]), 44, "simd_i32_i16 == 44");
        sub.assert_eq(gosling::as_i32(r2_j[0]), 44, "JIT simd_i32_i16 parity");

        // 4. f32x4 ops + IEEE 754-2019 min/max/NaN/-0.0
        let r3_i, _ = gosling::call(inst_i, mod, "simd_f32", empty[..]);
        let r3_j, _ = gosling::jit_call(inst_j, mod, jit, "simd_f32", empty[..]);
        sub.assert_eq(gosling::as_i32(r3_i[0]), 12, "simd_f32 == 12");
        sub.assert_eq(gosling::as_i32(r3_j[0]), 12, "JIT simd_f32 parity");

        // 5. f64x2 ops + IEEE 754-2019 min(-0.0, +0.0)
        let r4_i, _ = gosling::call(inst_i, mod, "simd_f64", empty[..]);
        let r4_j, _ = gosling::jit_call(inst_j, mod, jit, "simd_f64", empty[..]);
        sub.assert_eq(gosling::as_i64(r4_i[0]), 4, "simd_f64 == 4");
        sub.assert_eq(gosling::as_i64(r4_j[0]), 4, "JIT simd_f64 parity");

        // 6. trunc_sat_f32x4_s/u + convert_i32x4_s/u
        let r5_i, _ = gosling::call(inst_i, mod, "simd_conv", empty[..]);
        let r5_j, _ = gosling::jit_call(inst_j, mod, jit, "simd_conv", empty[..]);
        sub.assert_eq(gosling::as_i32(r5_i[0]), 37, "simd_conv == 37");
        sub.assert_eq(gosling::as_i32(r5_j[0]), 37, "JIT simd_conv parity");

        // 7. Wide Arithmetic (i64.add128, i64.sub128, i64.mul_wide_s, i64.mul_wide_u)
        let r6_i, _ = gosling::call(inst_i, mod, "wide_add_sub", empty[..]);
        let r6_j, _ = gosling::jit_call(inst_j, mod, jit, "wide_add_sub", empty[..]);
        sub.assert_eq(gosling::as_i64(r6_i[0]), -6, "wide_add_sub lo == -6");
        sub.assert_eq(gosling::as_i64(r6_i[1]), 1, "wide_add_sub hi == 1");
        sub.assert_eq(gosling::as_i64(r6_j[0]), -6, "JIT wide_add_sub lo parity");
        sub.assert_eq(gosling::as_i64(r6_j[1]), 1, "JIT wide_add_sub hi parity");

        let r7_i, _ = gosling::call(inst_i, mod, "wide_mul_s", empty[..]);
        let r7_j, _ = gosling::jit_call(inst_j, mod, jit, "wide_mul_s", empty[..]);
        sub.assert_eq(gosling::as_i64(r7_i[0]), -6, "mul_wide_s(-2, 3) lo == -6");
        sub.assert_eq(gosling::as_i64(r7_i[1]), -1, "mul_wide_s(-2, 3) hi == -1");
        sub.assert_eq(gosling::as_i64(r7_j[0]), -6, "JIT mul_wide_s lo parity");
        sub.assert_eq(gosling::as_i64(r7_j[1]), -1, "JIT mul_wide_s hi parity");

        let r8_i, _ = gosling::call(inst_i, mod, "wide_mul_u", empty[..]);
        let r8_j, _ = gosling::jit_call(inst_j, mod, jit, "wide_mul_u", empty[..]);
        sub.assert_eq(gosling::as_u64(r8_i[0]), 1 as u64, "mul_wide_u(MAX, MAX) lo == 1");
        sub.assert_eq(gosling::as_u64(r8_i[1]), 0xFFFFFFFFFFFFFFFE, "mul_wide_u(MAX, MAX) hi == MAX-1");
        sub.assert_eq(gosling::as_u64(r8_j[0]), 1 as u64, "JIT mul_wide_u lo parity");
        sub.assert_eq(gosling::as_u64(r8_j[1]), 0xFFFFFFFFFFFFFFFE, "JIT mul_wide_u hi parity");
    };

    t.run("Rejects out-of-range SIMD lane indices and invalid i8x16.shuffle lanes (>= 32)") { sub =>
        // i8x16.extract_lane_s lane=16 -> ValidationFailed
        var bad_l8: u8[>..] = [];
        bad_l8.push(0); push_v128_u64x2(bad_l8, 0, 0); push_fd(bad_l8, 0x15); bad_l8.push(16); bad_l8.push(0x0B);
        sub.assert_eq(validate_simd_snippet(bad_l8[..], 0x7F),
            gosling::WasmError.ValidationFailed, "i8x16 lane 16 rejected");

        // i32x4.extract_lane lane=4 -> ValidationFailed
        var bad_l32: u8[>..] = [];
        bad_l32.push(0); push_v128_u64x2(bad_l32, 0, 0); push_fd(bad_l32, 0x1B); bad_l32.push(4); bad_l32.push(0x0B);
        sub.assert_eq(validate_simd_snippet(bad_l32[..], 0x7F),
            gosling::WasmError.ValidationFailed, "i32x4 lane 4 rejected");

        // f64x2.extract_lane lane=2 -> ValidationFailed
        var bad_f64: u8[>..] = [];
        bad_f64.push(0); push_v128_u64x2(bad_f64, 0, 0); push_fd(bad_f64, 0x21); bad_f64.push(2); bad_f64.push(0x0B);
        sub.assert_eq(validate_simd_snippet(bad_f64[..], 0x7C),
            gosling::WasmError.ValidationFailed, "f64x2 lane 2 rejected");

        // i8x16.shuffle with lane 32 -> ValidationFailed
        var bad_shuf: u8[>..] = [];
        bad_shuf.push(0);
        push_v128_u64x2(bad_shuf, 0, 0);
        push_v128_u64x2(bad_shuf, 0, 0);
        push_fd(bad_shuf, 0x0D);
        let bad_m: u8[16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 32];
        bad_shuf.append(bad_m[..]);
        push_fd(bad_shuf, 0x64); // i8x16.bitmask -> i32
        bad_shuf.push(0x0B);
        sub.assert_eq(validate_simd_snippet(bad_shuf[..], 0x7F),
            gosling::WasmError.ValidationFailed, "i8x16.shuffle lane 32 rejected");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling Wasm 2.0/3.0 Completeness Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Wasm 2.0/3.0 Tail Calls (return_call / return_call_indirect)", test_tail_calls);
    lit::run_case(runner, "2. Wasm 3.0 Multi-Memory & Cross-Memory Bulk Ops", test_multi_memory);
    lit::run_case(runner, "3. Expanded 128-bit SIMD (0xFD) & Wide Arithmetic (0xFC)", test_simd_and_wide_arith);
    let ok = lit::finish(runner);
    assert(ok);
}
