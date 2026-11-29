// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// Permanent regression suite for white-box and black-box security, soundness,
// JIT bounds-check/fuel parity, Wasm 3.0 typing, sandbox arena, and WASI/VFS audits.
import std;
import gosling from "..";
import gosling.core;
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_sec(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

fn push_name(dst: u8[>..]&, name: const u8[:]) {
    gosling::encode_u32_leb(name.len as! u32, dst);
    dst.append(name);
}

fn push_sleb32(dst: u8[>..]&, val_in: i32) {
    var v = val_in;
    while true {
        var b = (v & 0x7F) as! u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done { b |= 0x80; }
        dst.push(b);
        if done { break; }
    }
}

fn push_wasm_hdr(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);
}

fn append_body(code: u8[>..]&, body: const u8[:]) {
    gosling::encode_u32_leb(body.len as! u32, code);
    code.append(body);
}

fn run_parity_i32(
    wasm:        const u8[:],
    export_name: const u8[:],
    args:        const gosling::Val[:],
    lim:         gosling::SandboxLimits,
) -> i32, gosling::TrapCode, i32, gosling::TrapCode {
    var mod = gosling::Module { .. };
    let perr = gosling::parse_module(mod, wasm, lim);
    assert(perr == gosling::WasmError.Ok);

    var inst_i = gosling::Instance { .. };
    assert(gosling::instantiate(inst_i, mod, lim) == gosling::TrapCode.None);
    let ri, ti = gosling::call(inst_i, mod, export_name, args);
    let vi = if ti == gosling::TrapCode.None && ri.len > 0 { gosling::as_i32(ri[0]) } else { 0 };

    var inst_j = gosling::Instance { .. };
    assert(gosling::instantiate(inst_j, mod, lim) == gosling::TrapCode.None);
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    assert(gosling::jit_compile_module(jit, mod));
    let rj, tj = gosling::jit_call(inst_j, mod, jit, export_name, args);
    let vj = if tj == gosling::TrapCode.None && rj.len > 0 { gosling::as_i32(rj[0]) } else { 0 };
    return vi, ti, vj, tj;
}

// ---- 1. JIT Bounds-Check, Hoist, Fuel & Pressure Regressions ---------------

// JIT-C1: vreg 255 linear-memory address must NOT collide with RC_NO_PROTECT and skip bounds checks.
fn build_vreg255_oob_wasm(out: u8[>..]&) {
    push_wasm_hdr(out);
    let types: u8[6] = [1, 0x60, 1, 0x7F, 1, 0x7F];
    append_sec(out, 1, types[..]);
    let funcs: u8[2] = [1, 0];
    append_sec(out, 3, funcs[..]);
    let mems: u8[4] = [1, 0x01, 1, 1];
    append_sec(out, 5, mems[..]);
    var exps: u8[>..] = [1];
    push_name(exps, "f");
    exps.push(0x00);
    exps.push(0);
    append_sec(out, 7, exps[..]);

    // 1 param (i32) + 190 locals (i32) -> 191 locals; push 64 i32s so top address hits vreg 255!
    var body: u8[>..] = [];
    body.push(1);
    gosling::encode_u32_leb(190, body);
    body.push(0x7F);
    for _ in 64 {
        body.push(0x41);
        body.push(0x00);
    }
    body.push(0x20);
    body.push(0x00); // addr in vreg 255
    body.push(0x28);
    body.push(0x02);
    body.push(0x00); // i32.load
    body.push(0x21);
    body.push(0x01); // local.set 1
    for _ in 64 { body.push(0x1A); } // drop 64 temps
    body.push(0x20);
    body.push(0x01);
    body.push(0x0B);

    var code: u8[>..] = [1];
    append_body(code, body[..]);
    append_sec(out, 10, code[..]);
}

// JIT-C2: HOIST_DEC_PTR must NOT hoist if the body mutates ptr again after the single `-4` bump.
fn build_hoist_dec_double_mut_wasm(out: u8[>..]&) {
    push_wasm_hdr(out);
    let types: u8[6] = [1, 0x60, 1, 0x7F, 1, 0x7F];
    append_sec(out, 1, types[..]);
    let funcs: u8[2] = [1, 0];
    append_sec(out, 3, funcs[..]);
    let mems: u8[4] = [1, 0x01, 1, 1];
    append_sec(out, 5, mems[..]);
    var exps: u8[>..] = [1];
    push_name(exps, "f");
    exps.push(0x00);
    exps.push(0);
    append_sec(out, 7, exps[..]);

    // param 0 = n, local 1 = ptr (starts at 1024), local 2 = sum
    // loop: sum += load(ptr); ptr = ptr - 4; if (n == 2) ptr = 0x20000; n = n - 1; br_if 0 (n > 0)
    var body: u8[>..] = [1, 2, 0x7F];
    body.push(0x41); push_sleb32(body, 1024); body.push(0x21); body.push(1);
    body.push(0x03); body.push(0x40); // loop
    body.push(0x20); body.push(2);
    body.push(0x20); body.push(1);
    body.push(0x28); body.push(0x02); body.push(0x00); // i32.load
    body.push(0x6A); body.push(0x21); body.push(2);
    body.push(0x20); body.push(1);
    body.push(0x41); body.push(0x04);
    body.push(0x6B); body.push(0x21); body.push(1); // ptr -= 4
    body.push(0x20); body.push(0);
    body.push(0x41); body.push(0x02);
    body.push(0x46); // n == 2
    body.push(0x04); body.push(0x40);
    body.push(0x41); push_sleb32(body, 0x20000);
    body.push(0x21); body.push(1); // second write to ptr (OOB!)
    body.push(0x0B);
    body.push(0x20); body.push(0);
    body.push(0x41); body.push(0x01);
    body.push(0x6B); body.push(0x22); body.push(0);
    body.push(0x41); body.push(0x00);
    body.push(0x4A); // i32.gt_s
    body.push(0x0D); body.push(0x00);
    body.push(0x0B);
    body.push(0x20); body.push(2);
    body.push(0x0B);

    var code: u8[>..] = [1];
    append_body(code, body[..]);
    append_sec(out, 10, code[..]);
}

// JIT-C3: HOIST_INC_S with `i32.le_s` limit == 0x7FFFFFFF must NOT hoist (wraps to negative OOB).
fn build_hoist_inc_s_wrap_wasm(out: u8[>..]&) {
    push_wasm_hdr(out);
    let types: u8[6] = [1, 0x60, 1, 0x7F, 1, 0x7F];
    append_sec(out, 1, types[..]);
    let funcs: u8[2] = [1, 0];
    append_sec(out, 3, funcs[..]);
    let mems: u8[4] = [1, 0x01, 1, 1];
    append_sec(out, 5, mems[..]);
    var exps: u8[>..] = [1];
    push_name(exps, "f");
    exps.push(0x00);
    exps.push(0);
    append_sec(out, 7, exps[..]);

    // param 0 = i (start 0), local 1 = sum; loop: sum += i32.load8_u(i); i += 1; br_if 0 (i <=_s 0x7FFFFFFF)
    var body: u8[>..] = [1, 1, 0x7F];
    body.push(0x03); body.push(0x40);
    body.push(0x20); body.push(1);
    body.push(0x20); body.push(0);
    body.push(0x2D); body.push(0x00); body.push(0x00); // i32.load8_u
    body.push(0x6A); body.push(0x21); body.push(1);
    body.push(0x20); body.push(0);
    body.push(0x41); body.push(0x01);
    body.push(0x6A); body.push(0x22); body.push(0);
    body.push(0x41); push_sleb32(body, 0x7FFFFFFF);
    body.push(0x4C); // i32.le_s
    body.push(0x0D); body.push(0x00);
    body.push(0x0B);
    body.push(0x20); body.push(1);
    body.push(0x0B);

    var code: u8[>..] = [1];
    append_body(code, body[..]);
    append_sec(out, 10, code[..]);
}

// JIT-C4 + Black-Box #1/#2: Promoted counted loop with early exit + cooperative small-slice fuel resumption.
fn build_promoted_loop_fuel_wasm(out: u8[>..]&) {
    push_wasm_hdr(out);
    let types: u8[6] = [1, 0x60, 1, 0x7F, 1, 0x7F];
    append_sec(out, 1, types[..]);
    let funcs: u8[2] = [1, 0];
    append_sec(out, 3, funcs[..]);
    var exps: u8[>..] = [1];
    push_name(exps, "sum");
    exps.push(0x00);
    exps.push(0);
    append_sec(out, 7, exps[..]);

    // param 0 = n, local 1 = i, local 2 = acc
    var body: u8[>..] = [1, 2, 0x7F];
    body.push(0x03); body.push(0x40);
    body.push(0x20); body.push(2);
    body.push(0x20); body.push(1);
    body.push(0x6A); body.push(0x21); body.push(2);
    body.push(0x20); body.push(1);
    body.push(0x41); body.push(0x01);
    body.push(0x6A); body.push(0x22); body.push(1);
    body.push(0x20); body.push(0);
    body.push(0x48); // i < n
    body.push(0x0D); body.push(0x00);
    body.push(0x0B);
    body.push(0x20); body.push(2);
    body.push(0x0B);

    var code: u8[>..] = [1];
    append_body(code, body[..]);
    append_sec(out, 10, code[..]);
}

fn test_jit_security_regressions(t: lit::T&) {
    let lim = gosling::SandboxLimits { max_memory_pages: 4, initial_fuel: 2000000, enable_fuel: true, .. };

    t.run("JIT-C1: vreg 255 OOB load traps in both Interp and JIT") { sub =>
        var wasm: u8[>..] = [];
        build_vreg255_oob_wasm(wasm);
        let ok_a:  gosling::Val[1] = [gosling::val_i32(65532)];
        let oob_a: gosling::Val[1] = [gosling::val_i32(65536)];
        let vi0, ti0, vj0, tj0 = run_parity_i32(wasm[..], "f", ok_a[..], lim);
        sub.assert_true(ti0 == gosling::TrapCode.None && tj0 == gosling::TrapCode.None && vi0 == vj0, "in-bounds ok");
        let _, ti1, _, tj1 = run_parity_i32(wasm[..], "f", oob_a[..], lim);
        sub.assert_eq(ti1, gosling::TrapCode.MemoryOutOfBounds, "interp OOB at vreg 255");
        sub.assert_eq(tj1, gosling::TrapCode.MemoryOutOfBounds, "jit OOB at vreg 255");
    };

    t.run("JIT-C2 & JIT-C3: HOIST_DEC_PTR double-mut & HOIST_INC_S 0x7FFFFFFF wrap trap") { sub =>
        var w_dec: u8[>..] = [];
        build_hoist_dec_double_mut_wasm(w_dec);
        let a4: gosling::Val[1] = [gosling::val_i32(4)];
        let _, ti_d, _, tj_d = run_parity_i32(w_dec[..], "f", a4[..], lim);
        sub.assert_eq(ti_d, gosling::TrapCode.MemoryOutOfBounds, "interp dec-ptr OOB");
        sub.assert_eq(tj_d, gosling::TrapCode.MemoryOutOfBounds, "jit dec-ptr OOB");

        var w_inc: u8[>..] = [];
        build_hoist_inc_s_wrap_wasm(w_inc);
        let a0: gosling::Val[1] = [gosling::val_i32(0)];
        let _, ti_i, _, tj_i = run_parity_i32(w_inc[..], "f", a0[..], lim);
        sub.assert_eq(ti_i, gosling::TrapCode.MemoryOutOfBounds, "interp inc-s wrap OOB");
        sub.assert_eq(tj_i, gosling::TrapCode.MemoryOutOfBounds, "jit inc-s wrap OOB");
    };

    t.run("JIT-C4 & Black-Box #1/#2: promoted loop fuel never underflows and small slices make progress") { sub =>
        var wasm: u8[>..] = [];
        build_promoted_loop_fuel_wasm(wasm);
        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..], lim), gosling::WasmError.Ok, "parse loop");

        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_true(gosling::jit_compile_module(jit, mod), "jit compile");

        // Tight single-shot fuel must trap OutOfFuel with NO u64 wraparound.
        let tight = gosling::SandboxLimits { initial_fuel: 50, enable_fuel: true, .. };
        var inst_t = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_t, mod, tight), gosling::TrapCode.None, "inst tight");
        let a500: gosling::Val[1] = [gosling::val_i32(500)];
        let _, tr_j = gosling::jit_call(inst_t, mod, jit, "sum", a500[..]);
        sub.assert_eq(tr_j, gosling::TrapCode.OutOfFuel, "jit OutOfFuel");
        sub.assert_true(inst_t.fuel_remaining <= 50, "no u64 fuel underflow");

        // Cooperative stepping with slice = 1 and slice = 3 must terminate with exact sum(0..100) = 4950!
        let slices: u64[3]          = [1, 3, 7];
        let a100:   gosling::Val[1] = [gosling::val_i32(100)];
        for sl in slices {
            for mode in 2 {
                var inst = gosling::Instance { .. };
                let s_lim = gosling::SandboxLimits { initial_fuel: sl, enable_fuel: true, .. };
                sub.assert_eq(gosling::instantiate(inst, mod, s_lim), gosling::TrapCode.None, "inst slice");
                var exec = gosling::ExecState { .. };
                let ft, tr_b = gosling::begin_export_call(inst, mod, "sum", a100[..], exec);
                sub.assert_eq(tr_b, gosling::TrapCode.None, "begin_export_call");
                var yields: i64 = 0;
                var done = false;
                while yields < 20000 {
                    let ev = if mode == 0 {
                        gosling::step(inst, mod, exec)
                    } else {
                        gosling::jit_step(inst, mod, jit, exec)
                    };
                    if ev.kind == gosling::StepKind.Done {
                        done = true;
                        break;
                    }
                    sub.assert_eq(ev.kind, gosling::StepKind.OutOfFuel, "expected OutOfFuel yield");
                    sub.assert_true(inst.fuel_remaining < 1000000, "residual fuel valid");
                    gosling::set_fuel(inst, inst.fuel_remaining + sl);
                    yields += 1;
                }
                sub.assert_true(done, "cooperative slice completed without livelock");
                let res, tr_f = gosling::finish_export_call(inst, mod, ft, 0);
                sub.assert_eq(tr_f, gosling::TrapCode.None, "finish ok");
                sub.assert_eq(gosling::as_i32(res[0]), 4950, "exact sum(0..99) == 4950");
            }
        }
    };
}

// ---- 2. Compiler, Control-Flow, Throw Fuel & Re-entrancy Regressions -------

// COMP-C1: compile_end peephole must NOT bleed across branch targets into a neighbor function.
fn build_comp_c1_brif_end_wasm(out: u8[>..]&) {
    push_wasm_hdr(out);
    let types: u8[7] = [1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F];
    append_sec(out, 1, types[..]);
    let funcs: u8[3] = [2, 0, 0];
    append_sec(out, 3, funcs[..]);
    var exps: u8[>..] = [2];
    push_name(exps, "f0"); exps.push(0x00); exps.push(0);
    push_name(exps, "f1"); exps.push(0x00); exps.push(1);
    append_sec(out, 7, exps[..]);

    // f0(a, b): block (result i32) { a; b; br_if 0; drop; i32.const 99 } i32.const 1; i32.add
    var f0: u8[>..] = [0, 0x02, 0x7F, 0x20, 0, 0x20, 1, 0x0D, 0, 0x1A, 0x41];
    push_sleb32(f0, 99);
    f0.push(0x0B);
    f0.push(0x41);
    f0.push(1);
    f0.push(0x6A);
    f0.push(0x0B);
    // f1(a, b): a * b
    let f1: u8[7] = [0, 0x20, 0, 0x20, 1, 0x6C, 0x0B];
    var code: u8[>..] = [2];
    append_body(code, f0[..]);
    append_body(code, f1[..]);
    append_sec(out, 10, code[..]);
}

// COMP-C2: Infinite `try_table` catch + `throw` loop must halt on OutOfFuel.
fn build_throw_loop_wasm(out: u8[>..]&) {
    push_wasm_hdr(out);
    let tsec: u8[4] = [1, 0x60, 0, 0];
    append_sec(out, 1, tsec[..]);
    let funcs: u8[2] = [1, 0];
    append_sec(out, 3, funcs[..]);
    let tags: u8[3] = [1, 0x00, 0];
    append_sec(out, 13, tags[..]);
    var exps: u8[>..] = [1];
    push_name(exps, "spin"); exps.push(0x00); exps.push(0);
    append_sec(out, 7, exps[..]);

    // loop { block { try_table (catch 0 0) { throw 0 } } br 0 }
    let body: u8[15] = [
        0,
        0x03, 0x40,
        0x02, 0x40,
        0x1F, 0x40, 1, 0x00, 0, 0,
        0x08, 0,
        0x0B, 0x0B,
    ];
    var fb: u8[>..] = [];
    fb.append(body[..]);
    fb.push(0x0C); fb.push(0);
    fb.push(0x0B); fb.push(0x0B);
    var code: u8[>..] = [1];
    append_body(code, fb[..]);
    append_sec(out, 10, code[..]);
}

// COMP-C5: `br_on_null` fallthrough must preserve VK_LOCAL value when local is overwritten before use.
fn build_br_on_null_local_wasm(out: u8[>..]&) {
    push_wasm_hdr(out);
    // type 0: () -> i32; type 1: (i32) -> i32
    let types: u8[10] = [2, 0x60, 0, 1, 0x7F, 0x60, 1, 0x7F, 1, 0x7F];
    append_sec(out, 1, types[..]);
    let funcs: u8[4] = [3, 0, 0, 1];
    append_sec(out, 3, funcs[..]);
    var exps: u8[>..] = [1];
    push_name(exps, "test"); exps.push(0x00); exps.push(2);
    append_sec(out, 7, exps[..]);
    // declarative elem declaring funcs 0 and 1 (section 9 must follow section 7)
    let esec: u8[6] = [1, 0x03, 0x00, 2, 0, 1];
    append_sec(out, 9, esec[..]);

    let f0: u8[4] = [0, 0x41, 11, 0x0B];
    let f1: u8[4] = [0, 0x41, 22, 0x0B];
    // f2(flag): local 1 = (ref null 0)
    // local.set 1 (ref.func 0)
    // block { local.get 1; br_on_null 0; ref.func 1; local.set 1; call_ref 0; return }
    // i32.const -1
    let f2: u8[22] = [
        1, 1, 0x63, 0,
        0xD2, 0, 0x21, 1,
        0x02, 0x40,
        0x20, 1,
        0xD5, 0,
        0xD2, 1, 0x21, 1,
        0x14, 0, 0x0F,
        0x0B,
    ];
    var f2b: u8[>..] = [];
    f2b.append(f2[..]);
    f2b.push(0x41); push_sleb32(f2b, -1);
    f2b.push(0x0B);

    var code: u8[>..] = [3];
    append_body(code, f0[..]);
    append_body(code, f1[..]);
    append_body(code, f2b[..]);
    append_sec(out, 10, code[..]);
}

// Non-SIMD -> SIMD Instance reuse (SBX-H4).
fn build_minimal_simd_wasm(out: u8[>..]&) {
    push_wasm_hdr(out);
    let types: u8[5] = [1, 0x60, 0, 1, 0x7F];
    append_sec(out, 1, types[..]);
    let funcs: u8[2] = [1, 0];
    append_sec(out, 3, funcs[..]);
    var exps: u8[>..] = [1];
    push_name(exps, "f"); exps.push(0x00); exps.push(0);
    append_sec(out, 7, exps[..]);

    var body: u8[>..] = [0, 0xFD, 0x0C]; // v128.const
    for k in 16 { body.push((k + 1) as! u8); }
    body.push(0xFD); body.push(0x1B); body.push(0); // i32x4.extract_lane 0 -> 0x04030201
    body.push(0x0B);
    var code: u8[>..] = [1];
    append_body(code, body[..]);
    append_sec(out, 10, code[..]);
}

fn test_compiler_and_fuel_regressions(t: lit::T&) {
    let lim = gosling::SandboxLimits { initial_fuel: 500000, enable_fuel: true, .. };

    t.run("COMP-C1: compile_end br_if fallthrough does not corrupt adjacent function PC") { sub =>
        var wasm: u8[>..] = [];
        build_comp_c1_brif_end_wasm(wasm);
        let a_t: gosling::Val[2] = [gosling::val_i32(41), gosling::val_i32(1)];
        let a_f: gosling::Val[2] = [gosling::val_i32(41), gosling::val_i32(0)];
        let vi0, ti0, vj0, tj0 = run_parity_i32(wasm[..], "f0", a_t[..], lim);
        sub.assert_true(ti0 == gosling::TrapCode.None && tj0 == gosling::TrapCode.None && vi0 == 42 && vj0 == 42, "f0 taken == 42");
        let vi1, ti1, vj1, tj1 = run_parity_i32(wasm[..], "f0", a_f[..], lim);
        sub.assert_true(ti1 == gosling::TrapCode.None && tj1 == gosling::TrapCode.None && vi1 == 100 && vj1 == 100, "f0 fallthrough == 100");
        let a_m: gosling::Val[2] = [gosling::val_i32(6), gosling::val_i32(7)];
        let vi2, ti2, vj2, tj2 = run_parity_i32(wasm[..], "f1", a_m[..], lim);
        sub.assert_true(ti2 == gosling::TrapCode.None && tj2 == gosling::TrapCode.None && vi2 == 42 && vj2 == 42, "f1 == 42");
    };

    t.run("COMP-C2: infinite throw/catch loop halts with OutOfFuel in Interp and JIT") { sub =>
        var wasm: u8[>..] = [];
        build_throw_loop_wasm(wasm);
        let tight = gosling::SandboxLimits { initial_fuel: 500, enable_fuel: true, .. };
        let empty: gosling::Val[0] = [];
        let _, ti, _, tj = run_parity_i32(wasm[..], "spin", empty[..], tight);
        sub.assert_eq(ti, gosling::TrapCode.OutOfFuel, "interp throw loop OutOfFuel");
        sub.assert_eq(tj, gosling::TrapCode.OutOfFuel, "jit throw loop OutOfFuel");
    };

    t.run("COMP-C5: br_on_null preserves VK_LOCAL value before local.set overwrite") { sub =>
        var wasm: u8[>..] = [];
        build_br_on_null_local_wasm(wasm);
        let a0: gosling::Val[1] = [gosling::val_i32(0)];
        let vi, ti, vj, tj = run_parity_i32(wasm[..], "test", a0[..], lim);
        sub.assert_true(ti == gosling::TrapCode.None && tj == gosling::TrapCode.None, "no trap");
        sub.assert_true(vi == 11 && vj == 11, "called f0 (11), not overwritten f1 (22)");
    };

    t.run("SBX-H4: reusing non-SIMD Instance for SIMD module resizes v128_hi safely") { sub =>
        var w_scalar: u8[>..] = [];
        build_promoted_loop_fuel_wasm(w_scalar);
        var w_simd: u8[>..] = [];
        build_minimal_simd_wasm(w_simd);
        var m_sc = gosling::Module { .. };
        var m_si = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(m_sc, w_scalar[..], lim), gosling::WasmError.Ok, "parse scalar");
        sub.assert_eq(gosling::parse_module(m_si, w_simd[..], lim), gosling::WasmError.Ok, "parse simd");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, m_sc, lim), gosling::TrapCode.None, "inst scalar");
        let a5: gosling::Val[1] = [gosling::val_i32(5)];
        let r0, t0 = gosling::call(inst, m_sc, "sum", a5[..]);
        sub.assert_true(t0 == gosling::TrapCode.None && gosling::as_i32(r0[0]) == 10, "scalar call ok");

        sub.assert_eq(gosling::instantiate(inst, m_si, lim), gosling::TrapCode.None, "reuse inst for simd");
        let empty: gosling::Val[0] = [];
        let r1, t1 = gosling::call(inst, m_si, "f", empty[..]);
        sub.assert_true(t1 == gosling::TrapCode.None && gosling::as_i32(r1[0]) == 0x04030201, "simd reuse ok");
    };
}

// ---- 3. Wasm 3.0 Type Soundness, Rec Groups, Subtyping & Passive Table Init -

fn test_wasm3_soundness_and_completeness(t: lit::T&) {
    let lim = gosling::SandboxLimits { initial_fuel: 500000, enable_fuel: true, .. };

    t.run("Black-Box #3: non-nullable local at index >= 256 enforces definite assignment") { sub =>
        // Uninitialized local 256 of type (ref 0) -> MUST REJECT
        var bad: u8[>..] = [];
        push_wasm_hdr(bad);
        let types: u8[5] = [1, 0x60, 0, 1, 0x7F];
        append_sec(bad, 1, types[..]);
        let funcs: u8[2] = [1, 0];
        append_sec(bad, 3, funcs[..]);
        var body: u8[>..] = [2];
        gosling::encode_u32_leb(256, body); body.push(0x7F);
        body.push(1); body.push(0x64); body.push(0); // local 256: (ref 0)
        body.push(0x20); gosling::encode_u32_leb(256, body); // local.get 256 (uninit!)
        body.push(0x14); body.push(0); // call_ref 0
        body.push(0x0B);
        var csec: u8[>..] = [1];
        append_body(csec, body[..]);
        append_sec(bad, 10, csec[..]);
        var mod_b = gosling::Module { .. };
        sub.assert_ne(gosling::parse_module(mod_b, bad[..], lim), gosling::WasmError.Ok, "reject uninit local 256");
    };

    t.run("Black-Box #4: non-nullable table init expr (0x40 0x00), global init & ref.func OOB") { sub =>
        // (a) Non-nullable table WITHOUT init expr -> REJECT
        var bad_tbl: u8[>..] = [];
        push_wasm_hdr(bad_tbl);
        let types: u8[4] = [1, 0x60, 0, 0];
        append_sec(bad_tbl, 1, types[..]);
        let tbls: u8[5] = [1, 0x64, 0, 0x00, 0];
        append_sec(bad_tbl, 4, tbls[..]);
        var m0 = gosling::Module { .. };
        sub.assert_ne(gosling::parse_module(m0, bad_tbl[..], lim), gosling::WasmError.Ok, "reject non-null table without init");

        // (b) Non-nullable table WITH valid (ref.func 0) init expr (0x40 0x00) -> PASS and execute!
        var ok_tbl: u8[>..] = [];
        push_wasm_hdr(ok_tbl);
        let t_ok: u8[5] = [1, 0x60, 0, 1, 0x7F];
        append_sec(ok_tbl, 1, t_ok[..]);
        let f_ok: u8[3] = [2, 0, 0];
        append_sec(ok_tbl, 3, f_ok[..]);
        // Table 0: 0x40 0x00 (ref 0) min=3 init=(ref.func 0; end)
        let tbl_init: u8[10] = [1, 0x40, 0x00, 0x64, 0, 0x00, 3, 0xD2, 0, 0x0B];
        append_sec(ok_tbl, 4, tbl_init[..]);
        var exps: u8[>..] = [1];
        push_name(exps, "go"); exps.push(0x00); exps.push(1);
        append_sec(ok_tbl, 7, exps[..]);
        let b0: u8[4] = [0, 0x41, 42, 0x0B];
        let b1: u8[8] = [0, 0x41, 2, 0x25, 0, 0x14, 0, 0x0B]; // i32.const 2; table.get 0; call_ref 0
        var csec: u8[>..] = [2];
        append_body(csec, b0[..]);
        append_body(csec, b1[..]);
        append_sec(ok_tbl, 10, csec[..]);
        let empty: gosling::Val[0] = [];
        let vi, ti, vj, tj = run_parity_i32(ok_tbl[..], "go", empty[..], lim);
        sub.assert_true(ti == gosling::TrapCode.None && tj == gosling::TrapCode.None && vi == 42 && vj == 42, "table init expr works");

        // (c) Global with ref.func 0xFFFFFFFF -> REJECT
        var bad_rf: u8[>..] = [];
        push_wasm_hdr(bad_rf);
        let gl: u8[10] = [1, 0x70, 0, 0xD2, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x0B];
        append_sec(bad_rf, 6, gl[..]);
        var m1 = gosling::Module { .. };
        sub.assert_ne(gosling::parse_module(m1, bad_rf[..], lim), gosling::WasmError.Ok, "reject ref.func 0xFFFFFFFF");
    };

    t.run("Black-Box #5: Wasm 3.0 rec-group mutual equivalence & sub single-inheritance") { sub =>
        // Two identical rec groups of size 2:
        //   rec { type 0 = () -> (ref null 1); type 1 = () -> i32 }
        //   rec { type 2 = () -> (ref null 3); type 3 = () -> i32 }
        // f0 has type 0 (returns ref.func 1 of type 1); f2 has type 3 and calls via call_ref 2!
        var w_rec: u8[>..] = [];
        push_wasm_hdr(w_rec);
        let types: u8[23] = [
            2,
            0x4E, 2,
            0x60, 0, 1, 0x63, 1,
            0x60, 0, 1, 0x7F,
            0x4E, 2,
            0x60, 0, 1, 0x63, 3,
            0x60, 0, 1, 0x7F,
        ];
        append_sec(w_rec, 1, types[..]);
        let funcs: u8[4] = [3, 0, 1, 3];
        append_sec(w_rec, 3, funcs[..]);
        var exps: u8[>..] = [1];
        push_name(exps, "go"); exps.push(0x00); exps.push(2);
        append_sec(w_rec, 7, exps[..]);
        let elems: u8[6] = [1, 0x03, 0x00, 2, 0, 1];
        append_sec(w_rec, 9, elems[..]);
        let f0: u8[4] = [0, 0xD2, 1, 0x0B];
        let f1: u8[4] = [0, 0x41, 33, 0x0B];
        let f2: u8[8] = [0, 0xD2, 0, 0x14, 2, 0x14, 3, 0x0B]; // ref.func 0; call_ref 2; call_ref 3
        var csec: u8[>..] = [3];
        append_body(csec, f0[..]);
        append_body(csec, f1[..]);
        append_body(csec, f2[..]);
        append_sec(w_rec, 10, csec[..]);
        let empty: gosling::Val[0] = [];
        let vi, ti, vj, tj = run_parity_i32(w_rec[..], "go", empty[..], lim);
        sub.assert_true(ti == gosling::TrapCode.None && tj == gosling::TrapCode.None && vi == 33 && vj == 33, "rec mutual equiv == 33");

        // Subtyping: type 0 = sub () -> (ref null 0); type 1 = sub 0 () -> (ref 0) (covariant non-null!)
        // Invalid attempt extending final type 0 (0x4F) must be rejected.
        var bad_fin: u8[>..] = [];
        push_wasm_hdr(bad_fin);
        let tf: u8[14] = [
            2,
            0x4F, 0, 0x60, 0, 1, 0x7F,
            0x50, 1, 0, 0x60, 0, 1, 0x7F,
        ];
        append_sec(bad_fin, 1, tf[..]);
        var mf = gosling::Module { .. };
        sub.assert_ne(gosling::parse_module(mf, bad_fin[..], lim), gosling::WasmError.Ok, "reject sub of final type");
    };

    t.run("SBX-H5: passive table.init resolves ELEM_GLOBAL_FLAG and charges bulk fuel") { sub =>
        var wasm: u8[>..] = [];
        push_wasm_hdr(wasm);
        let types: u8[5] = [1, 0x60, 0, 1, 0x7F];
        append_sec(wasm, 1, types[..]);
        // Import immutable funcref global 0 ("env"."g") so passive elem can reference `global.get 0`
        var imp: u8[>..] = [1];
        push_name(imp, "env"); push_name(imp, "g");
        imp.push(0x03); imp.push(0x70); imp.push(0x00);
        append_sec(wasm, 2, imp[..]);
        let funcs: u8[3] = [2, 0, 0];
        append_sec(wasm, 3, funcs[..]);
        let tbls: u8[4] = [1, 0x70, 0x00, 8];
        append_sec(wasm, 4, tbls[..]);
        var exps: u8[>..] = [1];
        push_name(exps, "go"); exps.push(0x00); exps.push(1);
        append_sec(wasm, 7, exps[..]);
        // Passive elem 0 (flags=5: passive with exprs): 1 expr = (global.get 0; end)
        let elems: u8[7] = [1, 0x05, 0x70, 1, 0x23, 0, 0x0B];
        append_sec(wasm, 9, elems[..]);
        let b0: u8[4] = [0, 0x41, 55, 0x0B];
        // b1: table.init 0 0 (dst=0, src=0, n=1); call_indirect type=0 tbl=0 (idx=0)
        let b1: u8[17] = [0, 0x41, 0, 0x41, 0, 0x41, 1, 0xFC, 12, 0, 0, 0x41, 0, 0x11, 0, 0, 0x0B];
        var csec: u8[>..] = [2];
        append_body(csec, b0[..]);
        append_body(csec, b1[..]);
        append_sec(wasm, 10, csec[..]);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..], lim), gosling::WasmError.Ok, "parse passive table.init");
        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod, lim), gosling::TrapCode.None, "inst");
        inst.globals[0] = 0; // imported funcref -> func 0
        let empty: gosling::Val[0] = [];
        let ri, ti = gosling::call(inst, mod, "go", empty[..]);
        sub.assert_true(ti == gosling::TrapCode.None && gosling::as_i32(ri[0]) == 55, "interp passive table.init global.get == 55");
        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_true(gosling::jit_compile_module(jit, mod), "jit compile");
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_j, mod, lim), gosling::TrapCode.None, "inst jit");
        inst_j.globals[0] = 0;
        let rj, tj = gosling::jit_call(inst_j, mod, jit, "go", empty[..]);
        sub.assert_true(tj == gosling::TrapCode.None && gosling::as_i32(rj[0]) == 55, "jit passive table.init global.get == 55");
    };
}

// ---- 4. Sandbox Arena, Mem64 Grow, WASI Sig, Core Math & VFS Regressions ---

fn test_sandbox_wasi_and_math_regressions(t: lit::T&) {
    t.run("SBX-H1: ext_mem_bytes and ext_tbl_elems compact in-place with zero dead-space leak") { sub =>
        var inst = gosling::Instance { .. };
        for mi in 6 as u32 {
            sub.assert_true(gosling::inst_init_memory(inst, mi, 1, 64, true, 64), "init mem");
        }
        // Alternating grow on mem4 and mem5 10 times each -> exact total bytes == (11 + 11) * 65536!
        for _ in 10 {
            sub.assert_true(gosling::inst_memory_grow(inst, 4, 1) >= 0, "grow mem4");
            sub.assert_true(gosling::inst_memory_grow(inst, 5, 1) >= 0, "grow mem5");
        }
        sub.assert_eq(inst.ext_mem_bytes.len, 22 * 65536, "zero dead bytes in ext_mem_bytes");

        for ti in 6 as u32 {
            sub.assert_true(gosling::inst_init_table(inst, ti, gosling::ValType.FuncRef, 4, 128, true, 128), "init tbl");
        }
        for _ in 10 {
            sub.assert_true(gosling::inst_table_grow(inst, 4, 4, 0xFFFFFFFF) >= 0, "grow tbl4");
            sub.assert_true(gosling::inst_table_grow(inst, 5, 4, 0xFFFFFFFF) >= 0, "grow tbl5");
        }
        sub.assert_eq(inst.ext_tbl_elems.len, 88, "zero dead elems in ext_tbl_elems");
    };

    t.run("SBX-H2: MemoryGrow64 yields StepKind.MemoryGrow when intercept_grow is true") { sub =>
        var wasm: u8[>..] = [];
        push_wasm_hdr(wasm);
        let types: u8[6] = [1, 0x60, 1, 0x7E, 1, 0x7E];
        append_sec(wasm, 1, types[..]);
        let funcs: u8[2] = [1, 0];
        append_sec(wasm, 3, funcs[..]);
        let mems: u8[4] = [1, 0x05, 1, 4]; // memory64 min=1 max=4
        append_sec(wasm, 5, mems[..]);
        var exps: u8[>..] = [1];
        push_name(exps, "g"); exps.push(0x00); exps.push(0);
        append_sec(wasm, 7, exps[..]);
        let body: u8[6] = [0, 0x20, 0, 0x40, 0, 0x0B];
        var csec: u8[>..] = [1];
        append_body(csec, body[..]);
        append_sec(wasm, 10, csec[..]);

        let lim = gosling::SandboxLimits { max_memory_pages: 4, initial_fuel: 100000, enable_fuel: true, .. };
        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..], lim), gosling::WasmError.Ok, "parse mem64 grow");
        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod, lim), gosling::TrapCode.None, "inst mem64");
        var exec = gosling::ExecState { intercept_grow: true, .. };
        let a2: gosling::Val[1] = [gosling::val_u64(2)];
        let ft, tr_b = gosling::begin_export_call(inst, mod, "g", a2[..], exec);
        sub.assert_eq(tr_b, gosling::TrapCode.None, "begin");
        let ev = gosling::step(inst, mod, exec);
        sub.assert_eq(ev.kind, gosling::StepKind.MemoryGrow, "intercepted mem64 grow");
        sub.assert_true(ev.grow_is_mem64 && ev.grow_delta64 == 2, "grow_is_mem64 & delta64 == 2");
        gosling::complete_memory_grow_event(inst, ev);
        let ev2 = gosling::step(inst, mod, exec);
        sub.assert_eq(ev2.kind, gosling::StepKind.Done, "done after grow");
        let res, tr_f = gosling::finish_export_call(inst, mod, ft, 0);
        sub.assert_true(tr_f == gosling::TrapCode.None && res[0].bits == 1, "prev pages == 1");
    };

    t.run("SBX-H3: WASI import signature mismatch & typed HostRouter rejection") { sub =>
        // Malicious module imports wasi_snapshot_preview1.fd_write as () -> (funcref)
        var wasm: u8[>..] = [];
        push_wasm_hdr(wasm);
        let types: u8[5] = [1, 0x60, 0, 1, 0x70];
        append_sec(wasm, 1, types[..]);
        var imp: u8[>..] = [1];
        push_name(imp, "wasi_snapshot_preview1");
        push_name(imp, "fd_write");
        imp.push(0x00); imp.push(0);
        append_sec(wasm, 2, imp[..]);
        let funcs: u8[2] = [1, 0];
        append_sec(wasm, 3, funcs[..]);
        var exps: u8[>..] = [1];
        push_name(exps, "forge"); exps.push(0x00); exps.push(1);
        append_sec(wasm, 7, exps[..]);
        let b: u8[4] = [0, 0x10, 0, 0x0B];
        var csec: u8[>..] = [1];
        append_body(csec, b[..]);
        append_sec(wasm, 10, csec[..]);

        let lim = gosling::SandboxLimits { initial_fuel: 100000, enable_fuel: true, .. };
        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..], lim), gosling::WasmError.Ok, "parse forged import");
        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod, lim), gosling::TrapCode.None, "inst");
        let empty: gosling::Val[0] = [];
        let _, tr = gosling::call(inst, mod, "forge", empty[..]);
        sub.assert_eq(tr, gosling::TrapCode.IncompatibleImportType, "WASI rejects mismatched signature");

        // Typed HostRouter also rejects signature mismatch
        var router = gosling::HostRouter { .. };
        let exp_p: gosling::ValType[1] = [gosling::ValType.I32];
        let exp_r: gosling::ValType[1] = [gosling::ValType.I32];
        sub.assert_true(
            gosling::host_router_register_typed(router, "wasi_snapshot_preview1", "fd_write", 1, exp_p[..], exp_r[..]),
            "register typed route",
        );
        var btbl = gosling::HostBindingTable { .. };
        let cnt, all_b = gosling::bind_module_imports(router, mod, btbl);
        sub.assert_true(cnt == 0 && !all_b, "typed router refuses signature mismatch");
    };

    t.run("SBX-H7 & SBX-M1: core/math boundary arithmetic and WASI/VFS hygiene") { sub =>
        let i64_min: i64 = (0x8000000000000000 as! i64);
        let i64_max: i64 = 0x7FFFFFFFFFFFFFFF;
        let i32_min: i32 = (0x80000000 as! i32);
        let i32_max: i32 = 0x7FFFFFFF;
        sub.assert_eq(core::ct_min_i64(i64_min, i64_max), i64_min, "ct_min_i64 extremes");
        sub.assert_eq(core::ct_max_i64(i64_min, i64_max), i64_max, "ct_max_i64 extremes");
        sub.assert_eq(core::ct_min_i32(i32_min, i32_max), i32_min, "ct_min_i32 extremes");
        sub.assert_eq(core::ct_max_i32(i32_min, i32_max), i32_max, "ct_max_i32 extremes");
        sub.assert_eq(core::ct_abs_i64(i64_min), i64_min, "ct_abs_i64(I64_MIN) wraps without abort");
        let mc = core::mul_checked_i64(i64_min, 1);
        sub.assert_true(!mc.overflow && mc.value == i64_min, "mul_checked_i64(I64_MIN, 1)");

        var inst = gosling::Instance { .. };
        sub.assert_true(gosling::init_memory(inst.mem, 1, 1, true, 1), "init mem");
        sub.assert_true(!gosling::wasi_add_arg(inst.wasi, "a\0b"), "reject NUL in arg");
        sub.assert_true(!gosling::wasi_add_env(inst.wasi, "K=V\0X"), "reject NUL in env");

        // Preopen + reject "." and "./x" + transactional path_open when FD table full
        let dfd, ok_d = gosling::vfs_add_preopen_dir(inst, "/app");
        sub.assert_true(ok_d, "preopen /app");
        sub.assert_true(!gosling::vfs_add_file(inst, dfd, ".", "x", false), "reject dot");
        sub.assert_true(!gosling::vfs_add_file(inst, dfd, "./x.txt", "x", false), "reject ./x.txt");
        sub.assert_true(gosling::vfs_add_file(inst, dfd, "keep.txt", "precious", false), "add keep.txt");

        // Fill all 32 open_fds slots
        sub.assert_true(gosling::guest_write_bytes(inst, 64, "keep.txt"), "stage path");
        for _ in 32 {
            let e = gosling::wasi_path_open(
                inst.vfs, inst.mem, dfd, 0, 64, 8, 0, gosling::WASI_RIGHT_FD_READ, 0, 0, 128,
            );
            sub.assert_eq(e, gosling::WASI_ERRNO_SUCCESS, "fill open_fd slot");
        }
        // Attempt O_TRUNC open when FD table is full -> MUST fail NOSPC and NOT truncate keep.txt!
        let e_full = gosling::wasi_path_open(
            inst.vfs, inst.mem, dfd, 0, 64, 8,
            gosling::WASI_OFLAG_TRUNC as! i32,
            gosling::WASI_RIGHT_FD_WRITE, 0, 0, 128,
        );
        sub.assert_eq(e_full, gosling::WASI_ERRNO_NOSPC, "full fd table == NOSPC");
        let after, ok_a = gosling::vfs_read_file(inst, dfd, "keep.txt");
        sub.assert_true(ok_a && after == "precious", "keep.txt NOT truncated on failed open");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling Security, Soundness & Audit Regression Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. JIT Bounds-Check, Hoist & Fuel Regressions", test_jit_security_regressions);
    lit::run_case(runner, "2. Compiler, Control-Flow, Throw Fuel & Reuse Regressions", test_compiler_and_fuel_regressions);
    lit::run_case(runner, "3. Wasm 3.0 Type Soundness, Rec Groups, Subtyping & Passive Init", test_wasm3_soundness_and_completeness);
    lit::run_case(runner, "4. Sandbox Arena, Mem64 Grow, WASI Sig, Core Math & VFS", test_sandbox_wasi_and_math_regressions);
    let ok = lit::finish(runner);
    assert(ok);
}
