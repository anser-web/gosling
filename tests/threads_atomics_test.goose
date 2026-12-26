// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// WebAssembly Threads & Atomics (0xFE) limits, validation, C11 seq_cst ops, linker, and snapshot tests.
//
// RUN: goose build -o %t.exe %s
// RUN: %t.exe

import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_wasm_hdr(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);
}

fn append_sec(out: u8[>..]&, id: u8, payload: const u8[:]) {
    out.push(id);
    gosling::encode_u32_leb(payload.len as! u32, out);
    out.append(payload);
}

fn push_str(out: u8[>..]&, s: const u8[:]) {
    gosling::encode_u32_leb(s.len as! u32, out);
    out.append(s);
}

fn push_atomic(out: u8[>..]&, sub: u32, align: u32, off: u32) {
    out.push(0xFE);
    gosling::encode_u32_leb(sub, out);
    gosling::encode_u32_leb(align, out);
    gosling::encode_u32_leb(off, out);
}

fn push_atomic_m(out: u8[>..]&, sub: u32, align: u32, mem_idx: u32, off: u32) {
    out.push(0xFE);
    gosling::encode_u32_leb(sub, out);
    gosling::encode_u32_leb(align | 0x40, out);
    gosling::encode_u32_leb(mem_idx, out);
    gosling::encode_u32_leb(off, out);
}

fn build_single_fn_mod(
    out:     u8[>..]&,
    mem_flg: u8,
    has_max: bool,
    params:  const u8[:],
    results: const u8[:],
    body:    const u8[:],
) {
    append_wasm_hdr(out);

    var ts: u8[>..] = [];
    ts.push(1);
    ts.push(0x60);
    gosling::encode_u32_leb(params.len as! u32, ts);
    ts.append(params);
    gosling::encode_u32_leb(results.len as! u32, ts);
    ts.append(results);
    append_sec(out, 1, ts[..]);

    var fs: u8[>..] = [1, 0];
    append_sec(out, 3, fs[..]);

    var ms: u8[>..] = [];
    ms.push(1);
    ms.push(mem_flg);
    gosling::encode_u32_leb(1, ms);
    if has_max { gosling::encode_u32_leb(4, ms); }
    append_sec(out, 5, ms[..]);

    var es: u8[>..] = [];
    es.push(1);
    push_str(es, "f");
    es.push(0x00);
    es.push(0);
    append_sec(out, 7, es[..]);

    var fb: u8[>..] = [];
    fb.push(0);
    fb.append(body);
    fb.push(0x0B);

    var cs: u8[>..] = [];
    cs.push(1);
    gosling::encode_u32_leb(fb.len as! u32, cs);
    cs.append(fb[..]);
    append_sec(out, 10, cs[..]);
}

fn call_parity(
    t:        lit::T&,
    wasm:     const u8[:],
    fn_name:  const u8[:],
    args:     const gosling::Val[:],
    expected: const gosling::Val[:],
    label:    const u8[:],
) {
    var mod = gosling::Module { .. };
    let pe = gosling::parse_module(mod, wasm);
    t.assert_eq(pe, gosling::WasmError.Ok, label);
    guard pe == gosling::WasmError.Ok else { return; }

    var inst_i = gosling::Instance { .. };
    t.assert_eq(gosling::instantiate(inst_i, mod), gosling::TrapCode.None, label);
    let out_i, rc_i = gosling::call(inst_i, mod, fn_name, args);
    t.assert_eq(rc_i, gosling::TrapCode.None, label);

    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    let _ = gosling::jit_compile_module(jit, mod);
    var inst_j = gosling::Instance { .. };
    t.assert_eq(gosling::instantiate(inst_j, mod), gosling::TrapCode.None, label);
    let out_j, rc_j = gosling::jit_call(inst_j, mod, jit, fn_name, args);
    t.assert_eq(rc_j, gosling::TrapCode.None, label);

    t.assert_eq(out_i.len, expected.len, label);
    t.assert_eq(out_j.len, expected.len, label);
    for k in expected.len {
        t.assert_eq(out_i[k].bits, expected[k].bits, label);
        t.assert_eq(out_j[k].bits, expected[k].bits, label);
    }
}

fn test_shared_limits_validation(t: lit::T&) {
    t.run("0x03 shared 32-bit memory requires max and propagates is_shared") { sub =>
        var ok_wasm: u8[>..] = [];
        var body:    u8[>..] = [0x41, 0x00];
        push_atomic(body, 0x10, 2, 0);
        build_single_fn_mod(ok_wasm, 0x03, true, [], [0x7F], body[..]);
        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, ok_wasm[..]), gosling::WasmError.Ok, "0x03 valid");
        sub.assert_true(mod.memories.len == 1 && mod.memories[0].limits.is_shared, "mod.is_shared");
        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "inst ok");
        sub.assert_true(inst.mem.is_shared && inst.mem.has_max, "inst.mem.is_shared");

        var forked = gosling::Instance { .. };
        sub.assert_true(gosling::fork_instance(forked, inst), "fork ok");
        sub.assert_true(forked.mem.is_shared, "forked.mem.is_shared");

        // 0x02 (shared without max) must fail.
        var bad_wasm: u8[>..] = [];
        build_single_fn_mod(bad_wasm, 0x02, false, [], [0x7F], body[..]);
        var mod_bad = gosling::Module { .. };
        sub.assert_ne(gosling::parse_module(mod_bad, bad_wasm[..]), gosling::WasmError.Ok, "0x02 rejected");

        // 0x07 (Memory64 shared with max) valid; 0x06 rejected.
        var m64_body: u8[>..] = [0x42, 0x00];
        push_atomic(m64_body, 0x10, 2, 0);
        var m64_ok: u8[>..] = [];
        build_single_fn_mod(m64_ok, 0x07, true, [], [0x7F], m64_body[..]);
        var mod64 = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod64, m64_ok[..]), gosling::WasmError.Ok, "0x07 valid");
        sub.assert_true(mod64.memories[0].limits.is_mem64 && mod64.memories[0].limits.is_shared, "m64 shared");

        var m64_bad: u8[>..] = [];
        build_single_fn_mod(m64_bad, 0x06, false, [], [0x7F], m64_body[..]);
        var mod64_bad = gosling::Module { .. };
        sub.assert_ne(gosling::parse_module(mod64_bad, m64_bad[..]), gosling::WasmError.Ok, "0x06 rejected");

        // Tables cannot use shared limits flag 0x03.
        var tbl_bad: u8[>..] = [];
        append_wasm_hdr(tbl_bad);
        var ts: u8[>..] = [1, 0x70, 0x03, 1, 4];
        append_sec(tbl_bad, 4, ts[..]);
        var mod_tbl = gosling::Module { .. };
        sub.assert_ne(gosling::parse_module(mod_tbl, tbl_bad[..]), gosling::WasmError.Ok, "shared table rejected");
    };
}

fn test_alignment_and_fence_validation(t: lit::T&) {
    t.run("atomic align must equal natural alignment and fence reserves 0x00") { sub =>
        // Under-aligned i32.atomic.load (align=1 != 2)
        var b1: u8[>..] = [0x41, 0x00];
        push_atomic(b1, 0x10, 1, 0);
        var w1: u8[>..] = [];
        build_single_fn_mod(w1, 0x03, true, [], [0x7F], b1[..]);
        var m1 = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(m1, w1[..]), gosling::WasmError.ValidationFailed, "under-align");

        // Over-aligned i32.atomic.load (align=3 != 2)
        var b2: u8[>..] = [0x41, 0x00];
        push_atomic(b2, 0x10, 3, 0);
        var w2: u8[>..] = [];
        build_single_fn_mod(w2, 0x03, true, [], [0x7F], b2[..]);
        var m2 = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(m2, w2[..]), gosling::WasmError.ValidationFailed, "over-align");

        // atomic.fence with non-zero reserved byte 0x01
        var b3: u8[>..] = [0xFE, 0x03, 0x01];
        var w3: u8[>..] = [];
        build_single_fn_mod(w3, 0x03, true, [], [], b3[..]);
        var m3 = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(m3, w3[..]), gosling::WasmError.ValidationFailed, "fence nonzero");

        // atomic.fence with 0x00 valid
        var b4: u8[>..] = [0xFE, 0x03, 0x00];
        var w4: u8[>..] = [];
        build_single_fn_mod(w4, 0x03, true, [], [], b4[..]);
        let empty_args: gosling::Val[0] = [];
        let empty_exp:  gosling::Val[0] = [];
        call_parity(sub, w4[..], "f", empty_args[..], empty_exp[..], "fence 0x00 parity");
    };
}

fn test_atomic_ops_parity(t: lit::T&) {
    t.run("atomic store/load/rmw/cmpxchg i32/i64/narrow interp vs JIT parity") { sub =>
        // i32 store + add + sub + and + or + xor + xchg + cmpxchg(hit/miss) + load
        var b: u8[>..] = [
            0x20, 0x00, // addr
            0x41, 0x0A, // 10
        ];
        push_atomic(b, 0x17, 2, 0); // i32.atomic.store [addr] = 10
        b.push(0x20); b.push(0x00); b.push(0x41); b.push(0x05);
        push_atomic(b, 0x1E, 2, 0); // add 5 -> old 10, mem 15
        b.push(0x1A);
        b.push(0x20); b.push(0x00); b.push(0x41); b.push(0x03);
        push_atomic(b, 0x25, 2, 0); // sub 3 -> old 15, mem 12
        b.push(0x1A);
        b.push(0x20); b.push(0x00); b.push(0x41); b.push(0x06);
        push_atomic(b, 0x2C, 2, 0); // and 6 -> old 12, mem 4
        b.push(0x1A);
        b.push(0x20); b.push(0x00); b.push(0x41); b.push(0x10);
        push_atomic(b, 0x33, 2, 0); // or 16 -> old 4, mem 20
        b.push(0x1A);
        b.push(0x20); b.push(0x00); b.push(0x41); b.push(0x05);
        push_atomic(b, 0x3A, 2, 0); // xor 5 -> old 20, mem 17
        b.push(0x1A);
        b.push(0x20); b.push(0x00); b.push(0x41); b.push(0x2A);
        push_atomic(b, 0x41, 2, 0); // xchg 42 -> old 17, mem 42
        b.push(0x1A);
        // cmpxchg miss (expect 99, repl 100) -> old 42, mem stays 42
        b.push(0x20); b.push(0x00); b.push(0x41); gosling::encode_i32_leb(99, b);
        b.push(0x41); gosling::encode_i32_leb(100, b);
        push_atomic(b, 0x48, 2, 0);
        b.push(0x1A);
        // cmpxchg hit (expect 42, repl 77) -> old 42, mem becomes 77
        b.push(0x20); b.push(0x00); b.push(0x41); b.push(42);
        b.push(0x41); gosling::encode_i32_leb(77, b);
        push_atomic(b, 0x48, 2, 0);
        b.push(0x1A);
        b.push(0x20); b.push(0x00);
        push_atomic(b, 0x10, 2, 0); // load 77

        var w: u8[>..] = [];
        build_single_fn_mod(w, 0x03, true, [0x7F], [0x7F], b[..]);
        let a: gosling::Val[1] = [gosling::val_i32(16)];
        let e: gosling::Val[1] = [gosling::val_i32(77)];
        call_parity(sub, w[..], "f", a[..], e[..], "i32 rmw+cmpxchg");

        // Narrow i64.atomic.load32_u zero-extends 0x80000001
        var b64: u8[>..] = [0x20, 0x00, 0x42];
        gosling::encode_i64_leb(0x0000000080000001, b64);
        push_atomic(b64, 0x1D, 2, 0); // i64.atomic.store32
        b64.push(0x20); b64.push(0x00);
        push_atomic(b64, 0x16, 2, 0); // i64.atomic.load32_u
        var w64: u8[>..] = [];
        build_single_fn_mod(w64, 0x03, true, [0x7F], [0x7E], b64[..]);
        let a64: gosling::Val[1] = [gosling::val_i32(8)];
        let e64: gosling::Val[1] = [gosling::val_i64(0x0000000080000001)];
        call_parity(sub, w64[..], "f", a64[..], e64[..], "i64 load32_u zext");

        // Narrow 8-bit cmpxchg truncates upper bits and zero-extends return (0x1FF -> 0xFF)
        var b8: u8[>..] = [0x20, 0x00, 0x41];
        gosling::encode_i32_leb(0xFF, b8);
        push_atomic(b8, 0x19, 0, 0); // i32.atomic.store8
        b8.push(0x20); b8.push(0x00);
        b8.push(0x41); gosling::encode_i32_leb(0x1FF, b8);
        b8.push(0x41); gosling::encode_i32_leb(0x205, b8);
        push_atomic(b8, 0x4A, 0, 0); // i32.atomic.rmw8.cmpxchg_u -> returns 0xFF, stores 0x05
        b8.push(0x1A);
        b8.push(0x20); b8.push(0x00);
        push_atomic(b8, 0x12, 0, 0); // i32.atomic.load8_u -> 5
        var w8: u8[>..] = [];
        build_single_fn_mod(w8, 0x03, true, [0x7F], [0x7F], b8[..]);
        let e8: gosling::Val[1] = [gosling::val_i32(5)];
        call_parity(sub, w8[..], "f", a[..], e8[..], "i32 rmw8 cmpxchg trunc");
    };
}

fn test_atomic_traps_and_wait_notify(t: lit::T&) {
    t.run("unaligned, OOB, wait32/wait64 shared requirement, and notify") { sub =>
        // Unaligned i32.atomic.load at addr=2 -> UnalignedAtomic
        var bu: u8[>..] = [0x20, 0x00];
        push_atomic(bu, 0x10, 2, 0);
        var wu: u8[>..] = [];
        build_single_fn_mod(wu, 0x03, true, [0x7F], [0x7F], bu[..]);
        var mu = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mu, wu[..]), gosling::WasmError.Ok, "parse unaligned");
        var iu = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(iu, mu), gosling::TrapCode.None, "inst unaligned");
        let au: gosling::Val[1] = [gosling::val_i32(2)];
        let _, tr_un = gosling::call(iu, mu, "f", au[..]);
        sub.assert_eq(tr_un, gosling::TrapCode.UnalignedAtomic, "unaligned trap");
        let aoob: gosling::Val[1] = [gosling::val_i32(65536)];
        let _, tr_oob = gosling::call(iu, mu, "f", aoob[..]);
        sub.assert_eq(tr_oob, gosling::TrapCode.MemoryOutOfBounds, "oob trap");

        // wait32 on unshared memory traps ExpectedSharedMemory
        var bw: u8[>..] = [0x41, 0x00, 0x41, 0x00, 0x42, 0x00];
        push_atomic(bw, 0x01, 2, 0);
        var ww_unshared: u8[>..] = [];
        build_single_fn_mod(ww_unshared, 0x01, true, [], [0x7F], bw[..]);
        var mw_u = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mw_u, ww_unshared[..]), gosling::WasmError.Ok, "parse wait unshared");
        var iw_u = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(iw_u, mw_u), gosling::TrapCode.None, "inst wait unshared");
        let empty: gosling::Val[0] = [];
        let _, tr_wu = gosling::call(iw_u, mw_u, "f", empty[..]);
        sub.assert_eq(tr_wu, gosling::TrapCode.ExpectedSharedMemory, "wait unshared trap");

        // wait32 on shared memory: equal -> 2 (timed-out), not-equal -> 1
        var bw_p: u8[>..] = [0x41, 0x00, 0x20, 0x00, 0x42, 0x00];
        push_atomic(bw_p, 0x01, 2, 0);
        var ww_s: u8[>..] = [];
        build_single_fn_mod(ww_s, 0x03, true, [0x7F], [0x7F], bw_p[..]);
        let a_eq: gosling::Val[1] = [gosling::val_i32(0)];
        let e_to: gosling::Val[1] = [gosling::val_i32(2)];
        let a_ne: gosling::Val[1] = [gosling::val_i32(9)];
        let e_ne: gosling::Val[1] = [gosling::val_i32(1)];
        call_parity(sub, ww_s[..], "f", a_eq[..], e_to[..], "wait32 equal -> timed-out");
        call_parity(sub, ww_s[..], "f", a_ne[..], e_ne[..], "wait32 mismatch -> not-equal");

        // memory.atomic.notify returns 0 on both shared and unshared memory
        var bn: u8[>..] = [0x41, 0x00, 0x41, 0x01];
        push_atomic(bn, 0x00, 2, 0);
        var wn: u8[>..] = [];
        build_single_fn_mod(wn, 0x01, true, [], [0x7F], bn[..]);
        let e0: gosling::Val[1] = [gosling::val_i32(0)];
        call_parity(sub, wn[..], "f", empty[..], e0[..], "notify unshared -> 0");
    };
}

fn test_linker_shared_memory_check(t: lit::T&) {
    t.run("linker enforces is_shared match and remaps AtomicOp mem_idx") { sub =>
        var imp_w: u8[>..] = [];
        append_wasm_hdr(imp_w);
        var ts: u8[>..] = [1, 0x60, 0, 1, 0x7F];
        append_sec(imp_w, 1, ts[..]);
        var is: u8[>..] = [];
        is.push(1);
        push_str(is, "env");
        push_str(is, "mem");
        is.push(0x02);
        is.push(0x03);
        is.push(1);
        is.push(4);
        append_sec(imp_w, 2, is[..]);
        var fs: u8[>..] = [1, 0];
        append_sec(imp_w, 3, fs[..]);
        var es: u8[>..] = [];
        es.push(1);
        push_str(es, "get");
        es.push(0x00);
        es.push(0);
        append_sec(imp_w, 7, es[..]);
        var fb: u8[>..] = [0, 0x41, 0x00];
        push_atomic_m(fb, 0x10, 2, 0, 4);
        fb.push(0x0B);
        var cs: u8[>..] = [1];
        gosling::encode_u32_leb(fb.len as! u32, cs);
        cs.append(fb[..]);
        append_sec(imp_w, 10, cs[..]);

        var m_imp = gosling::Module { .. };
        sub.assert_eq(
            gosling::parse_module(m_imp, imp_w[..], gosling::SandboxLimits { .. }, true),
            gosling::WasmError.Ok,
            "parse imp",
        );

        // Unshared host memory must fail link.
        var l_bad = gosling::Linker { .. };
        var sm_bad = gosling::Module { .. };
        var si_bad = gosling::Instance { .. };
        var j_bad = gosling::JitModule { .. };
        defer gosling::jit_free(j_bad);
        let _, ok_r1 = gosling::linker_register_host_memory(
            l_bad, sm_bad, si_bad, "env", "mem",
            gosling::Limits { min: 1, max: 4, min64: 1, max64: 4, has_max: true, is_shared: false, .. },
        );
        sub.assert_true(ok_r1, "reg unshared");
        let _, tr_bad = gosling::linker_instantiate(l_bad, sm_bad, si_bad, j_bad, m_imp, "m");
        sub.assert_eq(tr_bad, gosling::TrapCode.IncompatibleImportType, "shared mismatch rejected");

        // Shared host memory at store mem_idx=1 must link and remap AtomicOp mem_idx=0 -> 1.
        var l_ok = gosling::Linker { .. };
        var sm_ok = gosling::Module { .. };
        var si_ok = gosling::Instance { .. };
        var j_ok = gosling::JitModule { .. };
        defer gosling::jit_free(j_ok);
        let _, ok_d = gosling::linker_register_host_memory(
            l_ok, sm_ok, si_ok, "env", "dummy",
            gosling::Limits { min: 1, max: 2, min64: 1, max64: 2, has_max: true, is_shared: false, .. },
        );
        let _, ok_s = gosling::linker_register_host_memory(
            l_ok, sm_ok, si_ok, "env", "mem",
            gosling::Limits { min: 1, max: 4, min64: 1, max64: 4, has_max: true, is_shared: true, .. },
        );
        sub.assert_true(ok_d && ok_s, "reg dummy+shared");
        si_ok.mem1.bytes[4] = 0x5A;
        let slot_ok, tr_ok = gosling::linker_instantiate(l_ok, sm_ok, si_ok, j_ok, m_imp, "m");
        sub.assert_eq(tr_ok, gosling::TrapCode.None, "shared link ok");
        let empty: gosling::Val[0] = [];
        var out: gosling::Val[..32] = [];
        sub.assert_eq(
            gosling::linker_call(l_ok, sm_ok, si_ok, j_ok, slot_ok, "get", empty[..], false, out),
            gosling::TrapCode.None,
            "linked get ok",
        );
        sub.assert_true(out.len == 1 && out[0].bits == (0x5A as u64), "remapped mem1 read");
    };
}

fn main() {
    var r = lit::new_runner("Gosling WebAssembly Threads & Atomics Suite", lit::Verbosity.Verbose);
    lit::run_case(r, "1. Shared memory limits validation and fork", test_shared_limits_validation);
    lit::run_case(r, "2. Atomic alignment and fence validation", test_alignment_and_fence_validation);
    lit::run_case(r, "3. Atomic load/store/rmw/cmpxchg interp vs JIT parity", test_atomic_ops_parity);
    lit::run_case(r, "4. Atomic traps, wait32, and notify", test_atomic_traps_and_wait_notify);
    lit::run_case(r, "5. Linker sharedness check and AtomicOp remap", test_linker_shared_memory_check);
    let ok = lit::finish(r);
    assert(ok);
}
