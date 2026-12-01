// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// Comprehensive bad-path, adversarial O(n) linearity, prefix-truncation, and
// post-trap instance-recovery verification suite for gosling.
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_sec(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

// Builds a valid Wasm function with `depth` nested blocks where each block emits
// `br_per_block` conditional branches targeting the outermost block (`depth - 1 - i`)
// plus a branch to itself, stressing `patch_fixups` (must stay strictly O(N)).
fn build_fixup_storm_wasm(depth: i64, br_per_block: i64, out: u8[>..]&) {
    if out.len > 0 { out.clear(); }
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);
    let types: u8[5] = [1, 0x60, 0, 1, 0x7F];
    append_sec(out, 1, types[..]);
    let funcs: u8[2] = [1, 0];
    append_sec(out, 3, funcs[..]);
    let exp: u8[5] = [1, 1, 'f', 0x00, 0];
    append_sec(out, 7, exp[..]);

    var body: u8[>..] = [];
    body.push(0); // 0 local decls
    for i in depth {
        body.push(0x02); body.push(0x40); // block (void)
        for _ in br_per_block {
            // i32.const 0; br_if i (targets outermost block)
            body.push(0x41); body.push(0);
            body.push(0x0D); gosling::encode_u32_leb(i as! u32, body);
        }
        // i32.const 0; br_if 0 (targets current block)
        body.push(0x41); body.push(0);
        body.push(0x0D); body.push(0);
    }
    for _ in depth {
        body.push(0x0B); // end block
    }
    body.push(0x41); body.push(42); // i32.const 42
    body.push(0x0B); // end function

    var csec: u8[>..] = [];
    csec.push(1);
    gosling::encode_u32_leb(body.len as! u32, csec);
    csec.append(body[..]);
    append_sec(out, 10, csec[..]);
}

// Builds a module with `n_exports` distinct exports (and optionally a trailing duplicate).
fn build_many_exports_wasm(n_exports: i64, add_dup: bool, out: u8[>..]&) {
    if out.len > 0 { out.clear(); }
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);
    let types: u8[4] = [1, 0x60, 0, 0];
    append_sec(out, 1, types[..]);
    let funcs: u8[2] = [1, 0];
    append_sec(out, 3, funcs[..]);

    var esec: u8[>..] = [];
    let total = n_exports + (if add_dup { 1 } else { 0 });
    gosling::encode_u32_leb(total as! u32, esec);
    var name_buf: u8[..32] = [];
    for i in n_exports {
        name_buf.clear();
        name_buf.append("exp_");
        format(name_buf, i);
        gosling::encode_u32_leb(name_buf.len as! u32, esec);
        esec.append(name_buf[..]);
        esec.push(0x00); esec.push(0);
    }
    if add_dup {
        esec.push(5); esec.append("exp_0");
        esec.push(0x00); esec.push(0);
    }
    append_sec(out, 7, esec[..]);

    let csec: u8[4] = [1, 2, 0, 0x0B];
    append_sec(out, 10, csec[..]);
}

fn test_adversarial_linearity_and_limits(t: lit::T&) {
    t.run("Adversarial O(n) patch_fixups storm & 400-level nesting") { sub =>
        var small_wasm: u8[>..] = [];
        var large_wasm: u8[>..] = [];
        build_fixup_storm_wasm(40, 4, small_wasm);
        build_fixup_storm_wasm(400, 4, large_wasm);

        var mod = gosling::Module { .. };
        var inst = gosling::Instance { .. };
        let empty: gosling::Val[..1] = [];

        // Warm-up
        sub.assert_eq(gosling::parse_module(mod, small_wasm[..]), gosling::WasmError.Ok, "40-deep storm validates");
        sub.assert_eq(gosling::parse_module(mod, large_wasm[..]), gosling::WasmError.Ok, "400-deep storm validates");
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "400-deep storm instantiates");
        let res, tr = gosling::call(inst, mod, "f", empty[..]);
        sub.assert_eq(tr, gosling::TrapCode.None, "400-deep storm executes");
        sub.assert_eq(gosling::as_i32(res[0]), 42, "returns 42 after 400 nested blocks");

        // Timing ratio check: 10x larger storm (400 vs 40 blocks, 2000 vs 200 fixups) must stay linear
        let t0 = clock_ns();
        for _ in 10 {
            let _ = gosling::parse_module(mod, small_wasm[..]);
        }
        let t1 = clock_ns();
        for _ in 10 {
            let _ = gosling::parse_module(mod, large_wasm[..]);
        }
        let t2 = clock_ns();
        let small_ns = max(t1 - t0, 1);
        let large_ns = max(t2 - t1, 1);
        // Quadratic would be ~100x; linear should be ~10-20x (generous ceiling 45x for CI jitter)
        sub.assert_eq(large_ns < small_ns * 45, true, "patch_fixups scales linearly (not O(B*F))");

        // Enforces max_control_depth ceiling
        let tight = gosling::SandboxLimits { max_control_depth: 64, .. };
        sub.assert_eq(gosling::parse_module(mod, large_wasm[..], tight),
            gosling::WasmError.ValidationFailed, "rejects nesting above max_control_depth");
    };

    t.run("500 unique exports Bloom-filtered parse & duplicate detection") { sub =>
        var ok_wasm:  u8[>..] = [];
        var dup_wasm: u8[>..] = [];
        build_many_exports_wasm(500, false, ok_wasm);
        build_many_exports_wasm(500, true, dup_wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, ok_wasm[..]), gosling::WasmError.Ok, "500 unique exports parse");
        let exp, found = gosling::find_export(mod, "exp_499");
        sub.assert_eq(found && exp.index == 0, true, "find_export locates exp_499 via hash");
        sub.assert_eq(gosling::parse_module(mod, dup_wasm[..]),
            gosling::WasmError.DuplicateExport, "501st duplicate export rejected");
    };

    t.run("Huge local count overflow & malformed binary rejections") { sub =>
        var mod = gosling::Module { .. };
        let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];

        // Local declaration count = 0xFFFFFFFF (must reject cleanly without OOM or overflow)
        var huge_loc: u8[>..] = [];
        huge_loc.append(hdr[..]);
        let t_sec: u8[4] = [1, 0x60, 0, 0];
        let f_sec: u8[2] = [1, 0];
        append_sec(huge_loc, 1, t_sec[..]);
        append_sec(huge_loc, 3, f_sec[..]);
        let c_sec: u8[10] = [1, 8, 1, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x7F, 0x0B];
        append_sec(huge_loc, 10, c_sec[..]);
        sub.assert_eq(gosling::parse_module(mod, huge_loc[..]),
            gosling::WasmError.InvalidCodeBody, "huge local count rejected");

        // Invalid UTF-8 in export name (0xFF 0xFE)
        var bad_utf8: u8[>..] = [];
        bad_utf8.append(hdr[..]);
        append_sec(bad_utf8, 1, t_sec[..]);
        append_sec(bad_utf8, 3, f_sec[..]);
        let e_bad: u8[6] = [1, 2, 0xFF, 0xFE, 0x00, 0];
        append_sec(bad_utf8, 7, e_bad[..]);
        let c_ok: u8[4] = [1, 2, 0, 0x0B];
        append_sec(bad_utf8, 10, c_ok[..]);
        sub.assert_eq(gosling::parse_module(mod, bad_utf8[..]),
            gosling::WasmError.InvalidUtf8, "invalid UTF-8 export rejected");

        // Memory alignment > natural alignment (i32.load align=3 > log2(4)=2)
        var bad_align: u8[>..] = [];
        bad_align.append(hdr[..]);
        let t_r: u8[5] = [1, 0x60, 0, 1, 0x7F];
        let m_s: u8[4] = [1, 0x01, 1, 1];
        append_sec(bad_align, 1, t_r[..]);
        append_sec(bad_align, 3, f_sec[..]);
        append_sec(bad_align, 5, m_s[..]);
        let c_al: u8[9] = [1, 7, 0, 0x41, 0, 0x28, 3, 0, 0x0B];
        append_sec(bad_align, 10, c_al[..]);
        sub.assert_eq(gosling::parse_module(mod, bad_align[..]),
            gosling::WasmError.ValidationFailed, "excessive load alignment rejected");

        // DataCount mismatch (DataCount=2, actual Data segments=0)
        var bad_dc: u8[>..] = [];
        bad_dc.append(hdr[..]);
        append_sec(bad_dc, 1, t_sec[..]);
        append_sec(bad_dc, 3, f_sec[..]);
        let dc_s: u8[1] = [2];
        append_sec(bad_dc, 12, dc_s[..]);
        append_sec(bad_dc, 10, c_ok[..]);
        sub.assert_eq(gosling::parse_module(mod, bad_dc[..]),
            gosling::WasmError.SectionSizeMismatch, "DataCount mismatch rejected");

        // Regression for fuzzer-found peephole empty-IR (-1 == 0-1) crash on first instruction:
        // f64.add, i32.xor, and br_if with mod.ir.len == 0
        var pe_f64: u8[>..] = [];
        pe_f64.append(hdr[..]);
        let tf64: u8[7] = [1, 0x60, 2, 0x7C, 0x7C, 1, 0x7C];
        append_sec(pe_f64, 1, tf64[..]);
        append_sec(pe_f64, 3, f_sec[..]);
        let cf64: u8[9] = [1, 7, 0, 0x20, 0, 0x20, 1, 0xA0, 0x0B];
        append_sec(pe_f64, 10, cf64[..]);
        sub.assert_eq(gosling::parse_module(mod, pe_f64[..]), gosling::WasmError.Ok, "f64.add at ir_len=0 ok");

        var pe_xor: u8[>..] = [];
        pe_xor.append(hdr[..]);
        let ti32: u8[7] = [1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F];
        append_sec(pe_xor, 1, ti32[..]);
        append_sec(pe_xor, 3, f_sec[..]);
        let cxor: u8[9] = [1, 7, 0, 0x20, 0, 0x20, 1, 0x73, 0x0B];
        append_sec(pe_xor, 10, cxor[..]);
        sub.assert_eq(gosling::parse_module(mod, pe_xor[..]), gosling::WasmError.Ok, "i32.xor at ir_len=0 ok");

        var pe_br: u8[>..] = [];
        pe_br.append(hdr[..]);
        let tbr: u8[5] = [1, 0x60, 1, 0x7F, 0];
        append_sec(pe_br, 1, tbr[..]);
        append_sec(pe_br, 3, f_sec[..]);
        let cbr: u8[8] = [1, 6, 0, 0x20, 0, 0x0D, 0, 0x0B];
        append_sec(pe_br, 10, cbr[..]);
        sub.assert_eq(gosling::parse_module(mod, pe_br[..]), gosling::WasmError.Ok, "br_if at ir_len=0 ok");
    };
}

fn test_prefix_truncation_sweep(t: lit::T&) {
    t.run("Every truncated prefix of a complete module fails cleanly without panic") { sub =>
        var full: u8[>..] = [];
        build_fixup_storm_wasm(8, 2, full);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, full[..]), gosling::WasmError.Ok, "full module valid");

        for k in full.len {
            let err = gosling::parse_module(mod, full[0..k]);
            sub.assert_eq(err != gosling::WasmError.Ok, true, "truncated prefix rejected");
        }
    };
}

fn build_trap_recovery_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types:
    //   0: (i32, i32) -> i32
    //   1: (f64) -> i32
    //   2: (i32) -> i32
    //   3: () -> ()
    let types: u8[20] = [
        4,
        0x60, 2, 0x7F, 0x7F, 1, 0x7F,
        0x60, 1, 0x7C, 1, 0x7F,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 0, 0,
    ];
    append_sec(out, 1, types[..]);

    // Functions:
    //   0: ok_add(a, b) -> a + b        (type 0)
    //   1: div_s(a, b) -> a / b         (type 0)
    //   2: trunc_f64(x) -> i32          (type 1)
    //   3: oob_wrap(addr) -> i32.load offset=8 (type 2)
    //   4: ind_call(idx) -> call_indirect type 2 table 0 (type 2)
    //   5: recurse() -> recurse()       (type 3)
    let funcs: u8[7] = [6, 0, 0, 1, 2, 2, 3];
    append_sec(out, 3, funcs[..]);

    // Table 0: funcref min=2 max=2, slot 0 initialized to f0 (type 0 != type 2!), slot 1 uninitialized
    let tbl: u8[5] = [1, 0x70, 0x01, 2, 2];
    append_sec(out, 4, tbl[..]);
    let mem: u8[4] = [1, 0x01, 1, 1];
    append_sec(out, 5, mem[..]);

    var exp: u8[>..] = [];
    exp.push(6);
    exp.push(6); exp.append("ok_add"); exp.push(0x00); exp.push(0);
    exp.push(5); exp.append("div_s"); exp.push(0x00); exp.push(1);
    exp.push(9); exp.append("trunc_f64"); exp.push(0x00); exp.push(2);
    exp.push(8); exp.append("oob_wrap"); exp.push(0x00); exp.push(3);
    exp.push(8); exp.append("ind_call"); exp.push(0x00); exp.push(4);
    exp.push(7); exp.append("recurse"); exp.push(0x00); exp.push(5);
    append_sec(out, 7, exp[..]);

    let elem: u8[7] = [1, 0, 0x41, 0, 0x0B, 1, 0];
    append_sec(out, 9, elem[..]);

    var csec: u8[>..] = [];
    csec.push(6);
    // f0: ok_add
    csec.push(7); csec.push(0); csec.push(0x20); csec.push(0); csec.push(0x20); csec.push(1); csec.push(0x6A); csec.push(0x0B);
    // f1: div_s
    csec.push(7); csec.push(0); csec.push(0x20); csec.push(0); csec.push(0x20); csec.push(1); csec.push(0x6D); csec.push(0x0B);
    // f2: trunc_f64 (i32.trunc_f64_s = 0xAA)
    csec.push(5); csec.push(0); csec.push(0x20); csec.push(0); csec.push(0xAA); csec.push(0x0B);
    // f3: oob_wrap: local.get 0; i32.load align=2 offset=8
    csec.push(7); csec.push(0); csec.push(0x20); csec.push(0); csec.push(0x28); csec.push(2); csec.push(8); csec.push(0x0B);
    // f4: ind_call(idx): i32.const 1; local.get 0; call_indirect type=2 tbl=0
    csec.push(9); csec.push(0); csec.push(0x41); csec.push(1); csec.push(0x20); csec.push(0);
    csec.push(0x11); csec.push(2); csec.push(0); csec.push(0x0B);
    // f5: recurse(): call 5; end
    csec.push(4); csec.push(0); csec.push(0x10); csec.push(5); csec.push(0x0B);
    append_sec(out, 10, csec[..]);
}

fn assert_instance_healthy(sub: lit::T&, inst: gosling::Instance&, mod: const gosling::Module&) {
    gosling::set_fuel(inst, 100000);
    let a: gosling::Val[2] = [gosling::val_i32(20), gosling::val_i32(22)];
    let r, tr = gosling::call(inst, mod, "ok_add", a[..]);
    sub.assert_eq(tr, gosling::TrapCode.None, "instance remains healthy after trap");
    sub.assert_eq(gosling::as_i32(r[0]), 42, "ok_add(20, 22) == 42 after trap");
}

fn test_runtime_traps_and_recovery(t: lit::T&) {
    t.run("All runtime traps fail closed and leave Instance reusable") { sub =>
        var wasm: u8[>..] = [];
        build_trap_recovery_wasm(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "trap suite parses");

        let lim = gosling::SandboxLimits { max_call_depth: 32, initial_fuel: 100000, enable_fuel: true, .. };
        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod, lim), gosling::TrapCode.None, "instantiates");

        // 1. Divide by zero
        let div0: gosling::Val[2] = [gosling::val_i32(10), gosling::val_i32(0)];
        let _, tr1 = gosling::call(inst, mod, "div_s", div0[..]);
        sub.assert_eq(tr1, gosling::TrapCode.IntegerDivideByZero, "div by zero traps");
        assert_instance_healthy(sub, inst, mod);

        // 2. INT32_MIN / -1 overflow
        let ovf: gosling::Val[2] = [gosling::val_i32(-2147483647 - 1), gosling::val_i32(-1)];
        let _, tr2 = gosling::call(inst, mod, "div_s", ovf[..]);
        sub.assert_eq(tr2, gosling::TrapCode.IntegerOverflow, "INT32_MIN / -1 traps overflow");
        assert_instance_healthy(sub, inst, mod);

        // 3. NaN -> i32 invalid conversion & 1e20 -> i32 overflow
        let nan_a: gosling::Val[1] = [gosling::Val { kind: gosling::ValType.F64, bits: 0x7FF8000000000000, bits_hi: 0 }];
        let _, tr3 = gosling::call(inst, mod, "trunc_f64", nan_a[..]);
        sub.assert_eq(tr3, gosling::TrapCode.InvalidConversionToInteger, "NaN trunc traps");
        assert_instance_healthy(sub, inst, mod);

        let big_a: gosling::Val[1] = [gosling::val_f64(1.0e20)];
        let _, tr4 = gosling::call(inst, mod, "trunc_f64", big_a[..]);
        sub.assert_eq(tr4, gosling::TrapCode.IntegerOverflow, "1e20 trunc traps overflow");
        assert_instance_healthy(sub, inst, mod);

        // 4. u32 wrap-around OOB memory access (0xFFFFFFFC + 8 = 0x100000004, must NOT wrap to 4!)
        let wrap_a: gosling::Val[1] = [gosling::val_u32(0xFFFFFFFC)];
        let _, tr5 = gosling::call(inst, mod, "oob_wrap", wrap_a[..]);
        sub.assert_eq(tr5, gosling::TrapCode.MemoryOutOfBounds, "u32 wrap-around load traps OOB");
        assert_instance_healthy(sub, inst, mod);

        // 5. call_indirect type mismatch, uninitialized element, and table OOB
        let i0: gosling::Val[1] = [gosling::val_i32(0)];
        let _, tr6 = gosling::call(inst, mod, "ind_call", i0[..]);
        sub.assert_eq(tr6, gosling::TrapCode.IndirectCallTypeMismatch, "slot 0 type mismatch traps");
        assert_instance_healthy(sub, inst, mod);

        let i1: gosling::Val[1] = [gosling::val_i32(1)];
        let _, tr7 = gosling::call(inst, mod, "ind_call", i1[..]);
        sub.assert_eq(tr7, gosling::TrapCode.UninitializedElement, "slot 1 null traps");
        assert_instance_healthy(sub, inst, mod);

        let i9: gosling::Val[1] = [gosling::val_i32(9)];
        let _, tr8 = gosling::call(inst, mod, "ind_call", i9[..]);
        sub.assert_eq(tr8, gosling::TrapCode.TableOutOfBounds, "slot 9 traps table OOB");
        assert_instance_healthy(sub, inst, mod);

        // 6. Infinite recursion traps CallStackExhausted
        let empty: gosling::Val[..1] = [];
        let _, tr9 = gosling::call(inst, mod, "recurse", empty[..]);
        sub.assert_eq(tr9, gosling::TrapCode.CallStackExhausted, "infinite recursion traps call stack");
        assert_instance_healthy(sub, inst, mod);
    };
}

fn main() {
    var runner = lit::new_runner("Gosling Bad-Path & Adversarial O(n) Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Adversarial O(n) Validation & Limits", test_adversarial_linearity_and_limits);
    lit::run_case(runner, "2. Exhaustive Prefix Truncation Sweep", test_prefix_truncation_sweep);
    lit::run_case(runner, "3. Runtime Traps & Post-Trap Recovery", test_runtime_traps_and_recovery);
    let ok = lit::finish(runner);
    assert(ok);
}
