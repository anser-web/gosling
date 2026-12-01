// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -o %t.exe %s
// RUN: %t.exe
// Verifies strict W3C Section 3 type validation (including polymorphic unreachable
// stacks), multi-table operations, ExternRefTable generational handles, shared
// imported globals, and extended frames (>256 locals).
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_section(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

fn add_type(mod: gosling::Module&, params: const gosling::ValType[:], results: const gosling::ValType[:]) -> u32 {
    let ps = mod.type_vals.len as! u32;
    for i in params.len { mod.type_vals.push(params[i]); }
    let rs = mod.type_vals.len as! u32;
    for i in results.len { mod.type_vals.push(results[i]); }
    let idx = mod.types.len as! u32;
    mod.types.push(gosling::FuncType {
        param_start:  ps,
        param_len:    params.len as! u16,
        result_start: rs,
        result_len:   results.len as! u16,
    });
    return idx;
}

fn add_func_body(mod: gosling::Module&, type_idx: u32, code: const u8[:]) {
    let off = mod.raw_wasm.len as! u32;
    mod.raw_wasm.append(code);
    mod.funcs.push(gosling::FunctionBody {
        type_idx: type_idx,
        code_off: off,
        code_len: code.len as! u32,
        ..
    });
}

fn validate_single_fn(
    params:  const gosling::ValType[:],
    results: const gosling::ValType[:],
    code:    const u8[:],
) -> gosling::WasmError {
    var mod = gosling::Module { .. };
    let t0 = add_type(mod, params, results);
    add_func_body(mod, t0, code);
    return gosling::validate_module(mod);
}

fn test_strict_w3c_type_validation(t: lit::T&) {
    let empty:   gosling::ValType[..1] = [];
    let one_i32: gosling::ValType[1]   = [gosling::ValType.I32];
    let one_i64: gosling::ValType[1]   = [gosling::ValType.I64];
    let one_fr:  gosling::ValType[1]   = [gosling::ValType.FuncRef];

    t.run("Rejects concrete operand, return, stack height, and control mismatches") { sub =>
        // i64.const 1; i32.const 2; i32.add; end -> TypeValidationFailed
        let bad_add: u8[6] = [0x42, 0x01, 0x41, 0x02, 0x6A, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], bad_add[..]),
            gosling::WasmError.TypeValidationFailed, "i32.add rejects i64 operand");

        // f64.const 0; end in () -> i32
        let bad_ret: u8[10] = [0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], bad_ret[..]),
            gosling::WasmError.TypeValidationFailed, "wrong return type rejected");

        // i32.const 1; i32.const 2; end in () -> i32 (leftover value on stack)
        let extra_val: u8[5] = [0x41, 0x01, 0x41, 0x02, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], extra_val[..]),
            gosling::WasmError.TypeValidationFailed, "leftover value on end rejected");

        // i32.const 1; if (result i32) i32.const 1 else i64.const 2 end; end
        let bad_if: u8[11] = [0x41, 0x01, 0x04, 0x7F, 0x41, 0x01, 0x05, 0x42, 0x02, 0x0B, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], bad_if[..]),
            gosling::WasmError.TypeValidationFailed, "mismatched else type rejected");

        // i32.const 1; block; drop; end; end (underflow across block boundary)
        let underflow_blk: u8[7] = [0x41, 0x01, 0x02, 0x40, 0x1A, 0x0B, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], underflow_blk[..]),
            gosling::WasmError.TypeValidationFailed, "drop cannot cross block boundary");

        // block (result i32) block (result i64) i32.const 0 br_table 0 1 end drop i32.const 0 end end
        let bad_brt: u8[15] = [
            0x02, 0x7F, 0x02, 0x7E, 0x41, 0x00, 0x0E, 0x01, 0x00, 0x01, 0x0B, 0x1A, 0x41, 0x00, 0x0B,
        ];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], bad_brt[..]),
            gosling::WasmError.TypeValidationFailed, "br_table mismatched target types rejected");

        // i32.const 1; i64.const 2; i32.const 1; select; end
        let bad_sel: u8[8] = [0x41, 0x01, 0x42, 0x02, 0x41, 0x01, 0x1B, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], bad_sel[..]),
            gosling::WasmError.TypeValidationFailed, "untyped select mismatched operands rejected");

        // ref.null func; ref.null func; i32.const 1; select; end (untyped select forbids ref types)
        let bad_sel_ref: u8[8] = [0xD0, 0x70, 0xD0, 0x70, 0x41, 0x01, 0x1B, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_fr[..], bad_sel_ref[..]),
            gosling::WasmError.TypeValidationFailed, "untyped select forbids funcref");

        // ref.null func; ref.null func; i32.const 1; select (result funcref); end (typed select allowed)
        let ok_sel_ref: u8[10] = [0xD0, 0x70, 0xD0, 0x70, 0x41, 0x01, 0x1C, 0x01, 0x70, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_fr[..], ok_sel_ref[..]),
            gosling::WasmError.Ok, "typed select accepts funcref");
    };

    t.run("Enforces polymorphic unreachable stacks and catches concrete dead-code type errors") { sub =>
        // unreachable; i32.add; end -> () -> i32 (valid: pops two polymorphic values, pushes i32)
        let ok_poly: u8[3] = [0x00, 0x6A, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], ok_poly[..]),
            gosling::WasmError.Ok, "polymorphic unreachable i32.add validates");

        // unreachable; i64.const 1; i32.add; end -> () -> i32 (invalid: concrete i64 fed to i32.add)
        let bad_dead: u8[5] = [0x00, 0x42, 0x01, 0x6A, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i32[..], bad_dead[..]),
            gosling::WasmError.TypeValidationFailed, "concrete type mismatch after unreachable rejected");

        // unreachable; i32.const 5; end -> () -> i64 (invalid: concrete i32 returned for i64)
        let bad_dead_ret: u8[4] = [0x00, 0x41, 0x05, 0x0B];
        sub.assert_eq(validate_single_fn(empty[..], one_i64[..], bad_dead_ret[..]),
            gosling::WasmError.TypeValidationFailed, "concrete wrong return after unreachable rejected");

        // local.set / global.set / call argument type mismatches
        var mod = gosling::Module { .. };
        let t_i32 = add_type(mod, one_i32[..], empty[..]);
        mod.globals.push(gosling::GlobalItem {
            global_type: gosling::GlobalType { val_type: gosling::ValType.I32, is_mut: true },
            init_val:    gosling::val_i32(0),
            ..
        });
        let bad_lset: u8[5] = [0x42, 0x01, 0x21, 0x00, 0x0B];
        add_func_body(mod, t_i32, bad_lset[..]);
        sub.assert_eq(gosling::validate_module(mod), gosling::WasmError.TypeValidationFailed,
            "local.set rejects i64 into i32 param");

        var mod2 = gosling::Module { .. };
        let t_v = add_type(mod2, empty[..], empty[..]);
        mod2.globals.push(gosling::GlobalItem {
            global_type: gosling::GlobalType { val_type: gosling::ValType.I32, is_mut: true },
            init_val:    gosling::val_i32(0),
            ..
        });
        let bad_gset: u8[5] = [0x42, 0x01, 0x24, 0x00, 0x0B];
        add_func_body(mod2, t_v, bad_gset[..]);
        sub.assert_eq(gosling::validate_module(mod2), gosling::WasmError.TypeValidationFailed,
            "global.set rejects i64 into i32 global");

        var mod3 = gosling::Module { .. };
        let t_a = add_type(mod3, empty[..], empty[..]);
        let t_b = add_type(mod3, one_i32[..], empty[..]);
        let bad_call: u8[5] = [0x42, 0x01, 0x10, 0x01, 0x0B];
        let noop_b:   u8[1] = [0x0B];
        add_func_body(mod3, t_a, bad_call[..]);
        add_func_body(mod3, t_b, noop_b[..]);
        sub.assert_eq(gosling::validate_module(mod3), gosling::WasmError.TypeValidationFailed,
            "call rejects i64 for i32 parameter");
    };
}

fn build_multi_table_module(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types:
    //   0: (i32) -> i32
    //   1: (i32, i32) -> i32
    //   2: () -> i32
    //   3: (i32, externref) -> externref
    let types: u8[22] = [
        4,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 2, 0x7F, 0x7F, 1, 0x7F,
        0x60, 0, 1, 0x7F,
        0x60, 2, 0x7F, 0x6F, 1, 0x6F,
    ];
    append_section(out, 1, types[..]);

    // Functions (6):
    //   0: f_add10 (type 0)
    //   1: f_mul3  (type 0)
    //   2: call_t1 (type 1)
    //   3: copy_1_to_0 (type 2)
    //   4: grow_t2 (type 0)
    //   5: set_get_t2 (type 3)
    let funcs: u8[7] = [6, 0, 0, 1, 2, 0, 3];
    append_section(out, 3, funcs[..]);

    // Tables (3):
    //   0: funcref min=2 max=8
    //   1: funcref min=2 max=8
    //   2: externref min=2 max=8
    let tbls: u8[13] = [
        3,
        0x70, 0x01, 2, 8,
        0x70, 0x01, 2, 8,
        0x6F, 0x01, 2, 8,
    ];
    append_section(out, 4, tbls[..]);

    // Exports: call_t1 (2), copy_1_to_0 (3), grow_t2 (4), set_get_t2 (5)
    var exp: u8[>..] = [];
    exp.push(4);
    exp.push(7); exp.append("call_t1"); exp.push(0x00); exp.push(2);
    exp.push(11); exp.append("copy_1_to_0"); exp.push(0x00); exp.push(3);
    exp.push(7); exp.append("grow_t2"); exp.push(0x00); exp.push(4);
    exp.push(10); exp.append("set_get_t2"); exp.push(0x00); exp.push(5);
    append_section(out, 7, exp[..]);

    // Element section: 1 active segment for table 1 (flags=2, tbl=1, offset=0, elemkind=0, funcs=[0, 1])
    let elem: u8[10] = [1, 2, 1, 0x41, 0, 0x0B, 0x00, 2, 0, 1];
    append_section(out, 9, elem[..]);

    // Code section (6 bodies)
    var code: u8[>..] = [];
    code.push(6);
    // f0: local.get 0; i32.const 10; i32.add; end
    code.push(7); code.push(0); code.push(0x20); code.push(0); code.push(0x41); code.push(10); code.push(0x6A); code.push(0x0B);
    // f1: local.get 0; i32.const 3; i32.mul; end
    code.push(7); code.push(0); code.push(0x20); code.push(0); code.push(0x41); code.push(3); code.push(0x6C); code.push(0x0B);
    // f2 (call_t1(idx, x)): local.get 1; local.get 0; call_indirect type=0 table=1; end
    code.push(9); code.push(0); code.push(0x20); code.push(1); code.push(0x20); code.push(0);
    code.push(0x11); code.push(0); code.push(1); code.push(0x0B);
    // f3 (copy_1_to_0): i32.const 0; i32.const 0; i32.const 2; table.copy dst=0 src=1;
    //                   i32.const 7; i32.const 1; call_indirect type=0 table=0; end
    code.push(19); code.push(0);
    code.push(0x41); code.push(0); code.push(0x41); code.push(0); code.push(0x41); code.push(2);
    code.push(0xFC); code.push(14); code.push(0); code.push(1);
    code.push(0x41); code.push(7); code.push(0x41); code.push(1);
    code.push(0x11); code.push(0); code.push(0); code.push(0x0B);
    // f4 (grow_t2(delta)): ref.null extern; local.get 0; table.grow 2; drop; table.size 2; end
    code.push(13); code.push(0);
    code.push(0xD0); code.push(0x6F); code.push(0x20); code.push(0);
    code.push(0xFC); code.push(15); code.push(2);
    code.push(0x1A);
    code.push(0xFC); code.push(16); code.push(2); code.push(0x0B);
    // f5 (set_get_t2(idx, h)): local.get 0; local.get 1; table.set 2; local.get 0; table.get 2; end
    code.push(12); code.push(0);
    code.push(0x20); code.push(0); code.push(0x20); code.push(1); code.push(0x26); code.push(2);
    code.push(0x20); code.push(0); code.push(0x25); code.push(2); code.push(0x0B);

    append_section(out, 10, code[..]);
}

fn test_multi_table_and_externref(t: lit::T&) {
    t.run("Multi-table call_indirect, cross-table copy, grow/size, and ExternRefTable handles") { sub =>
        var wasm: u8[>..] = [];
        build_multi_table_module(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "multi-table parses");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "multi-table instantiates");

        let a0: gosling::Val[2] = [gosling::val_i32(0), gosling::val_i32(5)];
        let r0, tr0 = gosling::call(inst, mod, "call_t1", a0[..]);
        sub.assert_eq(tr0, gosling::TrapCode.None, "call_t1(0, 5) succeeds");
        sub.assert_eq(gosling::as_i32(r0[0]), 15, "table 1 slot 0: 5 + 10 = 15");

        let a1: gosling::Val[2] = [gosling::val_i32(1), gosling::val_i32(7)];
        let r1, tr1 = gosling::call(inst, mod, "call_t1", a1[..]);
        sub.assert_eq(tr1, gosling::TrapCode.None, "call_t1(1, 7) succeeds");
        sub.assert_eq(gosling::as_i32(r1[0]), 21, "table 1 slot 1: 7 * 3 = 21");

        let empty_v: gosling::Val[..1] = [];
        let rc, trc = gosling::call(inst, mod, "copy_1_to_0", empty_v[..]);
        sub.assert_eq(trc, gosling::TrapCode.None, "cross-table copy 1 -> 0 succeeds");
        sub.assert_eq(gosling::as_i32(rc[0]), 21, "table 0 slot 1 after copy: 7 * 3 = 21");

        let ag: gosling::Val[1] = [gosling::val_i32(3)];
        let rg, trg = gosling::call(inst, mod, "grow_t2", ag[..]);
        sub.assert_eq(trg, gosling::TrapCode.None, "table.grow/size on table 2 succeeds");
        sub.assert_eq(gosling::as_i32(rg[0]), 5, "table 2 grew from 2 to 5");

        // Generational ExternRefTable handle round-trip through Wasm table 2
        var refs = gosling::ExternRefTable { .. };
        let h1, ok_a1 = gosling::externref_alloc(refs, 0xCAFEBABE);
        let h2, ok_a2 = gosling::externref_alloc(refs, 0x12345678);
        sub.assert_eq(ok_a1 && ok_a2 && h1 != h2, true, "allocates distinct handles");

        let set_args: gosling::Val[2] = [
            gosling::val_i32(4),
            gosling::Val { kind: gosling::ValType.ExternRef, bits: h1, bits_hi: 0 },
        ];
        let rref, tr_ref = gosling::call(inst, mod, "set_get_t2", set_args[..]);
        sub.assert_eq(tr_ref, gosling::TrapCode.None, "table.set/get externref on table 2 succeeds");
        let got_h = rref[0].bits as! u32;
        sub.assert_eq(got_h, h1, "externref handle preserved verbatim");
        let tag1, ok_g1 = gosling::externref_get(refs, got_h);
        sub.assert_eq(ok_g1 && tag1 == 0xCAFEBABE, true, "host tag resolved from returned handle");

        sub.assert_eq(gosling::externref_free(refs, h1), true, "frees h1");
        let _, ok_stale = gosling::externref_get(refs, h1);
        sub.assert_eq(ok_stale, false, "freed handle rejected");

        let h3, ok_a3 = gosling::externref_alloc(refs, 0xDEADBEEF);
        sub.assert_eq(ok_a3 && h3 != h1, true, "reused slot bumps generation");
        let _, ok_old = gosling::externref_get(refs, h1);
        sub.assert_eq(ok_old, false, "stale generation handle still rejected after reuse");
        let tag3, ok_g3 = gosling::externref_get(refs, h3);
        sub.assert_eq(ok_g3 && tag3 == 0xDEADBEEF, true, "new generation handle resolves");
    };
}

fn test_import_globals(t: lit::T&) {
    t.run("instantiate_with_globals binds imported globals and validates types") { sub =>
        var wasm: u8[>..] = [];
        let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        wasm.append(hdr[..]);

        let types: u8[5] = [1, 0x60, 0, 1, 0x7F];
        append_section(wasm, 1, types[..]);

        // Import 2 globals: env.base (i32 immut), env.counter (i32 mut)
        var imp: u8[>..] = [];
        imp.push(2);
        imp.push(3); imp.append("env"); imp.push(4); imp.append("base"); imp.push(0x03); imp.push(0x7F); imp.push(0x00);
        imp.push(3); imp.append("env"); imp.push(7); imp.append("counter"); imp.push(0x03); imp.push(0x7F); imp.push(0x01);
        append_section(wasm, 2, imp[..]);

        let funcs: u8[2] = [1, 0];
        append_section(wasm, 3, funcs[..]);

        // Internal global 2 initialized from global.get 0 (env.base)
        let globs: u8[6] = [1, 0x7F, 0x00, 0x23, 0, 0x0B];
        append_section(wasm, 6, globs[..]);

        var exp: u8[>..] = [];
        exp.push(1);
        exp.push(7); exp.append("get_sum"); exp.push(0x00); exp.push(0);
        append_section(wasm, 7, exp[..]);

        // get_sum(): global.get 0 + global.get 1 + global.get 2
        var csec: u8[>..] = [];
        csec.push(1); csec.push(10); csec.push(0);
        csec.push(0x23); csec.push(0); csec.push(0x23); csec.push(1); csec.push(0x6A);
        csec.push(0x23); csec.push(2); csec.push(0x6A); csec.push(0x0B);
        append_section(wasm, 10, csec[..]);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "import globals module parses");

        var inst = gosling::Instance { .. };
        let bad_g: gosling::Val[2] = [gosling::val_i64(1), gosling::val_i32(2)];
        sub.assert_eq(gosling::instantiate_with_globals(inst, mod, bad_g[..]),
            gosling::TrapCode.TypeMismatch, "mismatched import global type rejected");

        let good_g: gosling::Val[2] = [gosling::val_i32(100), gosling::val_i32(23)];
        sub.assert_eq(gosling::instantiate_with_globals(inst, mod, good_g[..]),
            gosling::TrapCode.None, "instantiate_with_globals succeeds");

        let empty_v: gosling::Val[..1] = [];
        let res, tr = gosling::call(inst, mod, "get_sum", empty_v[..]);
        sub.assert_eq(tr, gosling::TrapCode.None, "get_sum succeeds");
        sub.assert_eq(gosling::as_i32(res[0]), 223, "100 + 23 + 100 = 223");
    };
}

fn test_extended_frame_over_256_locals(t: lit::T&) {
    t.run("Executes functions with >256 locals and cross-frame CallExt") { sub =>
        var wasm: u8[>..] = [];
        let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        wasm.append(hdr[..]);

        // Types:
        //   0: (i32) -> i32
        //   1: (i32, i32) -> i32
        let types: u8[12] = [2, 0x60, 1, 0x7F, 1, 0x7F, 0x60, 2, 0x7F, 0x7F, 1, 0x7F];
        append_section(wasm, 1, types[..]);

        // Functions:
        //   0: helper(x) -> x + 7
        //   1: big_fn(a, b) with 300 extra i32 locals (total 302 > 256)
        //   2: call_big(x) -> big_fn(x, 10)
        let funcs: u8[4] = [3, 0, 1, 0];
        append_section(wasm, 3, funcs[..]);

        var exp: u8[>..] = [];
        exp.push(2);
        exp.push(6); exp.append("big_fn"); exp.push(0x00); exp.push(1);
        exp.push(8); exp.append("call_big"); exp.push(0x00); exp.push(2);
        append_section(wasm, 7, exp[..]);

        var csec: u8[>..] = [];
        csec.push(3);

        // f0 (helper): local.get 0; i32.const 7; i32.add; end
        var b0: u8[>..] = [];
        b0.push(0); // 0 local groups
        b0.push(0x20); b0.push(0); b0.push(0x41); b0.push(7); b0.push(0x6A); b0.push(0x0B);
        gosling::encode_u32_leb(b0.len as! u32, csec);
        csec.append(b0[..]);

        // f1 (big_fn(a, b)): 1 local group of 300 i32s
        //   local 255 = a + b
        //   local 301 = local 255 * 2
        //   local 299 = helper(local 301) (via local.tee 299)
        //   return local 299 + local 0
        var b1: u8[>..] = [];
        b1.push(1); // 1 local decl group
        gosling::encode_u32_leb(300, b1); b1.push(0x7F);
        b1.push(0x20); b1.push(0);
        b1.push(0x20); b1.push(1);
        b1.push(0x6A);
        b1.push(0x21); gosling::encode_u32_leb(255, b1);
        b1.push(0x20); gosling::encode_u32_leb(255, b1);
        b1.push(0x41); b1.push(2); b1.push(0x6C);
        b1.push(0x21); gosling::encode_u32_leb(301, b1);
        b1.push(0x20); gosling::encode_u32_leb(301, b1);
        b1.push(0x10); b1.push(0); // call helper
        b1.push(0x22); gosling::encode_u32_leb(299, b1); // local.tee 299
        b1.push(0x20); b1.push(0);
        b1.push(0x6A);
        b1.push(0x0B);
        gosling::encode_u32_leb(b1.len as! u32, csec);
        csec.append(b1[..]);

        // f2 (call_big(x)): local.get 0; i32.const 10; call 1; end
        var b2: u8[>..] = [];
        b2.push(0);
        b2.push(0x20); b2.push(0); b2.push(0x41); b2.push(10); b2.push(0x10); b2.push(1); b2.push(0x0B);
        gosling::encode_u32_leb(b2.len as! u32, csec);
        csec.append(b2[..]);

        append_section(wasm, 10, csec[..]);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "302-local module parses");
        sub.assert_eq(mod.funcs[1].ext_locals, true, "big_fn uses ext_locals mode");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");

        let args1: gosling::Val[2] = [gosling::val_i32(5), gosling::val_i32(10)];
        let r1, tr1 = gosling::call(inst, mod, "big_fn", args1[..]);
        sub.assert_eq(tr1, gosling::TrapCode.None, "direct big_fn call succeeds");
        sub.assert_eq(gosling::as_i32(r1[0]), 42, "((5 + 10) * 2 + 7) + 5 = 42");

        let args2: gosling::Val[1] = [gosling::val_i32(5)];
        let r2, tr2 = gosling::call(inst, mod, "call_big", args2[..]);
        sub.assert_eq(tr2, gosling::TrapCode.None, "normal -> big_fn CallExt succeeds");
        sub.assert_eq(gosling::as_i32(r2[0]), 42, "caller_to_big(5) == 42");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling Spec Conformance & Multi-Table Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Strict W3C Section 3 Type Validation", test_strict_w3c_type_validation);
    lit::run_case(runner, "2. Multi-Table Operations & ExternRefTable", test_multi_table_and_externref);
    lit::run_case(runner, "3. Shared Imported Globals", test_import_globals);
    lit::run_case(runner, "4. Extended Frames (>256 Locals)", test_extended_frame_over_256_locals);
    let ok = lit::finish(runner);
    assert(ok);
}
