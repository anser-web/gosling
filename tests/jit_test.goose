// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// Verifies bit-exact Interp vs x86-64 Baseline JIT parity across arithmetic, f32/f64
// NaN semantics, memory bounds, br_table, recursive calls, traps, RUN_COLD bailouts,
// cooperative fuel yielding, custom Sans-IO HostCalls, MemoryGrow, and re-entrancy.
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_sec(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

// Builds a rich multi-function module covering all JIT fast & cold paths:
//   import 0: env.host_add(i32, i32) -> i32
//   f1 (fib):        recursive fib(n)
//   f2 (mem_arx):    i32 store/load + rotl + xor + shr_u + popcnt (RUN_COLD)
//   f3 (i64_math):   i64 add/mul/div_s/rem_s/shl/shr_u/clz/ctz
//   f4 (f64_loop):   f64 mul/add/sub/cmp + NaN branch check
//   f5 (br_tbl):     br_table dispatch (0->10, 1->20, default->30)
//   f6 (div_s):      i32.div_s(a, b) for div0 / overflow trap checks
//   f7 (oob_load):   i32.load offset=8(addr) for u32 wrap-around OOB check
//   f8 (host_loop):  n calls to env.host_add + fuel slicing
//   f9 (grow_mem):   memory.grow(delta)
//   f10 (helper):    x * 3 + 7 (for re-entrant Wasm -> Host -> Wasm)
fn build_jit_suite_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types:
    //   0: (i32, i32) -> i32
    //   1: (i32) -> i32
    //   2: (i64, i64) -> i64
    //   3: (f64, f64) -> i32
    let types: u8[25] = [
        4,
        0x60, 2, 0x7F, 0x7F, 1, 0x7F,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 2, 0x7E, 0x7E, 1, 0x7E,
        0x60, 2, 0x7C, 0x7C, 1, 0x7F,
        0,
    ];
    append_sec(out, 1, types[0..24]);

    var imp: u8[>..] = [];
    imp.push(1);
    imp.push(3); imp.append("env");
    imp.push(8); imp.append("host_add");
    imp.push(0x00); imp.push(0);
    append_sec(out, 2, imp[..]);

    // Functions 1..10
    let funcs: u8[11] = [10, 1, 1, 2, 3, 1, 0, 1, 1, 1, 1];
    append_sec(out, 3, funcs[..]);

    let mem: u8[4] = [1, 0x01, 1, 4];
    append_sec(out, 5, mem[..]);

    var exp: u8[>..] = [];
    exp.push(10);
    exp.push(3); exp.append("fib"); exp.push(0x00); exp.push(1);
    exp.push(7); exp.append("mem_arx"); exp.push(0x00); exp.push(2);
    exp.push(8); exp.append("i64_math"); exp.push(0x00); exp.push(3);
    exp.push(8); exp.append("f64_loop"); exp.push(0x00); exp.push(4);
    exp.push(6); exp.append("br_tbl"); exp.push(0x00); exp.push(5);
    exp.push(5); exp.append("div_s"); exp.push(0x00); exp.push(6);
    exp.push(8); exp.append("oob_load"); exp.push(0x00); exp.push(7);
    exp.push(9); exp.append("host_loop"); exp.push(0x00); exp.push(8);
    exp.push(8); exp.append("grow_mem"); exp.push(0x00); exp.push(9);
    exp.push(6); exp.append("helper"); exp.push(0x00); exp.push(10);
    append_sec(out, 7, exp[..]);

    var code: u8[>..] = [];
    code.push(10);

    // f1: fib(n)
    var b1: u8[>..] = [];
    b1.push(0);
    b1.push(0x20); b1.push(0); b1.push(0x41); b1.push(2); b1.push(0x48);
    b1.push(0x04); b1.push(0x7F);
    b1.push(0x20); b1.push(0);
    b1.push(0x05);
    b1.push(0x20); b1.push(0); b1.push(0x41); b1.push(1); b1.push(0x6B); b1.push(0x10); b1.push(1);
    b1.push(0x20); b1.push(0); b1.push(0x41); b1.push(2); b1.push(0x6B); b1.push(0x10); b1.push(1);
    b1.push(0x6A);
    b1.push(0x0B); b1.push(0x0B);
    gosling::encode_u32_leb(b1.len as! u32, code);
    code.append(b1[..]);

    // f2: mem_arx(n): store/load loop + rotl + xor + shr_u + popcnt (RUN_COLD bailout!)
    var b2: u8[>..] = [];
    b2.push(1); b2.push(2); b2.push(0x7F); // locals i=1, acc=2
    b2.push(0x03); b2.push(0x40);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(2); b2.push(0x74);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(0x55); b2.push(0x73);
    b2.push(0x41); b2.push(7); b2.push(0x77); // i32.rotl 7
    b2.push(0x36); b2.push(2); b2.push(0);
    b2.push(0x20); b2.push(2);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(2); b2.push(0x74);
    b2.push(0x28); b2.push(2); b2.push(0);
    b2.push(0x6A); b2.push(0x21); b2.push(2);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(1); b2.push(0x6A);
    b2.push(0x22); b2.push(1);
    b2.push(0x20); b2.push(0); b2.push(0x48); b2.push(0x0D); b2.push(0);
    b2.push(0x0B);
    b2.push(0x20); b2.push(2); b2.push(0x69); // i32.popcnt (cold bailout)
    b2.push(0x20); b2.push(2); b2.push(0x73); // xor with acc
    b2.push(0x0B);
    gosling::encode_u32_leb(b2.len as! u32, code);
    code.append(b2[..]);

    // f3: i64_math(a, b) = ((a / b) * 17 + (a % b)) ^ clz(a) ^ ctz(b)
    var b3: u8[>..] = [];
    b3.push(0);
    b3.push(0x20); b3.push(0); b3.push(0x20); b3.push(1); b3.push(0x7F); // i64.div_s
    b3.push(0x42); b3.push(17); b3.push(0x7E); // i64.mul 17
    b3.push(0x20); b3.push(0); b3.push(0x20); b3.push(1); b3.push(0x81); // i64.rem_s
    b3.push(0x7C); // i64.add
    b3.push(0x20); b3.push(0); b3.push(0x79); b3.push(0x85); // xor i64.clz(a)
    b3.push(0x20); b3.push(1); b3.push(0x7A); b3.push(0x85); // xor i64.ctz(b)
    b3.push(0x0B);
    gosling::encode_u32_leb(b3.len as! u32, code);
    code.append(b3[..]);

    // f4: f64_loop(a, b): returns (a < b) * 1 + (a <= b) * 2 + (a == b) * 4 + (a != b) * 8 + (int)(a * b + 1.5) * 16
    var b4: u8[>..] = [];
    b4.push(0);
    b4.push(0x20); b4.push(0); b4.push(0x20); b4.push(1); b4.push(0x63); // lt
    b4.push(0x20); b4.push(0); b4.push(0x20); b4.push(1); b4.push(0x65); b4.push(0x41); b4.push(2); b4.push(0x6C); b4.push(0x6A);
    b4.push(0x20); b4.push(0); b4.push(0x20); b4.push(1); b4.push(0x61); b4.push(0x41); b4.push(4); b4.push(0x6C); b4.push(0x6A);
    b4.push(0x20); b4.push(0); b4.push(0x20); b4.push(1); b4.push(0x62); b4.push(0x41); b4.push(8); b4.push(0x6C); b4.push(0x6A);
    b4.push(0x0B);
    gosling::encode_u32_leb(b4.len as! u32, code);
    code.append(b4[..]);

    // f5: br_tbl(x): block (result i32) { block { block { local.get 0; br_table 0 1 2 } i32.const 10; br 1 } i32.const 20; br 0 } ...
    var b5: u8[>..] = [];
    b5.push(0);
    b5.push(0x02); b5.push(0x7F);
    b5.push(0x02); b5.push(0x40);
    b5.push(0x02); b5.push(0x40);
    b5.push(0x20); b5.push(0);
    b5.push(0x0E); b5.push(2); b5.push(0); b5.push(1); b5.push(1);
    b5.push(0x0B);
    b5.push(0x41); b5.push(10); b5.push(0x0C); b5.push(1);
    b5.push(0x0B);
    b5.push(0x41); b5.push(20);
    b5.push(0x0B);
    b5.push(0x0B);
    gosling::encode_u32_leb(b5.len as! u32, code);
    code.append(b5[..]);

    // f6: div_s(a, b)
    var b6: u8[>..] = [];
    b6.push(0); b6.push(0x20); b6.push(0); b6.push(0x20); b6.push(1); b6.push(0x6D); b6.push(0x0B);
    gosling::encode_u32_leb(b6.len as! u32, code);
    code.append(b6[..]);

    // f7: oob_load(addr): i32.load align=2 offset=8
    var b7: u8[>..] = [];
    b7.push(0); b7.push(0x20); b7.push(0); b7.push(0x28); b7.push(2); b7.push(8); b7.push(0x0B);
    gosling::encode_u32_leb(b7.len as! u32, code);
    code.append(b7[..]);

    // f8: host_loop(n)
    var b8: u8[>..] = [];
    b8.push(1); b8.push(2); b8.push(0x7F);
    b8.push(0x03); b8.push(0x40);
    b8.push(0x20); b8.push(2); b8.push(0x20); b8.push(1); b8.push(0x10); b8.push(0);
    b8.push(0x21); b8.push(2);
    b8.push(0x20); b8.push(1); b8.push(0x41); b8.push(1); b8.push(0x6A);
    b8.push(0x22); b8.push(1);
    b8.push(0x20); b8.push(0); b8.push(0x48); b8.push(0x0D); b8.push(0);
    b8.push(0x0B);
    b8.push(0x20); b8.push(2); b8.push(0x0B);
    gosling::encode_u32_leb(b8.len as! u32, code);
    code.append(b8[..]);

    // f9: grow_mem(delta)
    var b9: u8[>..] = [];
    b9.push(0); b9.push(0x20); b9.push(0); b9.push(0x40); b9.push(0); b9.push(0x0B);
    gosling::encode_u32_leb(b9.len as! u32, code);
    code.append(b9[..]);

    // f10: helper(x) = x * 3 + 7
    var b10: u8[>..] = [];
    b10.push(0); b10.push(0x20); b10.push(0); b10.push(0x41); b10.push(3); b10.push(0x6C);
    b10.push(0x41); b10.push(7); b10.push(0x6A); b10.push(0x0B);
    gosling::encode_u32_leb(b10.len as! u32, code);
    code.append(b10[..]);

    append_sec(out, 10, code[..]);
}

fn test_jit_parity_and_traps(t: lit::T&) {
    t.run("Bit-exact Interp vs x86-64 JIT parity across ALU, memory, f64 NaN, br_table, and traps") { sub =>
        var wasm: u8[>..] = [];
        build_jit_suite_wasm(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "module parses");

        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "JIT compiles module to W^X RX");

        var inst_i = gosling::Instance { .. };
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_i, mod), gosling::TrapCode.None, "interp inst");
        sub.assert_eq(gosling::instantiate(inst_j, mod), gosling::TrapCode.None, "jit inst");

        // 1. Recursive fib(20) == 6765
        let a_fib: gosling::Val[1] = [gosling::val_i32(20)];
        let ri_f, ti_f = gosling::call(inst_i, mod, "fib", a_fib[..]);
        let rj_f, tj_f = gosling::jit_call(inst_j, mod, jit, "fib", a_fib[..]);
        sub.assert_eq(ti_f, gosling::TrapCode.None, "interp fib ok");
        sub.assert_eq(tj_f, gosling::TrapCode.None, "jit fib ok");
        sub.assert_eq(gosling::as_i32(rj_f[0]), 6765, "jit fib(20) == 6765");
        sub.assert_eq(gosling::as_i32(rj_f[0]), gosling::as_i32(ri_f[0]), "fib parity");

        // 2. mem_arx(128) (memory + rotl + xor + RUN_COLD popcnt)
        let a_mem: gosling::Val[1] = [gosling::val_i32(128)];
        let ri_m, ti_m = gosling::call(inst_i, mod, "mem_arx", a_mem[..]);
        let rj_m, tj_m = gosling::jit_call(inst_j, mod, jit, "mem_arx", a_mem[..]);
        sub.assert_eq(ti_m, gosling::TrapCode.None, "interp mem_arx ok");
        sub.assert_eq(tj_m, gosling::TrapCode.None, "jit mem_arx ok");
        sub.assert_eq(gosling::as_i32(rj_m[0]), gosling::as_i32(ri_m[0]), "mem_arx + popcnt parity");

        // 3. i64_math(-1000000007, 7) (signed div/rem trunc-toward-zero + clz/ctz)
        let a_i64: gosling::Val[2] = [gosling::val_i64(-1000000007), gosling::val_i64(7)];
        let ri_64, ti_64 = gosling::call(inst_i, mod, "i64_math", a_i64[..]);
        let rj_64, tj_64 = gosling::jit_call(inst_j, mod, jit, "i64_math", a_i64[..]);
        sub.assert_eq(ti_64, gosling::TrapCode.None, "interp i64 ok");
        sub.assert_eq(tj_64, gosling::TrapCode.None, "jit i64 ok");
        sub.assert_eq(gosling::as_i64(rj_64[0]), gosling::as_i64(ri_64[0]), "i64_math parity");

        // 4. f64_loop with ordered values and NaN
        let a_f1: gosling::Val[2] = [gosling::val_f64(1.5), gosling::val_f64(2.5)];
        let ri_f1, _ = gosling::call(inst_i, mod, "f64_loop", a_f1[..]);
        let rj_f1, _ = gosling::jit_call(inst_j, mod, jit, "f64_loop", a_f1[..]);
        sub.assert_eq(gosling::as_i32(rj_f1[0]), gosling::as_i32(ri_f1[0]), "f64 ordered cmp parity");

        let nan_v = gosling::Val { kind: gosling::ValType.F64, bits: 0x7FF8000000000000, bits_hi: 0 };
        let a_fn: gosling::Val[2] = [nan_v, gosling::val_f64(1.0)];
        let ri_fn, _ = gosling::call(inst_i, mod, "f64_loop", a_fn[..]);
        let rj_fn, _ = gosling::jit_call(inst_j, mod, jit, "f64_loop", a_fn[..]);
        sub.assert_eq(gosling::as_i32(rj_fn[0]), 8, "NaN only satisfies !=");
        sub.assert_eq(gosling::as_i32(rj_fn[0]), gosling::as_i32(ri_fn[0]), "f64 NaN cmp parity");

        // 5. br_table
        for idx in 3 {
            let ab: gosling::Val[1] = [gosling::val_i32(idx as! i32)];
            let ri_b, _ = gosling::call(inst_i, mod, "br_tbl", ab[..]);
            let rj_b, _ = gosling::jit_call(inst_j, mod, jit, "br_tbl", ab[..]);
            sub.assert_eq(gosling::as_i32(rj_b[0]), gosling::as_i32(ri_b[0]), "br_table parity");
        }

        // 6. Runtime traps under JIT: div/0, INT32_MIN/-1, u32 wrap-around OOB
        let div0: gosling::Val[2] = [gosling::val_i32(10), gosling::val_i32(0)];
        let _, tr_d0 = gosling::jit_call(inst_j, mod, jit, "div_s", div0[..]);
        sub.assert_eq(tr_d0, gosling::TrapCode.IntegerDivideByZero, "JIT div/0 traps");

        let ovf: gosling::Val[2] = [gosling::val_i32(-2147483647 - 1), gosling::val_i32(-1)];
        let _, tr_ov = gosling::jit_call(inst_j, mod, jit, "div_s", ovf[..]);
        sub.assert_eq(tr_ov, gosling::TrapCode.IntegerOverflow, "JIT INT32_MIN/-1 traps");

        let wrap: gosling::Val[1] = [gosling::val_u32(0xFFFFFFFC)];
        let _, tr_oob = gosling::jit_call(inst_j, mod, jit, "oob_load", wrap[..]);
        sub.assert_eq(tr_oob, gosling::TrapCode.MemoryOutOfBounds, "JIT u32 wrap-around OOB traps");
    };
}

fn test_jit_sans_io_and_reentrancy(t: lit::T&) {
    t.run("JIT supports Sans-IO HostCall, cooperative fuel slicing, MemoryGrow, and re-entrancy") { sub =>
        var wasm: u8[>..] = [];
        build_jit_suite_wasm(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "parses");

        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "JIT compiles");

        var inst = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst, mod), gosling::TrapCode.None, "instantiates");

        // Cooperative fuel slicing + custom HostCall + re-entrant JIT call inside HostCall
        gosling::set_fuel(inst, 15);
        var outer = gosling::ExecState { .. };
        let a: gosling::Val[1] = [gosling::val_i32(10)];
        let ft, tb = gosling::begin_export_call(inst, mod, "host_loop", a[..], outer);
        sub.assert_eq(tb, gosling::TrapCode.None, "begin host_loop");

        var yields:     i64 = 0;
        var host_calls: i64 = 0;
        while true {
            let ev = gosling::jit_step(inst, mod, jit, outer);
            match ev.kind {
                Done => { break; },
                OutOfFuel => {
                    yields += 1;
                    outer.fuel = 15;
                },
                HostCall => {
                    host_calls += 1;
                    let acc_v = inst.regs[ev.args_base] as! u32;
                    let i_v = inst.regs[ev.args_base + 1] as! u32;
                    // On i == 5, invoke `helper(5)` re-entrantly via JIT on the same Instance!
                    var add_v = i_v;
                    if i_v == 5 {
                        var inner = gosling::ExecState { .. };
                        let in_fp = outer.base_fp + outer.fp + gosling::MAX_FRAME_SLOTS;
                        let in_csp = outer.base_csp + outer.csp;
                        let ia: gosling::Val[1] = [gosling::val_i32(5)];
                        let ift, itb = gosling::begin_export_call(inst, mod, "helper", ia[..], inner, in_fp, in_csp);
                        sub.assert_eq(itb, gosling::TrapCode.None, "begin nested JIT helper");
                        inner.fuel = 1000;
                        let iev = gosling::jit_step(inst, mod, jit, inner);
                        sub.assert_eq(iev.kind, gosling::StepKind.Done, "nested JIT helper done");
                        let ires, _ = gosling::finish_export_call(inst, mod, ift, in_fp);
                        add_v = gosling::as_u32(ires[0]); // 5*3+7 = 22 instead of 5 (+17)
                    }
                    inst.regs[ev.args_base] = acc_v + add_v;
                },
                _ => {
                    sub.assert_eq(true, false, "unexpected step event");
                    break;
                },
            }
        }
        let res, tf = gosling::finish_export_call(inst, mod, ft, 0);
        sub.assert_eq(tf, gosling::TrapCode.None, "finish host_loop");
        sub.assert_eq(host_calls, 10, "10 host calls executed");
        sub.assert_eq(yields >= 2, true, "cooperative fuel yielded >= 2 times");
        // sum(0..9) = 45, with i=5 replaced by 22 (+17) => 62
        sub.assert_eq(gosling::as_i32(res[0]), 62, "re-entrant JIT host_loop result == 62");

        // MemoryGrow interception under JIT
        gosling::set_fuel(inst, 10000);
        var gx = gosling::ExecState { .. };
        let ga: gosling::Val[1] = [gosling::val_i32(1)];
        let gft, gtb = gosling::begin_export_call(inst, mod, "grow_mem", ga[..], gx, 0, 0, true);
        sub.assert_eq(gtb, gosling::TrapCode.None, "begin grow_mem");
        let gev = gosling::jit_step(inst, mod, jit, gx);
        sub.assert_eq(gev.kind, gosling::StepKind.MemoryGrow, "JIT intercepted MemoryGrow");
        sub.assert_eq(gev.grow_delta, 1 as u32, "grow delta == 1");
        inst.regs[gev.grow_dst] = 0xFFFFFFFF; // deny growth
        let gev2 = gosling::jit_step(inst, mod, jit, gx);
        sub.assert_eq(gev2.kind, gosling::StepKind.Done, "resumed after denied grow");
        let gres, _ = gosling::finish_export_call(inst, mod, gft, 0);
        sub.assert_eq(gosling::as_i32(gres[0]), -1, "denied memory.grow returned -1");
    };
}

// Builds a dedicated stress module covering deep recursion (> 600 frames to exercise the
// 512-frame native stack flush), mid-recursion HostCall + RUN_COLD, rem_s(INT_MIN, -1) == 0,
// F64CmpConst, branchless Select, multi-value RetN, and promoted inner loops with early breaks.
fn build_jit_stress_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types:
    //   0: (i32) -> i32
    //   1: (i32, i32) -> i32
    //   2: (i64, i64) -> i64
    //   3: (f64) -> i32
    //   4: (i32, i32) -> (i32, i32)
    //   5: (i32, i32, i32) -> i32
    var types: u8[>..] = [];
    types.push(6);
    types.push(0x60); types.push(1); types.push(0x7F); types.push(1); types.push(0x7F);
    types.push(0x60); types.push(2); types.push(0x7F); types.push(0x7F); types.push(1); types.push(0x7F);
    types.push(0x60); types.push(2); types.push(0x7E); types.push(0x7E); types.push(1); types.push(0x7E);
    types.push(0x60); types.push(1); types.push(0x7C); types.push(1); types.push(0x7F);
    types.push(0x60); types.push(2); types.push(0x7F); types.push(0x7F); types.push(2); types.push(0x7F); types.push(0x7F);
    types.push(0x60); types.push(3); types.push(0x7F); types.push(0x7F); types.push(0x7F); types.push(1); types.push(0x7F);
    append_sec(out, 1, types[..]);

    // Import 0: env.bump(i32) -> i32
    var imp: u8[>..] = [];
    imp.push(1);
    imp.push(3); imp.append("env");
    imp.push(4); imp.append("bump");
    imp.push(0x00); imp.push(0);
    append_sec(out, 2, imp[..]);

    // Functions 1..9:
    //   1: deep_sum(n) -> i32          (type 0)
    //   2: rec_host_cold(n) -> i32     (type 0)
    //   3: rem_i32_s(a, b) -> i32      (type 1)
    //   4: rem_i64_s(a, b) -> i64      (type 2)
    //   5: f64_cmp_c(x) -> i32         (type 3)  (tests F64CmpConst)
    //   6: sel_test(a, b, c) -> i32    (type 5)  (tests branchless Select)
    //   7: swap_pair(a, b) -> (i32,i32)(type 4)  (tests RetN)
    //   8: call_swap(a, b) -> i32      (type 1)  (calls swap_pair natively & sums)
    //   9: f64_escape(n) -> i32        (type 0)  (promoted f64 loop with early break on iter >= 2)
    let funcs: u8[10] = [9, 0, 0, 1, 2, 3, 5, 4, 1, 0];
    append_sec(out, 3, funcs[..]);

    var exp: u8[>..] = [];
    exp.push(8);
    exp.push(8); exp.append("deep_sum"); exp.push(0x00); exp.push(1);
    exp.push(13); exp.append("rec_host_cold"); exp.push(0x00); exp.push(2);
    exp.push(9); exp.append("rem_i32_s"); exp.push(0x00); exp.push(3);
    exp.push(9); exp.append("rem_i64_s"); exp.push(0x00); exp.push(4);
    exp.push(9); exp.append("f64_cmp_c"); exp.push(0x00); exp.push(5);
    exp.push(8); exp.append("sel_test"); exp.push(0x00); exp.push(6);
    exp.push(9); exp.append("call_swap"); exp.push(0x00); exp.push(8);
    exp.push(10); exp.append("f64_escape"); exp.push(0x00); exp.push(9);
    append_sec(out, 7, exp[..]);

    var code: u8[>..] = [];
    code.push(9);

    // f1: deep_sum(n) = if n <= 0 { 0 } else { n + deep_sum(n - 1) }
    var b1: u8[>..] = [];
    b1.push(0);
    b1.push(0x20); b1.push(0); b1.push(0x41); b1.push(0); b1.push(0x4C); // n <= 0
    b1.push(0x04); b1.push(0x7F);
    b1.push(0x41); b1.push(0);
    b1.push(0x05);
    b1.push(0x20); b1.push(0);
    b1.push(0x20); b1.push(0); b1.push(0x41); b1.push(1); b1.push(0x6B);
    b1.push(0x10); b1.push(1);
    b1.push(0x6A);
    b1.push(0x0B); b1.push(0x0B);
    gosling::encode_u32_leb(b1.len as! u32, code);
    code.append(b1[..]);

    // f2: rec_host_cold(n): if n <= 0 { 0 } else { popcnt(n) + bump(n) + rec_host_cold(n - 1) }
    var b2: u8[>..] = [];
    b2.push(0);
    b2.push(0x20); b2.push(0); b2.push(0x41); b2.push(0); b2.push(0x4C);
    b2.push(0x04); b2.push(0x7F);
    b2.push(0x41); b2.push(0);
    b2.push(0x05);
    b2.push(0x20); b2.push(0); b2.push(0x69); // i32.popcnt (RUN_COLD inside recursion)
    b2.push(0x20); b2.push(0); b2.push(0x10); b2.push(0); // call env.bump (HostCall inside recursion)
    b2.push(0x6A);
    b2.push(0x20); b2.push(0); b2.push(0x41); b2.push(1); b2.push(0x6B);
    b2.push(0x10); b2.push(2);
    b2.push(0x6A);
    b2.push(0x0B); b2.push(0x0B);
    gosling::encode_u32_leb(b2.len as! u32, code);
    code.append(b2[..]);

    // f3: rem_i32_s(a, b)
    var b3: u8[>..] = [];
    b3.push(0); b3.push(0x20); b3.push(0); b3.push(0x20); b3.push(1); b3.push(0x6F); b3.push(0x0B);
    gosling::encode_u32_leb(b3.len as! u32, code);
    code.append(b3[..]);

    // f4: rem_i64_s(a, b)
    var b4: u8[>..] = [];
    b4.push(0); b4.push(0x20); b4.push(0); b4.push(0x20); b4.push(1); b4.push(0x81); b4.push(0x0B);
    gosling::encode_u32_leb(b4.len as! u32, code);
    code.append(b4[..]);

    // f5: f64_cmp_c(x): (x < 3.5) + (x > 3.5)*2 + (x == 3.5)*4 + (x != 3.5)*8
    var b5: u8[>..] = [];
    b5.push(0);
    let c35: u8[8] = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0C, 0x40]; // 3.5f64 LE
    b5.push(0x20); b5.push(0); b5.push(0x44); b5.append(c35[..]); b5.push(0x63); // lt
    b5.push(0x20); b5.push(0); b5.push(0x44); b5.append(c35[..]); b5.push(0x64); // gt
    b5.push(0x41); b5.push(2); b5.push(0x6C); b5.push(0x6A);
    b5.push(0x20); b5.push(0); b5.push(0x44); b5.append(c35[..]); b5.push(0x61); // eq
    b5.push(0x41); b5.push(4); b5.push(0x6C); b5.push(0x6A);
    b5.push(0x20); b5.push(0); b5.push(0x44); b5.append(c35[..]); b5.push(0x62); // ne
    b5.push(0x41); b5.push(8); b5.push(0x6C); b5.push(0x6A);
    b5.push(0x0B);
    gosling::encode_u32_leb(b5.len as! u32, code);
    code.append(b5[..]);

    // f6: sel_test(a, b, c) = select(a + 1, b * 2, c)
    var b6: u8[>..] = [];
    b6.push(0);
    b6.push(0x20); b6.push(0); b6.push(0x41); b6.push(1); b6.push(0x6A);
    b6.push(0x20); b6.push(1); b6.push(0x41); b6.push(2); b6.push(0x6C);
    b6.push(0x20); b6.push(2);
    b6.push(0x1B); // select
    b6.push(0x0B);
    gosling::encode_u32_leb(b6.len as! u32, code);
    code.append(b6[..]);

    // f7: swap_pair(a, b) -> (b + 1, a + 2) (RetN)
    var b7: u8[>..] = [];
    b7.push(0);
    b7.push(0x20); b7.push(1); b7.push(0x41); b7.push(1); b7.push(0x6A);
    b7.push(0x20); b7.push(0); b7.push(0x41); b7.push(2); b7.push(0x6A);
    b7.push(0x0B);
    gosling::encode_u32_leb(b7.len as! u32, code);
    code.append(b7[..]);

    // f8: call_swap(a, b) -> let x, y = swap_pair(a, b); x * 10 + y
    var b8: u8[>..] = [];
    b8.push(1); b8.push(1); b8.push(0x7F); // local 2 = y
    b8.push(0x20); b8.push(0); b8.push(0x20); b8.push(1);
    b8.push(0x10); b8.push(7); // call swap_pair
    b8.push(0x21); b8.push(2); // local.set 2 (y)
    b8.push(0x41); b8.push(10); b8.push(0x6C); // x * 10
    b8.push(0x20); b8.push(2); b8.push(0x6A); // + y
    b8.push(0x0B);
    gosling::encode_u32_leb(b8.len as! u32, code);
    code.append(b8[..]);

    // f9: f64_escape(max_iter): starts z=0.5, each iter z = z*z + 0.5; breaks if z*z > 4.0; returns iter * 100 + (int)(z*10)
    var b9: u8[>..] = [];
    b9.push(2); b9.push(1); b9.push(0x7F); b9.push(1); b9.push(0x7C); // local 1=iter(i32), local 2=z(f64)
    let c05: u8[8] = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xE0, 0x3F]; // 0.5
    let c40: u8[8] = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x40]; // 4.0
    let c10: u8[8] = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x24, 0x40]; // 10.0
    b9.push(0x44); b9.append(c05[..]); b9.push(0x21); b9.push(2); // z = 0.5
    b9.push(0x02); b9.push(0x40); // block
    b9.push(0x03); b9.push(0x40); // loop
    b9.push(0x20); b9.push(2); b9.push(0x20); b9.push(2); b9.push(0xA2); // z*z
    b9.push(0x44); b9.append(c40[..]); b9.push(0x64); // > 4.0
    b9.push(0x0D); b9.push(1); // br_if block (early break!)
    b9.push(0x20); b9.push(2); b9.push(0x20); b9.push(2); b9.push(0xA2); // z*z
    b9.push(0x44); b9.append(c05[..]); b9.push(0xA0); // + 0.5
    b9.push(0x21); b9.push(2); // z = ...
    b9.push(0x20); b9.push(1); b9.push(0x41); b9.push(1); b9.push(0x6A);
    b9.push(0x22); b9.push(1); // iter++
    b9.push(0x20); b9.push(0); b9.push(0x48); // iter < max_iter
    b9.push(0x0D); b9.push(0); // br_if loop
    b9.push(0x0B); b9.push(0x0B); // end loop, end block
    b9.push(0x20); b9.push(1); b9.push(0x41); b9.push(0xE4); b9.push(0x00); b9.push(0x6C); // iter * 100
    b9.push(0x20); b9.push(2); b9.push(0x44); b9.append(c10[..]); b9.push(0xA2); // z * 10.0
    b9.push(0xAA); // i32.trunc_f64_s
    b9.push(0x6A);
    b9.push(0x0B);
    gosling::encode_u32_leb(b9.len as! u32, code);
    code.append(b9[..]);

    append_sec(out, 10, code[..]);
}

fn test_jit_native_call_depth_and_regcache_edge_cases(t: lit::T&) {
    t.run("Native RSB >512 depth flush, mid-recursion bailouts, promoted-loop fuel/early-break, and F64CmpConst") { sub =>
        var wasm: u8[>..] = [];
        build_jit_stress_wasm(wasm);

        var mod = gosling::Module { .. };
        sub.assert_eq(gosling::parse_module(mod, wasm[..]), gosling::WasmError.Ok, "stress module parses");

        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        sub.assert_eq(gosling::jit_compile_module(jit, mod), true, "stress module compiles");

        let lim = gosling::SandboxLimits { max_call_depth: 1024, max_value_stack: 65536, .. };
        var inst_i = gosling::Instance { .. };
        var inst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::instantiate(inst_i, mod, lim), gosling::TrapCode.None, "interp inst");
        sub.assert_eq(gosling::instantiate(inst_j, mod, lim), gosling::TrapCode.None, "jit inst");

        // 1. Deep recursion (> 512 native cap): deep_sum(650) == 650 * 651 / 2 == 211575
        let a_deep: gosling::Val[1] = [gosling::val_i32(650)];
        let ri_d, ti_d = gosling::call(inst_i, mod, "deep_sum", a_deep[..]);
        let rj_d, tj_d = gosling::jit_call(inst_j, mod, jit, "deep_sum", a_deep[..]);
        sub.assert_eq(ti_d, gosling::TrapCode.None, "interp deep_sum ok");
        sub.assert_eq(tj_d, gosling::TrapCode.None, "jit deep_sum(650) flushed native stack cleanly");
        sub.assert_eq(gosling::as_i32(rj_d[0]), 211575, "jit deep_sum(650) == 211575");
        sub.assert_eq(gosling::as_i32(rj_d[0]), gosling::as_i32(ri_d[0]), "deep_sum parity");

        // 2. OutOfFuel mid-recursion resume inside deep_sum(120) with tiny 30-fuel slices
        gosling::set_fuel(inst_j, 30);
        var ex_f = gosling::ExecState { .. };
        let a_rec: gosling::Val[1] = [gosling::val_i32(120)];
        let ft_r, tr_r = gosling::begin_export_call(inst_j, mod, "deep_sum", a_rec[..], ex_f);
        sub.assert_eq(tr_r, gosling::TrapCode.None, "begin sliced deep_sum");
        var rec_yields: i64 = 0;
        while true {
            let ev = gosling::jit_step(inst_j, mod, jit, ex_f);
            if ev.kind == gosling::StepKind.Done { break; }
            sub.assert_eq(ev.kind, gosling::StepKind.OutOfFuel, "expected OutOfFuel slice");
            rec_yields += 1;
            ex_f.fuel = 30;
        }
        let r_rec, tr_rf = gosling::finish_export_call(inst_j, mod, ft_r, 0);
        sub.assert_eq(tr_rf, gosling::TrapCode.None, "finish sliced deep_sum");
        sub.assert_eq(rec_yields >= 5, true, "yielded multiple times mid-recursion");
        sub.assert_eq(gosling::as_i32(r_rec[0]), 7260, "sliced deep_sum(120) == 7260");

        // 3. HostCall + RUN_COLD (popcnt) inside recursion (rec_host_cold(12))
        gosling::set_fuel(inst_j, 100000);
        var ex_h = gosling::ExecState { .. };
        let a_hc: gosling::Val[1] = [gosling::val_i32(12)];
        let ft_h, tr_h = gosling::begin_export_call(inst_j, mod, "rec_host_cold", a_hc[..], ex_h);
        sub.assert_eq(tr_h, gosling::TrapCode.None, "begin rec_host_cold");
        var hc_cnt: i64 = 0;
        while true {
            let ev = gosling::jit_step(inst_j, mod, jit, ex_h);
            if ev.kind == gosling::StepKind.Done { break; }
            sub.assert_eq(ev.kind, gosling::StepKind.HostCall, "expected HostCall inside recursion");
            hc_cnt += 1;
            let arg_n = inst_j.regs[ev.args_base] as! u32;
            inst_j.regs[ev.args_base] = arg_n * 2;
        }
        let r_hc, _ = gosling::finish_export_call(inst_j, mod, ft_h, 0);
        sub.assert_eq(hc_cnt, 12, "12 nested host calls");
        // sum_{n=1..12} (popcnt(n) + 2*n) = (1+1+2+1+2+2+3+1+2+2+3+2) + 2*78 = 22 + 156 = 178
        sub.assert_eq(gosling::as_i32(r_hc[0]), 178, "rec_host_cold(12) == 178");

        // 4. rem_s(INT32_MIN, -1) == 0 and rem_s(INT64_MIN, -1) == 0 (never traps!)
        let rem32_args: gosling::Val[2] = [gosling::val_i32(-2147483647 - 1), gosling::val_i32(-1)];
        let r32, t32 = gosling::jit_call(inst_j, mod, jit, "rem_i32_s", rem32_args[..]);
        sub.assert_eq(t32, gosling::TrapCode.None, "rem_i32_s(INT_MIN, -1) does not trap");
        sub.assert_eq(gosling::as_i32(r32[0]), 0, "rem_i32_s(INT_MIN, -1) == 0");

        let min64:      i64             = (-9223372036854775807) - 1;
        let rem64_args: gosling::Val[2] = [gosling::val_i64(min64), gosling::val_i64(-1)];
        let r64, t64 = gosling::jit_call(inst_j, mod, jit, "rem_i64_s", rem64_args[..]);
        sub.assert_eq(t64, gosling::TrapCode.None, "rem_i64_s(INT64_MIN, -1) does not trap");
        sub.assert_eq(gosling::as_i64(r64[0]), 0, "rem_i64_s(INT64_MIN, -1) == 0");

        // 5. F64CmpConst parity (ordered <, ==, >, and NaN)
        let fc_vals: gosling::Val[4] = [
            gosling::val_f64(2.0),
            gosling::val_f64(3.5),
            gosling::val_f64(5.0),
            gosling::Val { kind: gosling::ValType.F64, bits: 0x7FF8000000000000, bits_hi: 0 },
        ];
        for v in fc_vals {
            let av: gosling::Val[1] = [v];
            let ri_c, _ = gosling::call(inst_i, mod, "f64_cmp_c", av[..]);
            let rj_c, _ = gosling::jit_call(inst_j, mod, jit, "f64_cmp_c", av[..]);
            sub.assert_eq(gosling::as_i32(rj_c[0]), gosling::as_i32(ri_c[0]), "F64CmpConst parity");
        }

        // 6. Branchless Select + Multi-value RetN parity
        let s1: gosling::Val[3] = [gosling::val_i32(10), gosling::val_i32(20), gosling::val_i32(1)];
        let s0: gosling::Val[3] = [gosling::val_i32(10), gosling::val_i32(20), gosling::val_i32(0)];
        let rs1, _ = gosling::jit_call(inst_j, mod, jit, "sel_test", s1[..]);
        let rs0, _ = gosling::jit_call(inst_j, mod, jit, "sel_test", s0[..]);
        sub.assert_eq(gosling::as_i32(rs1[0]), 11, "select true branch");
        sub.assert_eq(gosling::as_i32(rs0[0]), 40, "select false branch");

        let sw: gosling::Val[2] = [gosling::val_i32(4), gosling::val_i32(7)];
        let ri_sw, _ = gosling::call(inst_i, mod, "call_swap", sw[..]);
        let rj_sw, _ = gosling::jit_call(inst_j, mod, jit, "call_swap", sw[..]);
        sub.assert_eq(gosling::as_i32(rj_sw[0]), 86, "RetN call_swap(4,7) == (7+1)*10 + (4+2) == 86");
        sub.assert_eq(gosling::as_i32(rj_sw[0]), gosling::as_i32(ri_sw[0]), "RetN parity");

        // 7. Promoted f64 loop: early break on iter >= 2 + OutOfFuel slicing parity
        let ae: gosling::Val[1] = [gosling::val_i32(50)];
        let ri_e, _ = gosling::call(inst_i, mod, "f64_escape", ae[..]);
        let rj_e, _ = gosling::jit_call(inst_j, mod, jit, "f64_escape", ae[..]);
        sub.assert_eq(gosling::as_i32(rj_e[0]), gosling::as_i32(ri_e[0]), "promoted f64 early-break parity");

        // Same promoted loop with small 15-fuel slices to test loop-bailout pinned register flushing!
        gosling::set_fuel(inst_j, 15);
        var ex_l = gosling::ExecState { .. };
        let ft_l, _ = gosling::begin_export_call(inst_j, mod, "f64_escape", ae[..], ex_l);
        var loop_yields: i64 = 0;
        while loop_yields < 500 {
            let ev = gosling::jit_step(inst_j, mod, jit, ex_l);
            if ev.kind == gosling::StepKind.Done { break; }
            sub.assert_eq(ev.kind, gosling::StepKind.OutOfFuel, "expected OutOfFuel inside promoted loop");
            loop_yields += 1;
            ex_l.fuel = 15;
        }
        let rl_e, _ = gosling::finish_export_call(inst_j, mod, ft_l, 0);
        sub.assert_eq(loop_yields >= 2, true, "yielded inside promoted f64 loop");
        sub.assert_eq(gosling::as_i32(rl_e[0]), gosling::as_i32(ri_e[0]), "sliced promoted f64 loop parity");

        // 8. Regression: RUN_COLD op (`i32.popcnt` / `memory.grow`) directly followed by `if` (`BrIfZero`)
        // Ensures post-cold resume PC is always a basic-block leader and never skips the branch test.
        var cold_if: u8[>..] = [];
        cold_if.append("\x00asm\x01\x00\x00\x00");
        // Type 0: (i32) -> i32
        let ci_ty: u8[6] = [1, 0x60, 1, 0x7F, 1, 0x7F];
        append_sec(cold_if, 1, ci_ty[..]);
        let ci_fn: u8[2] = [1, 0];
        append_sec(cold_if, 3, ci_fn[..]);
        let ci_mem: u8[4] = [1, 0x01, 1, 2]; // min=1, max=2
        append_sec(cold_if, 5, ci_mem[..]);
        var ci_exp: u8[>..] = [];
        ci_exp.push(1);
        ci_exp.push(7);
        ci_exp.append("cold_if");
        ci_exp.push(0); ci_exp.push(0);
        append_sec(cold_if, 7, ci_exp[..]);
        // body: if (i32.popcnt(p0)) { 10 } else { 20 } + if (memory.grow(0) == -1) { 100 } else { 1 }
        var ci_b: u8[>..] = [];
        ci_b.push(0);
        ci_b.push(0x20); ci_b.push(0); ci_b.push(0x69); // i32.popcnt (RUN_COLD)
        ci_b.push(0x04); ci_b.push(0x7F); // if (i32) -> BrIfZero immediately after RUN_COLD
        ci_b.push(0x41); ci_b.push(10);
        ci_b.push(0x05);
        ci_b.push(0x41); ci_b.push(20);
        ci_b.push(0x0B);
        ci_b.push(0x41); ci_b.push(0); ci_b.push(0x40); ci_b.push(0x00); // memory.grow(0) -> 1 (truthy)
        ci_b.push(0x04); ci_b.push(0x7F); // if (i32) immediately after MemoryGrow
        ci_b.push(0x41); ci_b.push(1);
        ci_b.push(0x05);
        ci_b.push(0x41); ci_b.push(0x64);
        ci_b.push(0x0B);
        ci_b.push(0x6A); // i32.add
        ci_b.push(0x0B);
        var ci_code: u8[>..] = [];
        ci_code.push(1);
        gosling::encode_u32_leb(ci_b.len as! u32, ci_code);
        ci_code.append(ci_b[..]);
        append_sec(cold_if, 10, ci_code[..]);

        var cmod = gosling::Module { .. };
        var cjit = gosling::JitModule { .. };
        defer gosling::jit_free(cjit);
        var cinst_i = gosling::Instance { .. };
        var cinst_j = gosling::Instance { .. };
        sub.assert_eq(gosling::parse_module(cmod, cold_if[..]), gosling::WasmError.Ok, "cold_if parse");
        sub.assert_eq(gosling::jit_compile_module(cjit, cmod), true, "cold_if jit compile");
        sub.assert_eq(gosling::instantiate(cinst_i, cmod), gosling::TrapCode.None, "cold_if inst_i");
        sub.assert_eq(gosling::instantiate(cinst_j, cmod), gosling::TrapCode.None, "cold_if inst_j");
        let ci_a0: gosling::Val[1] = [gosling::val_i32(0)];
        let ci_a1: gosling::Val[1] = [gosling::val_i32(7)];
        let ri_c0, _ = gosling::call(cinst_i, cmod, "cold_if", ci_a0[..]);
        let rj_c0, _ = gosling::jit_call(cinst_j, cmod, cjit, "cold_if", ci_a0[..]);
        let ri_c1, _ = gosling::call(cinst_i, cmod, "cold_if", ci_a1[..]);
        let rj_c1, _ = gosling::jit_call(cinst_j, cmod, cjit, "cold_if", ci_a1[..]);
        sub.assert_eq(gosling::as_i32(rj_c0[0]), 21, "cold_if(0) == 20 + 1");
        sub.assert_eq(gosling::as_i32(rj_c0[0]), gosling::as_i32(ri_c0[0]), "cold_if(0) parity");
        sub.assert_eq(gosling::as_i32(rj_c1[0]), 11, "cold_if(7) == 10 + 1");
        sub.assert_eq(gosling::as_i32(rj_c1[0]), gosling::as_i32(ri_c1[0]), "cold_if(7) parity");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling x86-64 Baseline JIT Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Interp vs JIT Parity & Traps", test_jit_parity_and_traps);
    lit::run_case(runner, "2. JIT Sans-IO, Fuel Slicing & Re-Entrancy", test_jit_sans_io_and_reentrancy);
    lit::run_case(runner, "3. Deep Recursion, Promoted Loops & Edge Cases", test_jit_native_call_depth_and_regcache_edge_cases);
    let ok = lit::finish(runner);
    assert(ok);
}
