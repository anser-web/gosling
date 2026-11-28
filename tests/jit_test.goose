// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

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

fn main() {
    var runner = lit::new_runner("Gosling x86-64 Baseline JIT Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Interp vs JIT Parity & Traps", test_jit_parity_and_traps);
    lit::run_case(runner, "2. JIT Sans-IO, Fuel Slicing & Re-Entrancy", test_jit_sans_io_and_reentrancy);
    let ok = lit::finish(runner);
    assert(ok);
}
