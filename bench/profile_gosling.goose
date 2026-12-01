// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Stage profiler and testing.B microbenchmark suite for gosling.
// Run via: goose-lit profile bench/profile_gosling.goose [--benchtime 50] [--save base.tsv] [--compare base.tsv]
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_section(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

// Builds a self-contained Wasm module exercising hot execution, loops, memory, f64, and Sans-IO imports:
//   - import env.host_op(i32, i32) -> i32
//   - export fib(n: i32) -> i32         (recursive calls)
//   - export sum_mem(n: i32) -> i32     (linear memory store/load + counted loop)
//   - export f64_poly(n: i32) -> i32    (f64 mul/add loop)
//   - export host_loop(n: i32) -> i32   (n calls to env.host_op via Sans-IO step)
fn build_profile_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Types: 0=(i32,i32)->i32, 1=(i32)->i32
    let types: u8[12] = [2, 0x60, 2, 0x7F, 0x7F, 1, 0x7F, 0x60, 1, 0x7F, 1, 0x7F];
    append_section(out, 1, types[..]);

    // Import 0: env.host_op (type 0)
    var imp: u8[>..] = [];
    imp.push(1);
    imp.push(3); imp.append("env");
    imp.push(7); imp.append("host_op");
    imp.push(0x00); imp.push(0);
    append_section(out, 2, imp[..]);

    // Internal functions (indices 1..4): all type 1
    let funcs: u8[5] = [4, 1, 1, 1, 1];
    append_section(out, 3, funcs[..]);

    // Memory: 1 page
    let mem: u8[4] = [1, 0x01, 1, 4];
    append_section(out, 5, mem[..]);

    // Exports
    var exp: u8[>..] = [];
    exp.push(4);
    exp.push(3); exp.append("fib"); exp.push(0x00); exp.push(1);
    exp.push(7); exp.append("sum_mem"); exp.push(0x00); exp.push(2);
    exp.push(8); exp.append("f64_poly"); exp.push(0x00); exp.push(3);
    exp.push(9); exp.append("host_loop"); exp.push(0x00); exp.push(4);
    append_section(out, 7, exp[..]);

    var code: u8[>..] = [];
    code.push(4);

    // f1: fib(n) = if n < 2 { n } else { fib(n-1) + fib(n-2) }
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

    // f2: sum_mem(n): locals i=1, acc=2; for i=0..n-1: mem[i*4]=i^0x5A; acc += mem[i*4]
    var b2: u8[>..] = [];
    b2.push(1); b2.push(2); b2.push(0x7F);
    b2.push(0x03); b2.push(0x40);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(2); b2.push(0x74);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(0x5A); b2.push(0x73);
    b2.push(0x36); b2.push(2); b2.push(0);
    b2.push(0x20); b2.push(2);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(2); b2.push(0x74);
    b2.push(0x28); b2.push(2); b2.push(0);
    b2.push(0x6A); b2.push(0x21); b2.push(2);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(1); b2.push(0x6A);
    b2.push(0x22); b2.push(1);
    b2.push(0x20); b2.push(0); b2.push(0x48); b2.push(0x0D); b2.push(0);
    b2.push(0x0B);
    b2.push(0x20); b2.push(2); b2.push(0x0B);
    gosling::encode_u32_leb(b2.len as! u32, code);
    code.append(b2[..]);

    // f3: f64_poly(n): local i:i32 (1), acc:f64 (2); loop n times: acc = acc * 1.0001 + 0.5
    var b3: u8[>..] = [];
    b3.push(2); b3.push(1); b3.push(0x7F); b3.push(1); b3.push(0x7C);
    b3.push(0x03); b3.push(0x40);
    b3.push(0x20); b3.push(2);
    // f64.const 1.0 (0x3FF0000000000000)
    b3.push(0x44); b3.push(0); b3.push(0); b3.push(0); b3.push(0); b3.push(0); b3.push(0); b3.push(0xF0); b3.push(0x3F);
    b3.push(0xA2);
    // f64.const 0.5 (0x3FE0000000000000)
    b3.push(0x44); b3.push(0); b3.push(0); b3.push(0); b3.push(0); b3.push(0); b3.push(0); b3.push(0xE0); b3.push(0x3F);
    b3.push(0xA0); b3.push(0x21); b3.push(2);
    b3.push(0x20); b3.push(1); b3.push(0x41); b3.push(1); b3.push(0x6A);
    b3.push(0x22); b3.push(1);
    b3.push(0x20); b3.push(0); b3.push(0x48); b3.push(0x0D); b3.push(0);
    b3.push(0x0B);
    b3.push(0x20); b3.push(2); b3.push(0xAA); b3.push(0x0B);
    gosling::encode_u32_leb(b3.len as! u32, code);
    code.append(b3[..]);

    // f4: host_loop(n): local i=1, acc=2; loop n times: acc = host_op(acc, i); i += 1
    var b4: u8[>..] = [];
    b4.push(1); b4.push(2); b4.push(0x7F);
    b4.push(0x03); b4.push(0x40);
    b4.push(0x20); b4.push(2); b4.push(0x20); b4.push(1); b4.push(0x10); b4.push(0);
    b4.push(0x21); b4.push(2);
    b4.push(0x20); b4.push(1); b4.push(0x41); b4.push(1); b4.push(0x6A);
    b4.push(0x22); b4.push(1);
    b4.push(0x20); b4.push(0); b4.push(0x48); b4.push(0x0D); b4.push(0);
    b4.push(0x0B);
    b4.push(0x20); b4.push(2); b4.push(0x0B);
    gosling::encode_u32_leb(b4.len as! u32, code);
    code.append(b4[..]);

    append_section(out, 10, code[..]);
}

fn main() {
    var wasm_bytes: u8[>..] = [];
    build_profile_wasm(wasm_bytes);

    let lim = gosling::SandboxLimits {
        max_memory_pages: 16,
        initial_fuel:     1000000000,
        enable_fuel:      true,
        ..
    };

    var mod = gosling::Module { .. };
    var inst = gosling::Instance { .. };
    assert(gosling::parse_module(mod, wasm_bytes[..], lim) == gosling::WasmError.Ok);
    assert(gosling::instantiate(inst, mod, lim) == gosling::TrapCode.None);

    var suite = lit::new_bench_suite("Gosling VM Stage Profile", 30);

    // 1. Cold start broken down by decode / validate / instantiate / first call
    lit::bench(suite, "ColdStart_FullPipeline") { b =>
        lit::bench_set_bytes(b, wasm_bytes.len);
        let a: gosling::Val[1] = [gosling::val_i32(10)];
        for _ in b.n {
            lit::prof_span("stage.decode") {
                assert(gosling::decode_module(mod, wasm_bytes[..], lim) == gosling::WasmError.Ok);
            };
            lit::prof_span("stage.validate") {
                assert(gosling::validate_module(mod) == gosling::WasmError.Ok);
            };
            lit::prof_span("stage.instantiate") {
                assert(gosling::instantiate(inst, mod, lim) == gosling::TrapCode.None);
            };
            lit::prof_span("stage.first_call") {
                let res, tr = gosling::call(inst, mod, "fib", a[..]);
                assert(tr == gosling::TrapCode.None && gosling::as_i32(res[0]) == 55);
            };
        }
    };

    // Re-prepare steady-state module & instance for hot execution benchmarks
    assert(gosling::parse_module(mod, wasm_bytes[..], lim) == gosling::WasmError.Ok);
    assert(gosling::instantiate(inst, mod, lim) == gosling::TrapCode.None);

    // 2. Recursive call dispatch (fib(16) = 987)
    lit::bench(suite, "Exec_Fib16_Fuel") { b =>
        let a: gosling::Val[1] = [gosling::val_i32(16)];
        for _ in b.n {
            gosling::set_fuel(inst, 100000000);
            lit::prof_span("stage.exec.fib16") {
                let res, tr = gosling::call(inst, mod, "fib", a[..]);
                assert(tr == gosling::TrapCode.None && gosling::as_i32(res[0]) == 987);
            };
        }
    };

    // 3. Linear memory load/store loop (256 u32 words = 1024 B)
    lit::bench(suite, "Exec_SumMem256") { b =>
        lit::bench_set_bytes(b, 1024);
        let a: gosling::Val[1] = [gosling::val_i32(256)];
        for _ in b.n {
            gosling::set_fuel(inst, 100000000);
            lit::prof_span("stage.exec.sum_mem") {
                let _, tr = gosling::call(inst, mod, "sum_mem", a[..]);
                assert(tr == gosling::TrapCode.None);
            };
        }
    };

    // 4. Floating-point f64 arithmetic loop (512 iters)
    lit::bench(suite, "Exec_F64Poly512") { b =>
        let a: gosling::Val[1] = [gosling::val_i32(512)];
        for _ in b.n {
            gosling::set_fuel(inst, 100000000);
            lit::prof_span("stage.exec.f64_poly") {
                let res, tr = gosling::call(inst, mod, "f64_poly", a[..]);
                assert(tr == gosling::TrapCode.None && gosling::as_i32(res[0]) == 256);
            };
        }
    };

    // 5. Sans-IO step loop with custom HostCall + cooperative fuel slicing
    lit::bench(suite, "Exec_SansIO_HostLoop32") { b =>
        let a: gosling::Val[1] = [gosling::val_i32(32)];
        for _ in b.n {
            gosling::set_fuel(inst, 20);
            lit::prof_span("stage.sans_io.step") {
                var exec = gosling::ExecState { .. };
                let ft, tr_b = gosling::begin_export_call(inst, mod, "host_loop", a[..], exec);
                assert(tr_b == gosling::TrapCode.None);
                while true {
                    let ev = gosling::step(inst, mod, exec);
                    match ev.kind {
                        Done => { break; },
                        OutOfFuel => { exec.fuel = 20; },
                        HostCall => {
                            let x = inst.regs[ev.args_base] as! u32;
                            let y = inst.regs[ev.args_base + 1] as! u32;
                            inst.regs[ev.args_base] = x + y;
                        },
                        _ => { assert(false); },
                    }
                }
                let res, tr_f = gosling::finish_export_call(inst, mod, ft, 0);
                assert(tr_f == gosling::TrapCode.None && gosling::as_i32(res[0]) == 496);
            };
        }
    };

    lit::finish_bench_suite(suite);
}
