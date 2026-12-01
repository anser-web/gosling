// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 --include %prof_hook -o %t.exe %s && %t.exe | %FileCheck %s
// CHECK: CONST_MEM_HOT_CALLS: OK (net=0 B, pool_allocs=0)
// CHECK: CONST_MEM_REUSE_COLD_START: OK (net=0 B, pool_allocs=0)
// CHECK: CONST_MEM_SANS_IO_STEP: OK (net=0 B, pool_allocs=0)
// CHECK: CONST_MEM_EXTERNREF_REUSE: OK (net=0 B, pool_allocs=0)
//
// Constant-memory and zero-allocation invariant suite powered by goose-lit %prof_hook.
// Verifies O(1) steady-state memory (0 B net data-stack growth, 0 pool allocations) across
// hot execution, repeated parse/instantiate cycles, Sans-IO stepping, and ExternRefTable reuse.
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_section(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

fn build_const_mem_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    let types: u8[12] = [2, 0x60, 2, 0x7F, 0x7F, 1, 0x7F, 0x60, 1, 0x7F, 1, 0x7F];
    append_section(out, 1, types[..]);

    var imp: u8[>..] = [];
    imp.push(1);
    imp.push(3); imp.append("env");
    imp.push(7); imp.append("host_op");
    imp.push(0x00); imp.push(0);
    append_section(out, 2, imp[..]);

    let funcs: u8[4] = [3, 1, 1, 1];
    append_section(out, 3, funcs[..]);

    let mem: u8[4] = [1, 0x01, 1, 4];
    append_section(out, 5, mem[..]);

    var exp: u8[>..] = [];
    exp.push(3);
    exp.push(3); exp.append("fib"); exp.push(0x00); exp.push(1);
    exp.push(7); exp.append("sum_mem"); exp.push(0x00); exp.push(2);
    exp.push(9); exp.append("host_loop"); exp.push(0x00); exp.push(3);
    append_section(out, 7, exp[..]);

    var code: u8[>..] = [];
    code.push(3);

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

    // f2: sum_mem(n)
    var b2: u8[>..] = [];
    b2.push(1); b2.push(2); b2.push(0x7F);
    b2.push(0x03); b2.push(0x40);
    b2.push(0x20); b2.push(1); b2.push(0x41); b2.push(2); b2.push(0x74);
    b2.push(0x20); b2.push(1); b2.push(0x36); b2.push(2); b2.push(0);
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

    // f3: host_loop(n)
    var b3: u8[>..] = [];
    b3.push(1); b3.push(2); b3.push(0x7F);
    b3.push(0x03); b3.push(0x40);
    b3.push(0x20); b3.push(2); b3.push(0x20); b3.push(1); b3.push(0x10); b3.push(0);
    b3.push(0x21); b3.push(2);
    b3.push(0x20); b3.push(1); b3.push(0x41); b3.push(1); b3.push(0x6A);
    b3.push(0x22); b3.push(1);
    b3.push(0x20); b3.push(0); b3.push(0x48); b3.push(0x0D); b3.push(0);
    b3.push(0x0B);
    b3.push(0x20); b3.push(2); b3.push(0x0B);
    gosling::encode_u32_leb(b3.len as! u32, code);
    code.append(b3[..]);

    append_section(out, 10, code[..]);
}

fn assert_stage_const_mem(stage_name: const u8[:], label: const u8[:]) {
    let sid = lit::prof_find_stage(stage_name);
    assert(sid >= 0);
    let net_b = lit::prof_stage_net_bytes(sid);
    let allocs = lit::prof_stage_pool_allocs(sid);
    if net_b != 0 || allocs != 0 {
        print("FAIL ", label, ": net_bytes=", net_b, " pool_allocs=", allocs, "\n");
        assert(false);
    }
    print(label, ": OK (net=", net_b, " B, pool_allocs=", allocs, ")\n");
}

fn main() {
    var wasm: u8[>..] = [];
    build_const_mem_wasm(wasm);
    let lim = gosling::SandboxLimits {
        max_memory_pages: 8,
        initial_fuel:     100000000,
        enable_fuel:      true,
        ..
    };

    var mod = gosling::Module { .. };
    var inst = gosling::Instance { .. };
    var probe: u8[>..] = [];
    var diag:  u8[>..] = [];

    // Warm-up: establish steady-state capacity on Module and Instance
    assert(gosling::parse_module(mod, wasm[..], lim) == gosling::WasmError.Ok);
    assert(gosling::instantiate(inst, mod, lim) == gosling::TrapCode.None);
    let fib_arg: gosling::Val[1] = [gosling::val_i32(12)];
    let mem_arg: gosling::Val[1] = [gosling::val_i32(128)];
    let _, tr_w1 = gosling::call(inst, mod, "fib", fib_arg[..]);
    let _, tr_w2 = gosling::call(inst, mod, "sum_mem", mem_arg[..]);
    assert(tr_w1 == gosling::TrapCode.None && tr_w2 == gosling::TrapCode.None);

    // 1. Hot execution: 100 repeated calls must have 0 B surviving data-stack growth & 0 pool allocs
    lit::prof_reset();
    let ok_hot = lit::verify_zero_allocs(probe, diag) {
        lit::prof_span("const.hot_calls") {
            for _ in 100 {
                gosling::set_fuel(inst, 100000000);
                let r1, t1 = gosling::call(inst, mod, "fib", fib_arg[..]);
                let r2, t2 = gosling::call(inst, mod, "sum_mem", mem_arg[..]);
                assert(t1 == gosling::TrapCode.None && gosling::as_i32(r1[0]) == 144);
                assert(t2 == gosling::TrapCode.None && gosling::as_i32(r2[0]) == 8128);
            }
        };
    };
    assert(ok_hot);
    assert_stage_const_mem("const.hot_calls", "CONST_MEM_HOT_CALLS");

    // 2. Repeated parse_module + instantiate + call on reused Module/Instance: 0 B surviving growth
    lit::prof_reset();
    let ok_cold = lit::verify_zero_allocs(probe, diag) {
        lit::prof_span("const.reuse_cold_start") {
            for _ in 50 {
                assert(gosling::parse_module(mod, wasm[..], lim) == gosling::WasmError.Ok);
                assert(gosling::instantiate(inst, mod, lim) == gosling::TrapCode.None);
                let r1, t1 = gosling::call(inst, mod, "fib", fib_arg[..]);
                assert(t1 == gosling::TrapCode.None && gosling::as_i32(r1[0]) == 144);
            }
        };
    };
    assert(ok_cold);
    assert_stage_const_mem("const.reuse_cold_start", "CONST_MEM_REUSE_COLD_START");

    // 3. Repeated Sans-IO step loop with HostCall + OutOfFuel yield/resume: 0 B surviving growth
    let h_arg: gosling::Val[1] = [gosling::val_i32(16)];
    // Warm up once
    {
        gosling::set_fuel(inst, 10);
        var ex = gosling::ExecState { .. };
        let ft, tb = gosling::begin_export_call(inst, mod, "host_loop", h_arg[..], ex);
        assert(tb == gosling::TrapCode.None);
        while true {
            let ev = gosling::step(inst, mod, ex);
            if ev.kind == gosling::StepKind.Done { break; }
            if ev.kind == gosling::StepKind.OutOfFuel { ex.fuel = 10; continue; }
            assert(ev.kind == gosling::StepKind.HostCall);
            inst.regs[ev.args_base] = (inst.regs[ev.args_base] as! u32) + (inst.regs[ev.args_base + 1] as! u32);
        }
        let _, tf = gosling::finish_export_call(inst, mod, ft, 0);
        assert(tf == gosling::TrapCode.None);
    }
    lit::prof_reset();
    let ok_sio = lit::verify_zero_allocs(probe, diag) {
        lit::prof_span("const.sans_io_step") {
            for _ in 50 {
                gosling::set_fuel(inst, 10);
                var ex = gosling::ExecState { .. };
                let ft, tb = gosling::begin_export_call(inst, mod, "host_loop", h_arg[..], ex);
                assert(tb == gosling::TrapCode.None);
                while true {
                    let ev = gosling::step(inst, mod, ex);
                    if ev.kind == gosling::StepKind.Done { break; }
                    if ev.kind == gosling::StepKind.OutOfFuel { ex.fuel = 10; continue; }
                    assert(ev.kind == gosling::StepKind.HostCall);
                    inst.regs[ev.args_base] =
                        (inst.regs[ev.args_base] as! u32) + (inst.regs[ev.args_base + 1] as! u32);
                }
                let res, tf = gosling::finish_export_call(inst, mod, ft, 0);
                assert(tf == gosling::TrapCode.None && gosling::as_i32(res[0]) == 120);
            }
        };
    };
    assert(ok_sio);
    assert_stage_const_mem("const.sans_io_step", "CONST_MEM_SANS_IO_STEP");

    // 4. ExternRefTable alloc/free reuse: 0 B surviving growth after warmup
    var refs = gosling::ExternRefTable { .. };
    var handles = default<u32[8]>();
    for i in 8 {
        let h, ok = gosling::externref_alloc(refs, (i + 1) as u64);
        assert(ok);
        handles[i] = h;
    }
    for i in 8 { assert(gosling::externref_free(refs, handles[i])); }

    lit::prof_reset();
    let ok_ext = lit::verify_zero_allocs(probe, diag) {
        lit::prof_span("const.externref_reuse") {
            for r in 100 {
                for i in 8 {
                    let h, ok = gosling::externref_alloc(refs, ((r * 8 + i) + 1) as u64);
                    assert(ok);
                    let tag, ok_g = gosling::externref_get(refs, h);
                    assert(ok_g && tag == ((r * 8 + i) + 1) as u64);
                    handles[i] = h;
                }
                for i in 8 { assert(gosling::externref_free(refs, handles[i])); }
            }
        };
    };
    assert(ok_ext);
    assert_stage_const_mem("const.externref_reuse", "CONST_MEM_EXTERNREF_REUSE");
}
