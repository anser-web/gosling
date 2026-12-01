// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -o %t.exe %s
// RUN: %t.exe
// Tests caller-controlled Sans-IO execution: custom host imports, cooperative
// fuel yielding/resumption, memory.grow interception, and re-entrant Wasm calls.
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_section(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

// Builds a module importing `env.host_op(i32, i32) -> i32` and exporting:
//   - `use_host(a: i32, b: i32) -> i32` = host_op(a, b) + 1
//   - `sum_loop(n: i32) -> i32` = sum(1..n) using a loop (tests fuel yield/resume)
//   - `grow_mem(pages: i32) -> i32` = memory.grow(pages)
//   - `reentrant(x: i32) -> i32` = host_op(x, 10) where host calls `helper(x)` on same Instance
//   - `helper(x: i32) -> i32` = x * 3 + 7
fn build_sans_io_module(out: u8[>..]&) {
    // Magic + version
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Type section (2 types):
    //   type 0: (i32, i32) -> i32
    //   type 1: (i32) -> i32
    let types: u8[13] = [
        2,
        0x60, 2, 0x7F, 0x7F, 1, 0x7F,
        0x60, 1, 0x7F, 1, 0x7F,
        0,
    ];
    append_section(out, 1, types[0..12]);

    // Import section: env.host_op (func, type 0)
    var imp: u8[>..] = [];
    imp.push(1);
    imp.push(3); imp.append("env");
    imp.push(7); imp.append("host_op");
    imp.push(0x00); imp.push(0);
    append_section(out, 2, imp[..]);

    // Function section (5 internal functions: idx 1..5):
    //   fn 1 (use_host):  type 0
    //   fn 2 (sum_loop):  type 1
    //   fn 3 (grow_mem):  type 1
    //   fn 4 (reentrant): type 1
    //   fn 5 (helper):    type 1
    let funcs: u8[6] = [5, 0, 1, 1, 1, 1];
    append_section(out, 3, funcs[..]);

    // Memory section: 1 memory, min=1, max=8
    let mems: u8[4] = [1, 0x01, 1, 8];
    append_section(out, 5, mems[..]);

    // Export section
    var exps: u8[>..] = [];
    exps.push(5);
    exps.push(8); exps.append("use_host");  exps.push(0x00); exps.push(1);
    exps.push(8); exps.append("sum_loop");  exps.push(0x00); exps.push(2);
    exps.push(8); exps.append("grow_mem");  exps.push(0x00); exps.push(3);
    exps.push(9); exps.append("reentrant"); exps.push(0x00); exps.push(4);
    exps.push(6); exps.append("helper");    exps.push(0x00); exps.push(5);
    append_section(out, 7, exps[..]);

    // Code section (5 bodies)
    var code: u8[>..] = [];
    code.push(5);

    // fn 1: use_host(a, b) = host_op(a, b) + 1
    let b1: u8[10] = [
        0,
        0x20, 0, 0x20, 1, 0x10, 0,
        0x41, 1, 0x6A,
    ];
    gosling::encode_u32_leb(11, code);
    code.append(b1[..]);
    code.push(0x0B);

    // fn 2: sum_loop(n) -> local 1 = acc, local 2 = i; while i < n { i += 1; acc += i; } return acc
    let b2: u8[29] = [
        1, 2, 0x7F, // 2 i32 locals (acc=1, i=2)
        0x03, 0x40, // loop
        0x20, 2, 0x41, 1, 0x6A, 0x22, 2, // i = i + 1 (tee 2)
        0x20, 1, 0x6A, 0x21, 1,          // acc = acc + i
        0x20, 2, 0x20, 0, 0x48,          // i < n
        0x0D, 0,                         // br_if 0
        0x0B,
        0x20, 1,
        0x0B,
        0,
    ];
    gosling::encode_u32_leb(28, code);
    code.append(b2[0..28]);

    // fn 3: grow_mem(pages) = memory.grow(pages)
    let b3: u8[6] = [0, 0x20, 0, 0x40, 0x00, 0x0B];
    gosling::encode_u32_leb(6, code);
    code.append(b3[..]);

    // fn 4: reentrant(x) = host_op(x, 10) + x
    let b4: u8[12] = [0, 0x20, 0, 0x41, 10, 0x10, 0, 0x20, 0, 0x6A, 0x0B, 0];
    gosling::encode_u32_leb(11, code);
    code.append(b4[0..11]);

    // fn 5: helper(x) = x * 3 + 7
    let b5: u8[10] = [0, 0x20, 0, 0x41, 3, 0x6C, 0x41, 7, 0x6A, 0x0B];
    gosling::encode_u32_leb(10, code);
    code.append(b5[..]);

    append_section(out, 10, code[..]);
}

fn test_sans_io_engine(t: lit::T&) {
    var wasm_bytes: u8[>..] = [];
    build_sans_io_module(wasm_bytes);

    var mod = gosling::Module { .. };
    var inst = gosling::Instance { .. };
    let lim = gosling::SandboxLimits { enable_fuel: true, initial_fuel: 100000, .. };

    t.run("sans-io custom non-WASI host import") { sub =>
        sub.assert_eq(gosling::parse_module(mod, wasm_bytes[..], lim), gosling::WasmError.Ok, "parse");
        sub.assert_eq(gosling::instantiate(inst, mod, lim), gosling::TrapCode.None, "instantiate");

        var exec = gosling::ExecState { .. };
        let args: gosling::Val[2] = [gosling::val_i32(6), gosling::val_i32(7)];
        let ft, tr = gosling::begin_export_call(inst, mod, "use_host", args[..], exec);
        sub.assert_eq(tr, gosling::TrapCode.None, "begin_export_call");

        var host_calls: i64 = 0;
        while true {
            let ev = gosling::step(inst, mod, exec);
            if ev.kind == gosling::StepKind.Done { break; }
            sub.assert_eq(ev.kind, gosling::StepKind.HostCall, "expected HostCall");
            let imp = mod.import_funcs[ev.import_idx as i64];
            sub.assert_eq(imp.module_name[..], "env", "import module");
            sub.assert_eq(imp.field_name[..], "host_op", "import field");
            let a = (inst.regs[ev.args_base] as! u32) as! i32;
            let b = (inst.regs[ev.args_base + 1] as! u32) as! i32;
            inst.regs[ev.args_base] = (a * b) as! u32;
            host_calls += 1;
        }
        let res, tr_f = gosling::finish_export_call(inst, mod, ft, 0);
        sub.assert_eq(tr_f, gosling::TrapCode.None, "finish_export_call");
        sub.assert_eq(host_calls, 1, "exactly 1 custom host call");
        sub.assert_eq(gosling::as_i32(res[0]), 43, "6 * 7 + 1 = 43");
    };

    t.run("sans-io cooperative fuel yield and resume") { sub =>
        gosling::set_fuel(inst, 20);
        var exec = gosling::ExecState { .. };
        let args: gosling::Val[1] = [gosling::val_i32(100)];
        let ft, tr = gosling::begin_export_call(inst, mod, "sum_loop", args[..], exec);
        sub.assert_eq(tr, gosling::TrapCode.None, "begin sum_loop");

        var yields: i64 = 0;
        while true {
            let ev = gosling::step(inst, mod, exec);
            if ev.kind == gosling::StepKind.Done { break; }
            sub.assert_eq(ev.kind, gosling::StepKind.OutOfFuel, "expected OutOfFuel yield");
            yields += 1;
            exec.fuel = 25;
        }
        let res, tr_f = gosling::finish_export_call(inst, mod, ft, 0);
        sub.assert_eq(tr_f, gosling::TrapCode.None, "finish sum_loop");
        sub.assert_true(yields >= 5, "yielded multiple times on fuel slices");
        sub.assert_eq(gosling::as_i32(res[0]), 5050, "resumed sum(1..100) == 5050");
    };

    t.run("sans-io memory.grow interception policy") { sub =>
        gosling::set_fuel(inst, 10000);
        var exec = gosling::ExecState { .. };
        let args: gosling::Val[1] = [gosling::val_i32(2)];
        let ft, tr = gosling::begin_export_call(inst, mod, "grow_mem", args[..], exec, 0, 0, true);
        sub.assert_eq(tr, gosling::TrapCode.None, "begin grow_mem");

        let ev1 = gosling::step(inst, mod, exec);
        sub.assert_eq(ev1.kind, gosling::StepKind.MemoryGrow, "intercepted memory.grow");
        sub.assert_eq(ev1.grow_delta, 2, "delta == 2");
        inst.regs[ev1.grow_dst] = 0xFFFFFFFF;
        let ev2 = gosling::step(inst, mod, exec);
        sub.assert_eq(ev2.kind, gosling::StepKind.Done, "done after denied grow");
        let res, _ = gosling::finish_export_call(inst, mod, ft, 0);
        sub.assert_eq(gosling::as_i32(res[0]), -1, "denied grow returns -1");
        sub.assert_eq(inst.mem.pages, 1, "memory pages unchanged");
    };

    t.run("sans-io re-entrant Wasm -> Host -> Wasm on same Instance") { sub =>
        gosling::set_fuel(inst, 10000);
        var outer = gosling::ExecState { .. };
        let args: gosling::Val[1] = [gosling::val_i32(5)];
        let ft, tr = gosling::begin_export_call(inst, mod, "reentrant", args[..], outer);
        sub.assert_eq(tr, gosling::TrapCode.None, "begin reentrant");

        let ev = gosling::step(inst, mod, outer);
        sub.assert_eq(ev.kind, gosling::StepKind.HostCall, "outer yielded HostCall");
        let x = (inst.regs[ev.args_base] as! u32) as! i32;
        let y = (inst.regs[ev.args_base + 1] as! u32) as! i32;

        let inner_fp = outer.base_fp + outer.fp + gosling::MAX_FRAME_SLOTS;
        let inner_csp = outer.base_csp + outer.csp;
        var inner = gosling::ExecState { .. };
        let in_args: gosling::Val[1] = [gosling::val_i32(x + y)];
        let in_ft, tr_in = gosling::begin_export_call(inst, mod, "helper", in_args[..], inner, inner_fp, inner_csp);
        sub.assert_eq(tr_in, gosling::TrapCode.None, "begin nested helper");
        let ev_in = gosling::step(inst, mod, inner);
        sub.assert_eq(ev_in.kind, gosling::StepKind.Done, "nested helper done");
        let in_res, _ = gosling::finish_export_call(inst, mod, in_ft, inner_fp);

        inst.regs[ev.args_base] = gosling::as_u32(in_res[0]);
        let ev_done = gosling::step(inst, mod, outer);
        sub.assert_eq(ev_done.kind, gosling::StepKind.Done, "outer resumed to Done");
        let out_res, _ = gosling::finish_export_call(inst, mod, ft, 0);
        sub.assert_eq(gosling::as_i32(out_res[0]), 57, "re-entrant result == 57");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling Sans-IO Execution Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Sans-IO HostCall, Fuel Yield, MemoryGrow & Re-Entrancy", test_sans_io_engine);
    let ok = lit::finish(runner);
    assert(ok);
}
