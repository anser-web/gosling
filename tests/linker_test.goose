// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe | %FileCheck %s

// Verifies multi-module `Linker` cross-module function calls, shared linear memory,
// shared mutable globals, shared table `call_indirect`, and link-time error traps
// across both Interpreter and x86-64 Baseline JIT.
import std;
import gosling from "..";

fn build_exporter_wasm(out: u8[>..]&) {
    out.clear();
    // Module A:
    //   (type (func (param i32) (result i32)))
    //   (func $add10 (param i32) (result i32) local.get 0 i32.const 10 i32.add)
    //   (table 2 4 funcref)
    //   (memory 1 2)
    //   (global $ctr (mut i32) (i32.const 40))
    //   (elem (i32.const 0) $add10)
    //   (data (i32.const 0) "\2A\00\00\00")
    //   (export "add10" (func 0))
    //   (export "tbl" (table 0))
    //   (export "mem" (memory 0))
    //   (export "ctr" (global 0))
    let bytes: u8[102] = [
        0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
        // Type section (id=1): 1 type: (i32) -> (i32)
        0x01, 0x06, 0x01, 0x60, 0x01, 0x7F, 0x01, 0x7F,
        // Func section (id=3): 1 func of type 0
        0x03, 0x02, 0x01, 0x00,
        // Table section (id=4): 1 table funcref min=2 max=4
        0x04, 0x05, 0x01, 0x70, 0x01, 0x02, 0x04,
        // Memory section (id=5): 1 memory min=1 max=2
        0x05, 0x04, 0x01, 0x01, 0x01, 0x02,
        // Global section (id=6): 1 mut i32 = 40
        0x06, 0x06, 0x01, 0x7F, 0x01, 0x41, 0x28, 0x0B,
        // Export section (id=7): "add10"(f0), "tbl"(t0), "mem"(m0), "ctr"(g0)
        0x07, 0x1B, 0x04,
        0x05, 0x61, 0x64, 0x64, 0x31, 0x30, 0x00, 0x00,
        0x03, 0x74, 0x62, 0x6C, 0x01, 0x00,
        0x03, 0x6D, 0x65, 0x6D, 0x02, 0x00,
        0x03, 0x63, 0x74, 0x72, 0x03, 0x00,
        // Elem section (id=9): table 0 offset 0 -> [func 0]
        0x09, 0x07, 0x01, 0x00, 0x41, 0x00, 0x0B, 0x01, 0x00,
        // Code section (id=10): local.get 0; i32.const 10; i32.add; end
        0x0A, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x41, 0x0A, 0x6A, 0x0B,
        // Data section (id=11): mem 0 offset 0 -> [42, 0, 0, 0]
        0x0B, 0x0A, 0x01, 0x00, 0x41, 0x00, 0x0B, 0x04, 0x2A, 0x00, 0x00, 0x00,
    ];
    out.append(bytes[..]);
}

fn build_importer_wasm(out: u8[>..]&) {
    out.clear();
    // Module B:
    //   (type (func (param i32) (result i32)))
    //   (type (func (result i32)))
    //   (import "A" "add10" (func $add10 (type 0)))
    //   (import "A" "tbl" (table 2 4 funcref))
    //   (import "A" "mem" (memory 1 2))
    //   (import "A" "ctr" (global $ctr (mut i32)))
    //   (func $run (result i32)
    //     ;; ctr += 2 (40 -> 42), return add10(ctr) + call_indirect(0, mem[0])
    //     global.get 0; i32.const 2; i32.add; global.set 0;
    //     global.get 0; call 0;
    //     i32.const 0; i32.load; i32.const 0; call_indirect (type 0) (table 0);
    //     i32.add)
    //   (export "run" (func 1))
    let bytes: u8[104] = [
        0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
        // Type section: type0=(i32)->(i32), type1=()->(i32)
        0x01, 0x0A, 0x02, 0x60, 0x01, 0x7F, 0x01, 0x7F, 0x60, 0x00, 0x01, 0x7F,
        // Import section: A.add10, A.tbl, A.mem, A.ctr
        0x02, 0x29, 0x04,
        0x01, 0x41, 0x05, 0x61, 0x64, 0x64, 0x31, 0x30, 0x00, 0x00,
        0x01, 0x41, 0x03, 0x74, 0x62, 0x6C, 0x01, 0x70, 0x01, 0x02, 0x04,
        0x01, 0x41, 0x03, 0x6D, 0x65, 0x6D, 0x02, 0x01, 0x01, 0x02,
        0x01, 0x41, 0x03, 0x63, 0x74, 0x72, 0x03, 0x7F, 0x01,
        // Func section: 1 func of type 1
        0x03, 0x02, 0x01, 0x01,
        // Export section: "run" -> func 1
        0x07, 0x07, 0x01, 0x03, 0x72, 0x75, 0x6E, 0x00, 0x01,
        // Code section: body length 24
        0x0A, 0x1A, 0x01, 0x18, 0x00,
        0x23, 0x00, 0x41, 0x02, 0x6A, 0x24, 0x00,
        0x23, 0x00, 0x10, 0x00,
        0x41, 0x00, 0x28, 0x02, 0x00, 0x41, 0x00, 0x11, 0x00, 0x00,
        0x6A, 0x0B,
    ];
    out.append(bytes[..]);
}

fn build_bad_import_wasm(out: u8[>..]&, wrong_type: bool) {
    out.clear();
    if !wrong_type {
        // Imports missing "A"."nope" (func ()->())
        let bytes: u8[26] = [
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
            0x01, 0x04, 0x01, 0x60, 0x00, 0x00,
            0x02, 0x0A, 0x01, 0x01, 0x41, 0x04, 0x6E, 0x6F, 0x70, 0x65, 0x00, 0x00,
        ];
        out.append(bytes[..]);
    } else {
        // Imports "A"."add10" with wrong signature ()->() instead of (i32)->(i32)
        let bytes: u8[27] = [
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
            0x01, 0x04, 0x01, 0x60, 0x00, 0x00,
            0x02, 0x0B, 0x01, 0x01, 0x41, 0x05, 0x61, 0x64, 0x64, 0x31, 0x30, 0x00, 0x00,
        ];
        out.append(bytes[..]);
    }
}

fn run_case(use_jit: bool) -> i32, i32, gosling::TrapCode, gosling::TrapCode {
    let limits = gosling::SandboxLimits { .. };
    var linker = gosling::Linker { .. };
    var smod = gosling::Module { .. };
    var sinst = gosling::Instance { .. };
    var sjit = gosling::JitModule { .. };
    defer gosling::jit_free(sjit);
    gosling::linker_init(linker, smod, sinst, sjit, limits, true);

    var buf: u8[>..] = [];
    var mod_a = gosling::Module { .. };
    build_exporter_wasm(buf);
    let err_a = gosling::parse_module(mod_a, buf[..], limits, true);
    assert(err_a == gosling::WasmError.Ok);
    let slot_a, tr_a = gosling::linker_instantiate(linker, smod, sinst, sjit, mod_a, "$A", use_jit);
    assert(tr_a == gosling::TrapCode.None && slot_a >= 0);
    assert(gosling::linker_register(linker, slot_a, "A"));

    var mod_b = gosling::Module { .. };
    build_importer_wasm(buf);
    let err_b = gosling::parse_module(mod_b, buf[..], limits, true);
    assert(err_b == gosling::WasmError.Ok);
    let slot_b, tr_b = gosling::linker_instantiate(linker, smod, sinst, sjit, mod_b, "$B", use_jit);
    assert(tr_b == gosling::TrapCode.None && slot_b >= 0);

    let no_args: gosling::Val[..1] = [];
    var res: gosling::Val[..32] = [];
    let tr_c = gosling::linker_call(linker, smod, sinst, sjit, slot_b, "run", no_args[..], use_jit, res);
    assert(tr_c == gosling::TrapCode.None && res.len == 1);
    let gval, ok_g = gosling::linker_get_global(linker, smod, sinst, slot_a, "ctr");
    assert(ok_g);

    var mod_bad1 = gosling::Module { .. };
    build_bad_import_wasm(buf, false);
    assert(gosling::parse_module(mod_bad1, buf[..], limits, true) == gosling::WasmError.Ok);
    let _, tr_unk = gosling::linker_instantiate(linker, smod, sinst, sjit, mod_bad1, "", use_jit);

    var mod_bad2 = gosling::Module { .. };
    build_bad_import_wasm(buf, true);
    assert(gosling::parse_module(mod_bad2, buf[..], limits, true) == gosling::WasmError.Ok);
    let _, tr_inc = gosling::linker_instantiate(linker, smod, sinst, sjit, mod_bad2, "", use_jit);

    return gosling::as_i32(res[0]), gosling::as_i32(gval), tr_unk, tr_inc;
}

fn main() {
    let r_i, g_i, u_i, t_i = run_case(false);
    let r_j, g_j, u_j, t_j = run_case(true);
    // 52 (add10(42)) + 52 (call_indirect add10(mem[0]=42)) = 104, ctr = 42
    assert(r_i == 104 && r_j == 104);
    assert(g_i == 42 && g_j == 42);
    assert(u_i == gosling::TrapCode.UnknownImport && u_j == gosling::TrapCode.UnknownImport);
    assert(t_i == gosling::TrapCode.IncompatibleImportType && t_j == gosling::TrapCode.IncompatibleImportType);
    // CHECK: linker_test: sum=104 ctr=42 parity=ok
    print("linker_test: sum=", r_i, " ctr=", g_i, " parity=ok\n");
}
