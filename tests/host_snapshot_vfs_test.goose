// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 --include %prof_hook -o %t.exe %s
// RUN: %t.exe
// End-to-end verification of HostRouter + typed ABI/memory helpers (Interp & JIT),
// InstanceSnapshot/restore/fork (including O(1) constant-memory reuse), and
// Sans-IO in-memory WASI VFS syscalls + path-traversal & cap security invariants.
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn append_sec(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

fn push_name(dst: u8[>..]&, s: const u8[:]) {
    gosling::encode_u32_leb(s.len as! u32, dst);
    dst.append(s);
}

// ---- 1. HostRouter + Typed ABI & Guest Memory Helpers (Interp & JIT) -------

const HID_FMA:        u32 = 10;
const HID_SCALE_F32:  u32 = 20;
const HID_MIX64:      u32 = 30;
const HID_ECHO_UPPER: u32 = 40;

fn build_host_router_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    var types: u8[>..] = [];
    types.push(5);
    let t0: u8[7] = [0x60, 3, 0x7C, 0x7C, 0x7C, 1, 0x7C];
    let t1: u8[6] = [0x60, 2, 0x7D, 0x7D, 1, 0x7D];
    let t2: u8[6] = [0x60, 2, 0x7E, 0x7F, 1, 0x7E];
    let t3: u8[6] = [0x60, 2, 0x7F, 0x7F, 1, 0x7F];
    let t4: u8[4] = [0x60, 0, 1, 0x7E];
    types.append(t0[..]); types.append(t1[..]); types.append(t2[..]);
    types.append(t3[..]); types.append(t4[..]);
    append_sec(out, 1, types[..]);

    var imp: u8[>..] = [];
    imp.push(4);
    push_name(imp, "math"); push_name(imp, "fma");        imp.push(0x00); imp.push(0);
    push_name(imp, "math"); push_name(imp, "scale_f32");  imp.push(0x00); imp.push(1);
    push_name(imp, "sys");  push_name(imp, "mix64");      imp.push(0x00); imp.push(2);
    push_name(imp, "str");  push_name(imp, "echo_upper"); imp.push(0x00); imp.push(3);
    append_sec(out, 2, imp[..]);

    let funcs: u8[2] = [1, 4];
    append_sec(out, 3, funcs[..]);
    let mems: u8[4] = [1, 0x01, 1, 4];
    append_sec(out, 5, mems[..]);

    var exps: u8[>..] = [];
    exps.push(1);
    push_name(exps, "run_all"); exps.push(0x00); exps.push(4);
    append_sec(out, 7, exps[..]);

    // run_all(): mix64(trunc_s(fma(2.5, 4.0, 1.5)) + trunc_s(scale_f32(3.0, 5.0)), echo_upper(64, 128))
    var b: u8[>..] = [];
    b.push(0);
    let c_25: u8[9] = [0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x40];
    let c_40: u8[9] = [0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x40];
    let c_15: u8[9] = [0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xF8, 0x3F];
    let f_30: u8[5] = [0x43, 0x00, 0x00, 0x40, 0x40];
    let f_50: u8[5] = [0x43, 0x00, 0x00, 0xA0, 0x40];
    b.append(c_25[..]); b.append(c_40[..]); b.append(c_15[..]);
    b.push(0x10); b.push(0); b.push(0xB0);
    b.append(f_30[..]); b.append(f_50[..]);
    b.push(0x10); b.push(1); b.push(0xAE); b.push(0x7C);
    b.push(0x41); gosling::encode_i32_leb(64, b);
    b.push(0x41); gosling::encode_i32_leb(128, b);
    b.push(0x10); b.push(3);
    b.push(0x10); b.push(2); b.push(0x0B);

    var code: u8[>..] = [];
    code.push(1);
    gosling::encode_u32_leb(b.len as! u32, code);
    code.append(b[..]);
    append_sec(out, 10, code[..]);

    var data: u8[>..] = [];
    data.push(1); data.push(0);
    data.push(0x41); gosling::encode_i32_leb(64, data); data.push(0x0B);
    gosling::encode_u32_leb(8, data);
    data.append("gosling"); data.push(0);
    append_sec(out, 11, data[..]);
}

fn dispatch_custom_host(inst: gosling::Instance&, table: const gosling::HostBindingTable&, ev: gosling::StepEvent) -> bool {
    let hid, ok = gosling::host_lookup_handler(table, ev.import_idx);
    guard ok else { return false; }
    match hid {
        HID_FMA => {
            let a, ok0 = gosling::host_arg_f64(inst, ev.args_base, 0);
            let b, ok1 = gosling::host_arg_f64(inst, ev.args_base, 1);
            let c, ok2 = gosling::host_arg_f64(inst, ev.args_base, 2);
            guard ok0 && ok1 && ok2 else { return false; }
            return gosling::host_ret_f64(inst, ev.args_base, a * b + c);
        },
        HID_SCALE_F32 => {
            let a, ok0 = gosling::host_arg_f32(inst, ev.args_base, 0);
            let b, ok1 = gosling::host_arg_f32(inst, ev.args_base, 1);
            guard ok0 && ok1 else { return false; }
            return gosling::host_ret_f32(inst, ev.args_base, a * b);
        },
        HID_MIX64 => {
            let x, ok0 = gosling::host_arg_i64(inst, ev.args_base, 0);
            let y, ok1 = gosling::host_arg_i32(inst, ev.args_base, 1);
            guard ok0 && ok1 else { return false; }
            return gosling::host_ret_i64(inst, ev.args_base, x * 100 + y);
        },
        HID_ECHO_UPPER => {
            let src_ptr, ok0 = gosling::host_arg_i32(inst, ev.args_base, 0);
            let dst_ptr, ok1 = gosling::host_arg_i32(inst, ev.args_base, 1);
            guard ok0 && ok1 else { return false; }
            let cstr, ok_c = gosling::guest_read_cstr(inst, src_ptr as! u32, 32);
            guard ok_c else { return false; }
            var up: u8[..64] = [];
            for ch in cstr {
                let b_up: u8 = if ch >= 'a' && ch <= 'z' { ch - 32 } else { ch };
                up.push(b_up);
            }
            guard gosling::guest_write_bytes(inst, dst_ptr as! u32, up[..]) else { return false; }
            return gosling::host_ret_i32(inst, ev.args_base, up.len as! i32);
        },
        _ => { return false; },
    }
}

fn test_host_router_and_memory(t: lit::T&) {
    var wasm: u8[>..] = [];
    build_host_router_wasm(wasm);
    var mod = gosling::Module { .. };
    var inst = gosling::Instance { .. };
    let lim = gosling::SandboxLimits { enable_fuel: true, initial_fuel: 100000, .. };

    t.run("HostRouter registration, binding, and Interp + JIT execution parity") { sub =>
        sub.assert_eq(gosling::parse_module(mod, wasm[..], lim), gosling::WasmError.Ok, "parse");

        var router = gosling::HostRouter { max_routes: 4, .. };
        sub.assert_false(gosling::host_router_register(router, "", "fma", HID_FMA), "reject empty module");
        sub.assert_false(gosling::host_router_register(router, "math", "fma", gosling::HOST_HANDLER_UNBOUND), "reject unbound id");
        sub.assert_true(gosling::host_router_register(router, "math", "fma", 999), "register initial");
        sub.assert_true(gosling::host_router_register(router, "math", "fma", HID_FMA), "update route in place");
        sub.assert_true(gosling::host_router_register(router, "math", "scale_f32", HID_SCALE_F32), "register scale");
        sub.assert_true(gosling::host_router_register(router, "sys", "mix64", HID_MIX64), "register mix64");
        sub.assert_true(gosling::host_router_register(router, "str", "echo_upper", HID_ECHO_UPPER), "register echo");
        sub.assert_false(gosling::host_router_register(router, "extra", "overflow", 50), "enforce max_routes cap");

        var table = gosling::HostBindingTable { .. };
        let bound, all_bound = gosling::bind_module_imports(router, mod, table);
        sub.assert_eq(bound, 4, "all 4 imports bound");
        sub.assert_true(all_bound, "all_bound == true");

        // Interpreter (`step`) and x86-64 JIT (`jit_step`) with the exact same HostBindingTable
        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        let _ = gosling::jit_compile_module(jit, mod);
        let empty: gosling::Val[..1] = [];
        for mode in 2 {
            sub.assert_eq(gosling::instantiate(inst, mod, lim), gosling::TrapCode.None, "instantiate");
            var exec = gosling::ExecState { .. };
            let ft, tr_b = gosling::begin_export_call(inst, mod, "run_all", empty[..], exec);
            sub.assert_eq(tr_b, gosling::TrapCode.None, "begin");
            while true {
                let ev = if mode == 0 { gosling::step(inst, mod, exec) } else { gosling::jit_step(inst, mod, jit, exec) };
                if ev.kind == gosling::StepKind.Done { break; }
                sub.assert_eq(ev.kind, gosling::StepKind.HostCall, "HostCall");
                sub.assert_true(dispatch_custom_host(inst, table, ev), "host dispatch");
            }
            let res, tr_f = gosling::finish_export_call(inst, mod, ft, 0);
            sub.assert_true(tr_f == gosling::TrapCode.None && gosling::as_i64(res[0]) == 2607, "result == 2607");
            let echoed, ok_s = gosling::guest_read_slice(inst, 128, 7);
            sub.assert_true(ok_s && echoed == "GOSLING", "uppercased guest string parity");
        }

        // Negative bounds checks on guest memory & ABI helpers
        let _, bad_slice = gosling::guest_read_slice(inst, 65530, 16);
        sub.assert_false(bad_slice, "OOB guest_read_slice fails closed");
        sub.assert_false(gosling::guest_write_bytes(inst, 65535, "AB"), "OOB guest_write_bytes fails closed");
        let _, short_cstr = gosling::guest_read_cstr(inst, 64, 4);
        sub.assert_false(short_cstr, "guest_read_cstr fails when NUL beyond max_len");
        let _, oob_arg = gosling::host_arg_i32(inst, 999999, 0);
        sub.assert_false(oob_arg, "OOB host_arg_i32 fails closed");
        sub.assert_false(gosling::host_ret_i32(inst, 999999, 1), "OOB host_ret_i32 fails closed");
        gosling::host_router_reset(router);
        let _, gone = gosling::host_router_resolve(router, "math", "fma");
        sub.assert_false(gone, "router reset clears routes");
    };
}

// ---- 2. InstanceSnapshot, Post-Trap Rollback, Fork & Constant Memory -------

fn build_snapshot_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    let types: u8[12] = [3, 0x60, 1, 0x7F, 0, 0x60, 0, 1, 0x7F, 0x60, 0, 0];
    append_sec(out, 1, types[..]);
    let funcs: u8[5] = [4, 0, 1, 1, 2];
    append_sec(out, 3, funcs[..]);
    let tbls: u8[5] = [1, 0x70, 0x01, 2, 4];
    append_sec(out, 4, tbls[..]);
    let mems: u8[4] = [1, 0x01, 1, 4];
    append_sec(out, 5, mems[..]);
    let globs: u8[6] = [1, 0x7F, 0x01, 0x41, 10, 0x0B];
    append_sec(out, 6, globs[..]);

    var exps: u8[>..] = [];
    exps.push(4);
    push_name(exps, "mutate");      exps.push(0x00); exps.push(0);
    push_name(exps, "read_state");  exps.push(0x00); exps.push(1);
    push_name(exps, "use_passive"); exps.push(0x00); exps.push(2);
    push_name(exps, "do_trap");     exps.push(0x00); exps.push(3);
    append_sec(out, 7, exps[..]);
    let dcnt: u8[1] = [1];
    append_sec(out, 12, dcnt[..]);

    var code: u8[>..] = [];
    code.push(4);
    let b0: u8[13] = [0, 0x41, 0, 0x20, 0, 0x36, 2, 0, 0x20, 0, 0x24, 0, 0x0B];
    gosling::encode_u32_leb(13, code); code.append(b0[..]);
    let b1: u8[10] = [0, 0x41, 0, 0x28, 2, 0, 0x23, 0, 0x6A, 0x0B];
    gosling::encode_u32_leb(10, code); code.append(b1[..]);
    let b2: u8[20] = [0, 0x41, 16, 0x41, 0, 0x41, 4, 0xFC, 8, 0, 0, 0xFC, 9, 0, 0x41, 16, 0x28, 2, 0, 0x0B];
    gosling::encode_u32_leb(20, code); code.append(b2[..]);
    let b3: u8[3] = [0, 0x00, 0x0B];
    gosling::encode_u32_leb(3, code); code.append(b3[..]);
    append_sec(out, 10, code[..]);

    let data: u8[7] = [1, 0x01, 4, 0x78, 0x56, 0x34, 0x12];
    append_sec(out, 11, data[..]);
}

fn test_snapshot_and_fork(t: lit::T&) {
    var wasm: u8[>..] = [];
    build_snapshot_wasm(wasm);
    var mod = gosling::Module { .. };
    var inst = gosling::Instance { .. };
    var snap = gosling::InstanceSnapshot { .. };
    let lim = gosling::SandboxLimits { max_memory_pages: 4, initial_fuel: 50000, enable_fuel: true, .. };
    let empty: gosling::Val[..1] = [];

    t.run("Snapshot -> mutate -> trap -> restore exact state + fork independence") { sub =>
        sub.assert_eq(gosling::parse_module(mod, wasm[..], lim), gosling::WasmError.Ok, "parse");
        sub.assert_false(gosling::snapshot_instance(snap, inst), "reject uninstantiated snapshot");
        sub.assert_eq(gosling::instantiate(inst, mod, lim), gosling::TrapCode.None, "instantiate");

        let dir_fd, ok_d = gosling::vfs_add_preopen_dir(inst, "/work");
        sub.assert_true(ok_d && dir_fd == 3, "preopen /work");
        sub.assert_true(gosling::vfs_add_file(inst, dir_fd, "state.txt", "warm-v1", false), "add state.txt");
        let m42: gosling::Val[1] = [gosling::val_i32(42)];
        let _, tr_m = gosling::call(inst, mod, "mutate", m42[..]);
        sub.assert_eq(tr_m, gosling::TrapCode.None, "mutate 42");
        sub.assert_eq(gosling::inst_table_set(inst, 0, 0, 1), gosling::TrapCode.None, "set table[0]=1");
        let saved_fuel = gosling::remaining_fuel(inst);
        sub.assert_true(gosling::snapshot_instance(snap, inst), "capture snapshot");

        // Mutate memory, globals, passive segment, table, VFS, then trap
        let m999: gosling::Val[1] = [gosling::val_i32(999)];
        let _, _ = gosling::call(inst, mod, "mutate", m999[..]);
        let r_p, tr_p = gosling::call(inst, mod, "use_passive", empty[..]);
        sub.assert_eq(tr_p, gosling::TrapCode.None, "first passive init ok");
        sub.assert_eq(gosling::as_i32(r_p[0]), 0x12345678, "passive payload");
        let _ = gosling::memory_grow(inst.mem, 1);
        let _ = gosling::inst_table_set(inst, 0, 0, 3);
        sub.assert_true(gosling::vfs_add_file(inst, dir_fd, "state.txt", "corrupted", false), "dirty vfs");
        let _, tr_u = gosling::call(inst, mod, "do_trap", empty[..]);
        sub.assert_eq(tr_u, gosling::TrapCode.Unreachable, "triggered trap");

        // Restore and verify bit-exact rollback
        sub.assert_true(gosling::restore_instance(inst, snap), "restore snapshot");
        sub.assert_eq(inst.mem.pages, 1 as u32, "pages rolled back to 1");
        sub.assert_eq(gosling::remaining_fuel(inst), saved_fuel, "fuel rolled back");
        let tv, tr_tg = gosling::inst_table_get(inst, 0, 0);
        sub.assert_true(tr_tg == gosling::TrapCode.None && tv == 1, "table[0] == 1 restored");
        let vfs_s, ok_vr = gosling::vfs_read_file(inst, dir_fd, "state.txt");
        sub.assert_true(ok_vr && vfs_s == "warm-v1", "VFS content rolled back");
        let rs, tr_rs = gosling::call(inst, mod, "read_state", empty[..]);
        sub.assert_true(tr_rs == gosling::TrapCode.None && gosling::as_i32(rs[0]) == 84, "42 + 42 == 84");
        let rp2, tr_p2 = gosling::call(inst, mod, "use_passive", empty[..]);
        sub.assert_true(tr_p2 == gosling::TrapCode.None && gosling::as_i32(rp2[0]) == 0x12345678, "passive segment live");

        // Fork pre-warmed instance into an isolated child
        sub.assert_true(gosling::restore_instance(inst, snap), "re-restore for fork");
        var child = gosling::Instance { .. };
        let tight_lim = gosling::SandboxLimits { max_memory_pages: 0, .. };
        sub.assert_false(gosling::fork_instance(child, inst, tight_lim), "fork fails closed on tight mem limit");

        let child_lim = gosling::SandboxLimits { max_memory_pages: 2, initial_fuel: 20000, enable_fuel: true, .. };
        sub.assert_true(gosling::fork_instance(child, inst, child_lim), "fork_instance ok");
        let m777: gosling::Val[1] = [gosling::val_i32(777)];
        let _, _ = gosling::call(child, mod, "mutate", m777[..]);
        sub.assert_true(gosling::vfs_add_file(child, dir_fd, "state.txt", "child-v2", false), "mutate child VFS");

        let rc, _ = gosling::call(child, mod, "read_state", empty[..]);
        let rp, _ = gosling::call(inst, mod, "read_state", empty[..]);
        sub.assert_eq(gosling::as_i32(rc[0]), 1554, "child isolated state");
        sub.assert_eq(gosling::as_i32(rp[0]), 84, "parent untouched by child");
        let pv, _ = gosling::vfs_read_file(inst, dir_fd, "state.txt");
        let cv, _ = gosling::vfs_read_file(child, dir_fd, "state.txt");
        sub.assert_true(pv == "warm-v1" && cv == "child-v2", "parent & child VFS independent");
    };

    t.run("Constant-memory repeated snapshot/restore cycles (0 B net growth)") { sub =>
        sub.assert_true(gosling::restore_instance(inst, snap), "warmup restore");
        sub.assert_true(gosling::snapshot_instance(snap, inst), "warmup snapshot");
        var probe: u8[>..] = [];
        var diag:  u8[>..] = [];
        let m55: gosling::Val[1] = [gosling::val_i32(55)];

        lit::prof_reset();
        let ok_zero = lit::verify_zero_allocs(probe, diag) {
            lit::prof_span("const.snapshot_restore") {
                for _ in 50 {
                    let _, tr1 = gosling::call(inst, mod, "mutate", m55[..]);
                    assert(tr1 == gosling::TrapCode.None);
                    assert(gosling::restore_instance(inst, snap));
                    assert(gosling::snapshot_instance(snap, inst));
                }
            };
        };
        sub.assert_true(ok_zero, "verify_zero_allocs");
        let sid = lit::prof_find_stage("const.snapshot_restore");
        sub.assert_true(sid >= 0, "stage found");
        sub.assert_eq(lit::prof_stage_net_bytes(sid), 0, "0 B net growth across 50 cycles");
        sub.assert_eq(lit::prof_stage_pool_allocs(sid), 0, "0 pool allocs across 50 cycles");
    };
}

// ---- 3. WASI Preview 1 VFS End-to-End & Security Negative Tests ------------

fn append_forward_fn(code: u8[>..]&, imp_idx: u8, nparams: i64) {
    var b: u8[>..] = [];
    b.push(0);
    for i in nparams { b.push(0x20); b.push(i as! u8); }
    b.push(0x10); b.push(imp_idx); b.push(0x0B);
    gosling::encode_u32_leb(b.len as! u32, code);
    code.append(b[..]);
}

fn build_wasi_vfs_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    var types: u8[>..] = [];
    types.push(8);
    let t0: u8[5]  = [0x60, 1, 0x7F, 1, 0x7F];
    let t1: u8[6]  = [0x60, 2, 0x7F, 0x7F, 1, 0x7F];
    let t2: u8[7]  = [0x60, 3, 0x7F, 0x7F, 0x7F, 1, 0x7F];
    let t3: u8[8]  = [0x60, 4, 0x7F, 0x7F, 0x7F, 0x7F, 1, 0x7F];
    let t4: u8[8]  = [0x60, 4, 0x7F, 0x7E, 0x7F, 0x7F, 1, 0x7F];
    let t5: u8[9]  = [0x60, 5, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 1, 0x7F];
    let t6: u8[9]  = [0x60, 5, 0x7F, 0x7F, 0x7F, 0x7E, 0x7F, 1, 0x7F];
    let t7: u8[13] = [0x60, 9, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7E, 0x7E, 0x7F, 0x7F, 1, 0x7F];
    types.append(t0[..]); types.append(t1[..]); types.append(t2[..]); types.append(t3[..]);
    types.append(t4[..]); types.append(t5[..]); types.append(t6[..]); types.append(t7[..]);
    append_sec(out, 1, types[..]);

    let wmod = "wasi_snapshot_preview1";
    var imp: u8[>..] = [];
    imp.push(11);
    push_name(imp, wmod); push_name(imp, "fd_prestat_get");      imp.push(0x00); imp.push(1);
    push_name(imp, wmod); push_name(imp, "fd_prestat_dir_name"); imp.push(0x00); imp.push(2);
    push_name(imp, wmod); push_name(imp, "path_open");           imp.push(0x00); imp.push(7);
    push_name(imp, wmod); push_name(imp, "fd_read");             imp.push(0x00); imp.push(3);
    push_name(imp, wmod); push_name(imp, "fd_write");            imp.push(0x00); imp.push(3);
    push_name(imp, wmod); push_name(imp, "fd_seek");             imp.push(0x00); imp.push(4);
    push_name(imp, wmod); push_name(imp, "fd_close");            imp.push(0x00); imp.push(0);
    push_name(imp, wmod); push_name(imp, "fd_fdstat_get");       imp.push(0x00); imp.push(1);
    push_name(imp, wmod); push_name(imp, "fd_filestat_get");     imp.push(0x00); imp.push(1);
    push_name(imp, wmod); push_name(imp, "path_filestat_get");   imp.push(0x00); imp.push(5);
    push_name(imp, wmod); push_name(imp, "fd_readdir");          imp.push(0x00); imp.push(6);
    append_sec(out, 2, imp[..]);

    let funcs: u8[12] = [11, 1, 2, 7, 3, 3, 4, 0, 1, 1, 5, 6];
    append_sec(out, 3, funcs[..]);
    let mems: u8[4] = [1, 0x01, 1, 2];
    append_sec(out, 5, mems[..]);

    var exps: u8[>..] = [];
    exps.push(11);
    let exp_names: const u8[:][11] = [
        "prestat_get", "prestat_dir_name", "open", "read", "write",
        "seek", "close", "fdstat_get", "filestat_get", "path_filestat_get", "readdir",
    ];
    for nm, i in exp_names { push_name(exps, nm); exps.push(0x00); exps.push((11 + i) as! u8); }
    append_sec(out, 7, exps[..]);

    let arities: i64[11] = [2, 3, 9, 4, 4, 4, 1, 2, 2, 5, 5];
    var code: u8[>..] = [];
    code.push(11);
    for ar, i in arities { append_forward_fn(code, i as! u8, ar); }
    append_sec(out, 10, code[..]);
}

fn call_wasi_i32(inst: gosling::Instance&, mod: const gosling::Module&, name: const u8[:], args: const gosling::Val[:]) -> i32 {
    let res, tr = gosling::call(inst, mod, name, args);
    assert(tr == gosling::TrapCode.None);
    return gosling::as_i32(res[0]);
}

fn guest_path_open(
    inst:    gosling::Instance&,
    mod:     const gosling::Module&,
    dirfd:   i32,
    path:    const u8[:],
    oflags:  u32,
    rights:  u64,
    out_ptr: i32,
) -> i32 {
    assert(gosling::guest_write_bytes(inst, 200, path));
    let a: gosling::Val[9] = [
        gosling::val_i32(dirfd), gosling::val_i32(0), gosling::val_i32(200), gosling::val_i32(path.len as! i32),
        gosling::val_i32(oflags as! i32), gosling::val_u64(rights), gosling::val_u64(0),
        gosling::val_i32(0), gosling::val_i32(out_ptr),
    ];
    return call_wasi_i32(inst, mod, "open", a[..]);
}

fn test_wasi_vfs_guest_and_security(t: lit::T&) {
    var wasm: u8[>..] = [];
    build_wasi_vfs_wasm(wasm);
    var mod = gosling::Module { .. };
    var inst = gosling::Instance { .. };
    let lim = gosling::SandboxLimits { max_memory_pages: 2, initial_fuel: 200000, enable_fuel: true, .. };

    t.run("Guest WASI VFS end-to-end (prestat, open, read, write, seek, filestat, readdir, close)") { sub =>
        sub.assert_eq(gosling::parse_module(mod, wasm[..], lim), gosling::WasmError.Ok, "parse vfs wasm");
        let dir_fd, ok_d = gosling::vfs_add_preopen_dir(inst, "/sandbox");
        sub.assert_true(ok_d && dir_fd == 3, "preopen /sandbox -> fd 3");
        sub.assert_true(gosling::vfs_add_file(inst, dir_fd, "config.txt", "mode=strict", true), "add ro config.txt");
        sub.assert_true(gosling::vfs_add_file(inst, dir_fd, "log.txt", "init", false), "add rw log.txt");
        sub.assert_eq(gosling::instantiate(inst, mod, lim), gosling::TrapCode.None, "instantiate");

        // 1. fd_prestat_get + fd_prestat_dir_name
        let a_pre: gosling::Val[2] = [gosling::val_i32(3), gosling::val_i32(64)];
        sub.assert_eq(call_wasi_i32(inst, mod, "prestat_get", a_pre[..]), gosling::WASI_ERRNO_SUCCESS, "prestat_get(3)");
        let tag, _ = gosling::load_u8(inst.mem, 64);
        let dlen, _ = gosling::load_u32_le(inst.mem, 68);
        sub.assert_true(tag == 0 && dlen == 8, "preopen tag==0 len==8");
        let a_dn: gosling::Val[3] = [gosling::val_i32(3), gosling::val_i32(128), gosling::val_i32(8)];
        sub.assert_eq(call_wasi_i32(inst, mod, "prestat_dir_name", a_dn[..]), gosling::WASI_ERRNO_SUCCESS, "prestat_dir_name");
        let dn_s, _ = gosling::guest_read_slice(inst, 128, 8);
        sub.assert_eq(dn_s, "/sandbox", "preopen name == /sandbox");
        let a_pre4: gosling::Val[2] = [gosling::val_i32(4), gosling::val_i32(64)];
        sub.assert_eq(call_wasi_i32(inst, mod, "prestat_get", a_pre4[..]), gosling::WASI_ERRNO_BADF, "prestat_get(4) == BADF");

        // 2. path_open(config.txt) + fdstat + filestat + read + seek + ro-write rejection + close
        sub.assert_eq(guest_path_open(inst, mod, 3, "config.txt", 0, gosling::WASI_RIGHT_FD_READ, 256), gosling::WASI_ERRNO_SUCCESS, "open ro");
        let cfg_fd_u, _ = gosling::load_u32_le(inst.mem, 256);
        let cfg_fd = cfg_fd_u as! i32;
        let a_fds: gosling::Val[2] = [gosling::val_i32(cfg_fd), gosling::val_i32(300)];
        sub.assert_eq(call_wasi_i32(inst, mod, "fdstat_get", a_fds[..]), gosling::WASI_ERRNO_SUCCESS, "fdstat_get");
        let ftype, _ = gosling::load_u8(inst.mem, 300);
        sub.assert_eq(ftype, gosling::WASI_FILETYPE_REGULAR_FILE, "regular file type");
        let a_fs: gosling::Val[2] = [gosling::val_i32(cfg_fd), gosling::val_i32(384)];
        sub.assert_eq(call_wasi_i32(inst, mod, "filestat_get", a_fs[..]), gosling::WASI_ERRNO_SUCCESS, "fd_filestat_get");
        let fsz, _ = gosling::load_u64_le(inst.mem, 384 + 32);
        sub.assert_eq(fsz, 11 as u64, "config.txt size == 11");
        let _ = gosling::store_u32_le(inst.mem, 512, 600);
        let _ = gosling::store_u32_le(inst.mem, 516, 32);
        let a_rd: gosling::Val[4] = [gosling::val_i32(cfg_fd), gosling::val_i32(512), gosling::val_i32(1), gosling::val_i32(520)];
        sub.assert_eq(call_wasi_i32(inst, mod, "read", a_rd[..]), gosling::WASI_ERRNO_SUCCESS, "fd_read config.txt");
        let nread, _ = gosling::load_u32_le(inst.mem, 520);
        let content, _ = gosling::guest_read_slice(inst, 600, nread);
        sub.assert_eq(content, "mode=strict", "config.txt payload");
        let a_sk: gosling::Val[4] = [gosling::val_i32(cfg_fd), gosling::val_i64(5), gosling::val_i32(gosling::WASI_WHENCE_SET), gosling::val_i32(528)];
        sub.assert_eq(call_wasi_i32(inst, mod, "seek", a_sk[..]), gosling::WASI_ERRNO_SUCCESS, "fd_seek SET 5");
        let new_off, _ = gosling::load_u64_le(inst.mem, 528);
        sub.assert_eq(new_off, 5 as u64, "new offset == 5");
        sub.assert_eq(call_wasi_i32(inst, mod, "read", a_rd[..]), gosling::WASI_ERRNO_SUCCESS, "fd_read tail");
        let nread2, _ = gosling::load_u32_le(inst.mem, 520);
        let tail_s, _ = gosling::guest_read_slice(inst, 600, nread2);
        sub.assert_eq(tail_s, "strict", "tail == strict");
        sub.assert_eq(call_wasi_i32(inst, mod, "write", a_rd[..]), gosling::WASI_ERRNO_ROFS, "fd_write on ro == ROFS");
        let a_cl: gosling::Val[1] = [gosling::val_i32(cfg_fd)];
        sub.assert_eq(call_wasi_i32(inst, mod, "close", a_cl[..]), gosling::WASI_ERRNO_SUCCESS, "fd_close");
        sub.assert_eq(call_wasi_i32(inst, mod, "read", a_rd[..]), gosling::WASI_ERRNO_BADF, "closed fd == BADF");

        // 3. Writable file seek END + fd_write + CREAT|EXCL new file
        let rw_rights = gosling::WASI_RIGHT_FD_READ | gosling::WASI_RIGHT_FD_WRITE;
        sub.assert_eq(guest_path_open(inst, mod, 3, "log.txt", 0, rw_rights, 256), gosling::WASI_ERRNO_SUCCESS, "open log.txt");
        let log_fd_u, _ = gosling::load_u32_le(inst.mem, 256);
        let log_fd = log_fd_u as! i32;
        let a_sk_end: gosling::Val[4] = [gosling::val_i32(log_fd), gosling::val_i64(0), gosling::val_i32(gosling::WASI_WHENCE_END), gosling::val_i32(528)];
        sub.assert_eq(call_wasi_i32(inst, mod, "seek", a_sk_end[..]), gosling::WASI_ERRNO_SUCCESS, "seek END");
        sub.assert_true(gosling::guest_write_bytes(inst, 700, ":ok"), "stage :ok");
        let _ = gosling::store_u32_le(inst.mem, 512, 700);
        let _ = gosling::store_u32_le(inst.mem, 516, 3);
        let a_wr: gosling::Val[4] = [gosling::val_i32(log_fd), gosling::val_i32(512), gosling::val_i32(1), gosling::val_i32(520)];
        sub.assert_eq(call_wasi_i32(inst, mod, "write", a_wr[..]), gosling::WASI_ERRNO_SUCCESS, "fd_write :ok");
        let log_data, ok_ld = gosling::vfs_read_file(inst, dir_fd, "log.txt");
        sub.assert_true(ok_ld && log_data == "init:ok", "host sees init:ok");
        let creat_excl = gosling::WASI_OFLAG_CREAT | gosling::WASI_OFLAG_EXCL;
        sub.assert_eq(guest_path_open(inst, mod, 3, "created.txt", creat_excl, rw_rights, 256), gosling::WASI_ERRNO_SUCCESS, "creat file");
        let new_fd_u, _ = gosling::load_u32_le(inst.mem, 256);
        sub.assert_eq(guest_path_open(inst, mod, 3, "created.txt", creat_excl, rw_rights, 256), gosling::WASI_ERRNO_EXIST, "EXCL duplicate");
        sub.assert_true(gosling::guest_write_bytes(inst, 700, "fresh"), "stage fresh");
        let _ = gosling::store_u32_le(inst.mem, 516, 5);
        let a_wr_new: gosling::Val[4] = [gosling::val_i32(new_fd_u as! i32), gosling::val_i32(512), gosling::val_i32(1), gosling::val_i32(520)];
        sub.assert_eq(call_wasi_i32(inst, mod, "write", a_wr_new[..]), gosling::WASI_ERRNO_SUCCESS, "write created.txt");
        let created_data, ok_cd = gosling::vfs_read_file(inst, dir_fd, "created.txt");
        sub.assert_true(ok_cd && created_data == "fresh", "host reads created.txt");

        // 4. path_filestat_get + fd_readdir
        sub.assert_true(gosling::guest_write_bytes(inst, 200, "config.txt"), "stage filestat path");
        let a_pfs: gosling::Val[5] = [gosling::val_i32(3), gosling::val_i32(0), gosling::val_i32(200), gosling::val_i32(10), gosling::val_i32(384)];
        sub.assert_eq(call_wasi_i32(inst, mod, "path_filestat_get", a_pfs[..]), gosling::WASI_ERRNO_SUCCESS, "path_filestat_get");
        let pfs_sz, _ = gosling::load_u64_le(inst.mem, 384 + 32);
        sub.assert_eq(pfs_sz, 11 as u64, "path_filestat size == 11");
        let a_dir: gosling::Val[5] = [gosling::val_i32(3), gosling::val_i32(1024), gosling::val_i32(512), gosling::val_u64(0), gosling::val_i32(520)];
        sub.assert_eq(call_wasi_i32(inst, mod, "readdir", a_dir[..]), gosling::WASI_ERRNO_SUCCESS, "fd_readdir");
        let used, _ = gosling::load_u32_le(inst.mem, 520);
        sub.assert_eq(used, (24 + 10 + 24 + 7 + 24 + 11) as u32, "3 dirents serialized");
        let e1, _ = gosling::guest_read_slice(inst, 1024 + 24, 10);
        let e2, _ = gosling::guest_read_slice(inst, 1024 + 58, 7);
        let e3, _ = gosling::guest_read_slice(inst, 1024 + 89, 11);
        sub.assert_true(e1 == "config.txt" && e2 == "log.txt" && e3 == "created.txt", "all 3 dirent names match");

        // 5. Security negative tests: path traversal, RO write, bad fd, OOB ptr, VFS byte cap
        let bad_paths: const u8[:][4] = ["../etc/passwd", "/etc/passwd", "a/../b", "foo\0bar"];
        for bp in bad_paths {
            sub.assert_eq(guest_path_open(inst, mod, 3, bp, 0, gosling::WASI_RIGHT_FD_READ, 256), gosling::WASI_ERRNO_PERM, "reject traversal");
        }
        sub.assert_eq(guest_path_open(inst, mod, 3, "config.txt", 0, gosling::WASI_RIGHT_FD_WRITE, 256), gosling::WASI_ERRNO_ROFS, "ro WRITE fails");
        let a_oob_pre: gosling::Val[2] = [gosling::val_i32(3), gosling::val_i32(0x7FFF0000)];
        sub.assert_eq(call_wasi_i32(inst, mod, "prestat_get", a_oob_pre[..]), gosling::WASI_ERRNO_FAULT, "OOB prestat == FAULT");
        let a_oob_dir: gosling::Val[5] = [gosling::val_i32(3), gosling::val_i32(0x7FFF0000), gosling::val_i32(64), gosling::val_u64(0), gosling::val_i32(520)];
        sub.assert_eq(call_wasi_i32(inst, mod, "readdir", a_oob_dir[..]), gosling::WASI_ERRNO_FAULT, "OOB readdir == FAULT");
        inst.vfs.max_bytes = inst.vfs.data.len + 16;
        let _ = gosling::store_u32_le(inst.mem, 512, 1024);
        let _ = gosling::store_u32_le(inst.mem, 516, 256);
        sub.assert_eq(call_wasi_i32(inst, mod, "write", a_wr[..]), gosling::WASI_ERRNO_FBIG, "VFS cap overflow == FBIG");
        let log_after, _ = gosling::vfs_read_file(inst, dir_fd, "log.txt");
        sub.assert_eq(log_after, "init:ok", "failed write left file untouched");
        gosling::vfs_reset(inst.vfs);
        sub.assert_eq(call_wasi_i32(inst, mod, "prestat_get", a_pre[..]), gosling::WASI_ERRNO_BADF, "vfs_reset clears preopens");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling Embedder: HostRouter, Snapshots & WASI VFS Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Declarative HostRouter & Guest Memory Helpers (Interp + JIT)", test_host_router_and_memory);
    lit::run_case(runner, "2. Deterministic InstanceSnapshot, Rollback, Fork & O(1) Memory", test_snapshot_and_fork);
    lit::run_case(runner, "3. Sans-IO WASI VFS End-to-End & Security Invariants", test_wasi_vfs_guest_and_security);
    let ok = lit::finish(runner);
    assert(ok);
}
