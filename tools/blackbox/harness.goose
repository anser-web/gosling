// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Standalone black-box differential test harness for gosling (`tools/audit_bench.py`).
// Modes:
//   validate <wasm>                         - decode + validate only
//   run <wasm> <export> [args...] [flags]   - Interp vs JIT parity, direct fuel, and 7 cooperative fuel slices
//   vfs-snap <wasi.wasm> <snap.wasm>        - WASI VFS security + Snapshot/Fork isolation (Interp + JIT)
//   linker <modA.wasm> <modB.wasm> <export> - Two-module Linker cross-module Interp vs JIT parity
import std;
import os;
import gosling from "../..";

fn append_hex_n(out: u8[..1024]&, v: u64, digits: i64) {
    let hex = "0123456789abcdef";
    var i: i64 = digits - 1;
    while i >= 0 {
        let shift: u64 = (i * 4) as! u64;
        let nib:   i64 = ((v >> shift) & 0xF) as! i64;
        if out.len < out.cap {
            out.push(hex[nib]);
        }
        i -= 1;
    }
}

fn append_u64_dec(out: u8[..1024]&, v_in: u64) {
    if v_in == 0 {
        if out.len < out.cap { out.push('0'); }
        return;
    }
    var tmp: u8[..32] = [];
    var v = v_in;
    while v > 0 {
        let d = (v % 10) as! u8;
        tmp.push('0' + d);
        v /= 10;
    }
    var i = tmp.len - 1;
    while i >= 0 {
        if out.len < out.cap { out.push(tmp[i]); }
        i -= 1;
    }
}

fn append_str(out: u8[..1024]&, s: const u8[:]) {
    let avail = out.cap - out.len;
    let take = min(s.len, avail);
    if take > 0 {
        out.append(s[..take]);
    }
}

fn fnv_bytes(h_in: u64, data: const u8[:]) -> u64 {
    var h = h_in;
    for b in data {
        h ^= b;
        h *= 1099511628211;
    }
    return h;
}

fn fnv_u64(h_in: u64, v: u64) -> u64 {
    var h = h_in;
    for k in 8 {
        let sh: u64 = (k * 8) as! u64;
        h ^= (v >> sh) & 0xFF;
        h *= 1099511628211;
    }
    return h;
}

fn hash_state(inst: const gosling::Instance&) -> u64, u64 {
    var mh: u64 = 14695981039346656037;
    mh = fnv_u64(mh, inst.mem.byte_length);
    mh = fnv_bytes(mh, inst.mem.bytes[..]);
    mh = fnv_u64(mh, inst.mem1.byte_length);
    mh = fnv_bytes(mh, inst.mem1.bytes[..]);
    mh = fnv_u64(mh, inst.mem2.byte_length);
    mh = fnv_bytes(mh, inst.mem2.bytes[..]);
    mh = fnv_u64(mh, inst.mem3.byte_length);
    mh = fnv_bytes(mh, inst.mem3.bytes[..]);
    mh = fnv_bytes(mh, inst.ext_mem_bytes[..]);

    var gh: u64 = 14695981039346656037;
    for g in inst.globals { gh = fnv_u64(gh, g); }
    for g in inst.globals_hi { gh = fnv_u64(gh, g); }
    for e in inst.tbl.elements { gh = fnv_u64(gh, e); }
    for e in inst.tbl1.elements { gh = fnv_u64(gh, e); }
    for e in inst.tbl2.elements { gh = fnv_u64(gh, e); }
    for e in inst.tbl3.elements { gh = fnv_u64(gh, e); }
    for e in inst.ext_tbl_elems { gh = fnv_u64(gh, e); }
    return mh, gh;
}

fn append_val_exact(out: u8[..1024]&, v: const gosling::Val&) {
    match v.kind {
        I32 => {
            append_str(out, "i32:");
            append_hex_n(out, v.bits & 0xFFFFFFFF, 8);
        },
        I64 => {
            append_str(out, "i64:");
            append_hex_n(out, v.bits, 16);
        },
        F32 => {
            append_str(out, "f32:");
            append_hex_n(out, v.bits & 0xFFFFFFFF, 8);
        },
        F64 => {
            append_str(out, "f64:");
            append_hex_n(out, v.bits, 16);
        },
        V128 => {
            append_str(out, "v128:");
            append_hex_n(out, v.bits, 16);
            append_str(out, ":");
            append_hex_n(out, v.bits_hi, 16);
        },
        FuncRef => {
            append_str(out, "funcref:");
            append_hex_n(out, v.bits & 0xFFFFFFFF, 8);
        },
        ExternRef => {
            append_str(out, "externref:");
            append_hex_n(out, v.bits & 0xFFFFFFFF, 8);
        },
        ExnRef => {
            append_str(out, "exnref:");
            append_hex_n(out, v.bits & 0xFFFFFFFF, 8);
        },
        EmptyBlock => {
            append_str(out, "void");
        },
    }
}

fn parse_u64_auto(s: const u8[:]) -> u64, bool {
    guard s.len > 0 else { return 0, false; }
    if s.len >= 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X') {
        return parse_uint(s[2..], 16);
    }
    if s[0] == '-' {
        let mag, ok = parse_uint(s[1..], 10);
        guard ok else { return 0, false; }
        return 0 - mag, true;
    }
    return parse_uint(s, 10);
}

fn starts_with_str(s: const u8[:], p: const u8[:]) -> bool {
    guard s.len >= p.len else { return false; }
    return s[..p.len] == p;
}

fn parse_arg_val(s: const u8[:]) -> gosling::Val, bool {
    if starts_with_str(s, "i32:") {
        let v, ok = parse_u64_auto(s[4..]);
        guard ok else { return gosling::Val { .. }, false; }
        return gosling::val_u32((v & 0xFFFFFFFF) as! u32), true;
    }
    if starts_with_str(s, "i64:") {
        let v, ok = parse_u64_auto(s[4..]);
        guard ok else { return gosling::Val { .. }, false; }
        return gosling::val_u64(v), true;
    }
    if starts_with_str(s, "f32:") {
        let v, ok = parse_u64_auto(s[4..]);
        guard ok else { return gosling::Val { .. }, false; }
        return gosling::Val { kind: gosling::ValType.F32, bits: v & 0xFFFFFFFF }, true;
    }
    if starts_with_str(s, "f64:") {
        let v, ok = parse_u64_auto(s[4..]);
        guard ok else { return gosling::Val { .. }, false; }
        return gosling::Val { kind: gosling::ValType.F64, bits: v }, true;
    }
    if starts_with_str(s, "funcref:") {
        let v, ok = parse_u64_auto(s[8..]);
        guard ok else { return gosling::Val { .. }, false; }
        return gosling::val_funcref((v & 0xFFFFFFFF) as! u32), true;
    }
    if s == "refnull" {
        return gosling::val_null_ref(gosling::ValType.FuncRef), true;
    }
    return gosling::Val { .. }, false;
}

fn print_outcome(
    tag:      const u8[:],
    res:      const gosling::Val[:],
    tr:       gosling::TrapCode,
    inst:     const gosling::Instance&,
    yields:   i64,
    fuel_rem: u64,
    has_fuel: bool,
) {
    let mh, gh = hash_state(inst);
    var line: u8[..1024] = [];
    append_str(line, tag);
    append_str(line, " ");
    if tr == gosling::TrapCode.None {
        append_str(line, "OK ");
        if res.len == 0 {
            append_str(line, "void");
        } else {
            for &v, i in res {
                if i > 0 { append_str(line, ","); }
                append_val_exact(line, v);
            }
        }
    } else {
        append_str(line, "TRAP ");
        append_str(line, gosling::trap_code_name(tr));
    }
    append_str(line, " mem=");
    append_hex_n(line, mh, 16);
    append_str(line, " glob=");
    append_hex_n(line, gh, 16);
    if has_fuel {
        append_str(line, " yields=");
        append_u64_dec(line, yields as! u64);
        append_str(line, " rem=");
        append_u64_dec(line, fuel_rem);
    }
    append_str(line, "\n");
    write_stdout(line[..]);
}

fn run_step_mode(
    tag:         const u8[:],
    mod:         const gosling::Module&,
    jit:         const gosling::JitModule&,
    use_jit:     bool,
    export_name: const u8[:],
    call_args:   const gosling::Val[:],
    base_lim:    gosling::SandboxLimits,
    slice_fuel:  u64,
) {
    var lim = base_lim;
    lim.enable_fuel = true;
    lim.initial_fuel = slice_fuel;

    var inst = gosling::Instance { .. };
    let itr = gosling::instantiate(inst, mod, lim);
    if itr != gosling::TrapCode.None {
        let empty: gosling::Val[..1] = [];
        print_outcome(tag, empty[..], itr, inst, 0, 0, true);
        return;
    }
    gosling::set_fuel(inst, slice_fuel);

    var exec = gosling::ExecState { .. };
    let ft, btr = gosling::begin_export_call(inst, mod, export_name, call_args, exec);
    if btr != gosling::TrapCode.None {
        let empty: gosling::Val[..1] = [];
        print_outcome(tag, empty[..], btr, inst, 0, exec.fuel, true);
        return;
    }

    var yields: i64 = 0;
    let max_yields: i64 = 250000;
    while true {
        let ev = if use_jit {
            gosling::jit_step(inst, mod, jit, exec)
        } else {
            gosling::step(inst, mod, exec)
        };
        match ev.kind {
            Done => {
                let res, ftr = gosling::finish_export_call(inst, mod, ft, 0);
                print_outcome(tag, res[..], ftr, inst, yields, exec.fuel, true);
                return;
            },
            OutOfFuel => {
                yields += 1;
                if yields > max_yields {
                    var line: u8[..1024] = [];
                    append_str(line, tag);
                    append_str(line, " STALL yields=");
                    append_u64_dec(line, yields as! u64);
                    append_str(line, " rem=");
                    append_u64_dec(line, exec.fuel);
                    append_str(line, "\n");
                    write_stdout(line[..]);
                    return;
                }
                exec.fuel += slice_fuel;
            },
            HostCall => {
                let htr = gosling::dispatch_import_regs(inst, mod, ev.import_idx, ev.args_base);
                if htr != gosling::TrapCode.None {
                    let empty: gosling::Val[..1] = [];
                    print_outcome(tag, empty[..], htr, inst, yields, exec.fuel, true);
                    return;
                }
            },
            MemoryGrow => {
                gosling::complete_memory_grow_event(inst, ev);
            },
            Trap => {
                let empty: gosling::Val[..1] = [];
                print_outcome(tag, empty[..], ev.trap, inst, yields, exec.fuel, true);
                return;
            },
        }
    }
}

fn default_limits() -> gosling::SandboxLimits {
    return gosling::SandboxLimits {
        max_memory_pages:   256,
        max_table_elements: 65536,
        max_locals_per_fn:  4096,
        max_call_depth:     1024,
        max_value_stack:    16384,
        max_control_depth:  1024,
        initial_fuel:       1000000,
        enable_fuel:        false,
        ..
    };
}

// ---- VFS Security & Snapshot/Fork Isolation Suite --------------------------

var g_vfs_pass: i64 = 0;
var g_vfs_fail: i64 = 0;

fn vfs_check(cond: bool, name: const u8[:]) {
    if cond {
        g_vfs_pass += 1;
        print("[PASS] ", name, "\n");
    } else {
        g_vfs_fail += 1;
        print("[FAIL] ", name, "\n");
    }
}

fn write_u32_mem(inst: gosling::Instance&, addr: u32, val: u32) {
    let b: u8[4] = [
        (val & 0xFF) as! u8,
        ((val >> 8) & 0xFF) as! u8,
        ((val >> 16) & 0xFF) as! u8,
        ((val >> 24) & 0xFF) as! u8,
    ];
    let _ = gosling::guest_write_bytes(inst, addr, b[..]);
}

fn read_u32_mem(inst: const gosling::Instance&, addr: u32) -> u32 {
    let s, ok = gosling::guest_read_slice(inst, addr, 4);
    guard ok && s.len == 4 else { return 0xDEADBEEF; }
    let b0: u32 = s[0];
    let b1: u32 = s[1];
    let b2: u32 = s[2];
    let b3: u32 = s[3];
    return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

fn dispatch_vfs_call(
    inst:    gosling::Instance&,
    mod:     const gosling::Module&,
    jit:     const gosling::JitModule&,
    use_jit: bool,
    exp:     const u8[:],
    args:    const gosling::Val[:],
) -> gosling::Val[..8], gosling::TrapCode {
    if use_jit { return gosling::jit_call(inst, mod, jit, exp, args); }
    return gosling::call(inst, mod, exp, args);
}

fn call_wasi_i32(
    inst:    gosling::Instance&,
    mod:     const gosling::Module&,
    jit:     const gosling::JitModule&,
    use_jit: bool,
    exp:     const u8[:],
    args:    const gosling::Val[:],
) -> i32, gosling::TrapCode {
    let res, tr = dispatch_vfs_call(inst, mod, jit, use_jit, exp, args);
    if tr != gosling::TrapCode.None || res.len == 0 { return -999, tr; }
    return gosling::as_i32(res[0]), tr;
}

fn run_vfs_tests(wasi_path: const u8[:], use_jit: bool) {
    var raw: u8[>..] = [];
    guard read_file(wasi_path, raw) else {
        vfs_check(false, "read wasi_attacker.wasm");
        return;
    }

    var lim = gosling::SandboxLimits { enable_fuel: false, .. };
    var mod = gosling::Module { .. };
    let perr = gosling::parse_module(mod, raw[..], lim);
    vfs_check(perr == gosling::WasmError.Ok, "parse wasi_attacker.wasm");
    guard perr == gosling::WasmError.Ok else { return; }

    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    let _ = gosling::jit_compile_module(jit, mod);

    var inst = gosling::Instance { .. };
    vfs_check(gosling::instantiate(inst, mod, lim) == gosling::TrapCode.None, "instantiate wasi_attacker.wasm");

    let dir_fd, ok_d1 = gosling::vfs_add_preopen_dir(inst, "/sandbox");
    let sec_fd, ok_d2 = gosling::vfs_add_preopen_dir(inst, "/secret");
    vfs_check(ok_d1 && ok_d2 && dir_fd >= 3 && sec_fd > dir_fd, "vfs_add_preopen_dir");
    vfs_check(gosling::vfs_add_file(inst, sec_fd, "secret.txt", "TOP_SECRET_DATA", true), "add secret file");
    vfs_check(gosling::vfs_add_file(inst, dir_fd, "ro.txt", "IMMUTABLE_DATA", true), "add ro.txt");
    vfs_check(gosling::vfs_add_file(inst, dir_fd, "rw.txt", "HELLO", false), "add rw.txt");

    let bad_paths: const u8[:][17] = [
        "../secret", "/secret", "a/../b", "a\\..\\b", "dir/../../x",
        "a/b/..", "..", ".", "./dotfile.txt", "a/./b",
        "\\secret", "a\\b", "", "a//b", "a/", "good\x00../secret", "\x00",
    ];
    var host_all_rejected = true;
    for bp in bad_paths {
        if gosling::vfs_add_file(inst, dir_fd, bp, "X", false) { host_all_rejected = false; }
    }
    vfs_check(host_all_rejected, "host vfs_add_file rejects all 17 traversal/dot/backslash/NUL paths");

    var guest_all_rejected = true;
    for bp in bad_paths {
        let _ = gosling::guest_write_bytes(inst, 256, bp);
        let oa: gosling::Val[9] = [
            gosling::val_i32(dir_fd), gosling::val_i32(0), gosling::val_u32(256), gosling::val_u32(bp.len as! u32),
            gosling::val_i32(0), gosling::val_u64(0xFFFF), gosling::val_u64(0xFFFF), gosling::val_i32(0), gosling::val_u32(512),
        ];
        let errno, tr = call_wasi_i32(inst, mod, jit, use_jit, "do_path_open", oa[..]);
        if tr != gosling::TrapCode.None || errno == 0 { guest_all_rejected = false; }
    }
    let bad_utf8: u8[4] = [0xC0, 0xAF, 0x61, 0x62];
    let _ = gosling::guest_write_bytes(inst, 256, bad_utf8[..]);
    let u8_args: gosling::Val[9] = [
        gosling::val_i32(dir_fd), gosling::val_i32(0), gosling::val_u32(256), gosling::val_u32(4),
        gosling::val_i32(0), gosling::val_u64(0xFFFF), gosling::val_u64(0xFFFF), gosling::val_i32(0), gosling::val_u32(512),
    ];
    let u8_err, u8_tr = call_wasi_i32(inst, mod, jit, use_jit, "do_path_open", u8_args[..]);
    vfs_check(guest_all_rejected && u8_tr == gosling::TrapCode.None && u8_err != 0, "guest path_open rejects traversal + dot + NUL + invalid UTF-8");

    // Read-only truncation & write protection
    let ro_name = "ro.txt";
    let _ = gosling::guest_write_bytes(inst, 256, ro_name);
    let ro_trunc: gosling::Val[9] = [
        gosling::val_i32(dir_fd), gosling::val_i32(0), gosling::val_u32(256), gosling::val_u32(ro_name.len as! u32),
        gosling::val_i32(8), gosling::val_u64(66), gosling::val_u64(0), gosling::val_i32(0), gosling::val_u32(512),
    ];
    let rt_err, rt_tr = call_wasi_i32(inst, mod, jit, use_jit, "do_path_open", ro_trunc[..]);
    let ro_after, ok_rt = gosling::vfs_read_file(inst, dir_fd, "ro.txt");
    vfs_check(rt_tr == gosling::TrapCode.None && rt_err != 0 && ok_rt && ro_after == "IMMUTABLE_DATA", "ro.txt rejects O_TRUNC");

    let ro_rd: gosling::Val[9] = [
        gosling::val_i32(dir_fd), gosling::val_i32(0), gosling::val_u32(256), gosling::val_u32(ro_name.len as! u32),
        gosling::val_i32(0), gosling::val_u64(2), gosling::val_u64(0), gosling::val_i32(0), gosling::val_u32(512),
    ];
    let ro_rd_err, _ = call_wasi_i32(inst, mod, jit, use_jit, "do_path_open", ro_rd[..]);
    vfs_check(ro_rd_err == 0, "ro.txt opens for READ");
    let ro_fd = read_u32_mem(inst, 512) as! i32;
    let _ = gosling::guest_write_bytes(inst, 1024, "PWNED!");
    write_u32_mem(inst, 600, 1024);
    write_u32_mem(inst, 604, 6);
    let wr_ro: gosling::Val[4] = [gosling::val_i32(ro_fd), gosling::val_u32(600), gosling::val_u32(1), gosling::val_u32(620)];
    let wr_err, _ = call_wasi_i32(inst, mod, jit, use_jit, "do_fd_write", wr_ro[..]);
    let ro_after2, _ = gosling::vfs_read_file(inst, dir_fd, "ro.txt");
    vfs_check(wr_err != 0 && ro_after2 == "IMMUTABLE_DATA", "ro.txt rejects fd_write");

    // iovec / pointer wraparound attacks + APPEND mode + write-only fd_read rejection
    write_u32_mem(inst, 700, 0xFFFFFFF8);
    write_u32_mem(inst, 704, 16);
    let iov_out: gosling::Val[4] = [gosling::val_i32(1), gosling::val_u32(700), gosling::val_u32(1), gosling::val_u32(720)];
    let e1, t1 = call_wasi_i32(inst, mod, jit, use_jit, "do_fd_write", iov_out[..]);
    vfs_check(t1 == gosling::TrapCode.None && e1 != 0, "stdout wrapped iovec returns errno");

    let rw_name = "rw.txt";
    let _ = gosling::guest_write_bytes(inst, 256, rw_name);
    let rw_wo: gosling::Val[9] = [
        gosling::val_i32(dir_fd), gosling::val_i32(0), gosling::val_u32(256), gosling::val_u32(rw_name.len as! u32),
        gosling::val_i32(0), gosling::val_u64(gosling::WASI_RIGHT_FD_WRITE), gosling::val_u64(0),
        gosling::val_i32(gosling::WASI_FDFLAG_APPEND as! i32), gosling::val_u32(512),
    ];
    let rw_wo_err, _ = call_wasi_i32(inst, mod, jit, use_jit, "do_path_open", rw_wo[..]);
    vfs_check(rw_wo_err == 0, "rw.txt opens write-only + APPEND");
    let wo_fd = read_u32_mem(inst, 512) as! i32;
    let rd_wo: gosling::Val[4] = [gosling::val_i32(wo_fd), gosling::val_u32(600), gosling::val_u32(1), gosling::val_u32(620)];
    let rd_wo_err, _ = call_wasi_i32(inst, mod, jit, use_jit, "do_fd_read", rd_wo[..]);
    vfs_check(rd_wo_err == gosling::WASI_ERRNO_ACCES, "write-only fd rejects fd_read with ACCES");

    let _ = gosling::guest_write_bytes(inst, 1024, "!");
    write_u32_mem(inst, 600, 1024);
    write_u32_mem(inst, 604, 1);
    let ap_wr: gosling::Val[4] = [gosling::val_i32(wo_fd), gosling::val_u32(600), gosling::val_u32(1), gosling::val_u32(620)];
    let ap_err, _ = call_wasi_i32(inst, mod, jit, use_jit, "do_fd_write", ap_wr[..]);
    let rw_after, _ = gosling::vfs_read_file(inst, dir_fd, "rw.txt");
    vfs_check(ap_err == 0 && rw_after == "HELLO!", "WASI_FDFLAG_APPEND appends to EOF");

    let iov_huge: gosling::Val[4] = [gosling::val_i32(1), gosling::val_u32(700), gosling::val_u32(0x40000000), gosling::val_u32(720)];
    let e5, t5 = call_wasi_i32(inst, mod, jit, use_jit, "do_fd_write", iov_huge[..]);
    vfs_check(t5 == gosling::TrapCode.None && e5 != 0, "huge iovs_len returns errno without hang");

    let rg_wrap: gosling::Val[2] = [gosling::val_u32(0xFFFFFFF8), gosling::val_u32(16)];
    let erg, trg = call_wasi_i32(inst, mod, jit, use_jit, "do_random_get", rg_wrap[..]);
    vfs_check(trg == gosling::TrapCode.None && erg != 0, "random_get wrapped ptr returns errno");
}

fn run_snapshot_fork_tests(snap_path: const u8[:], use_jit: bool) {
    var raw: u8[>..] = [];
    guard read_file(snap_path, raw) else {
        vfs_check(false, "read snap_multi.wasm");
        return;
    }

    var lim = gosling::SandboxLimits { enable_fuel: false, max_memory_pages: 64, .. };
    var mod = gosling::Module { .. };
    let perr = gosling::parse_module(mod, raw[..], lim);
    vfs_check(perr == gosling::WasmError.Ok, "parse snap_multi.wasm");
    guard perr == gosling::WasmError.Ok else { return; }

    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    let _ = gosling::jit_compile_module(jit, mod);

    let empty: gosling::Val[..1] = [];
    var src = gosling::Instance { .. };
    vfs_check(gosling::instantiate(src, mod, lim) == gosling::TrapCode.None, "instantiate snap_multi.wasm");
    let _, tr_init = dispatch_vfs_call(src, mod, jit, use_jit, "init_state", empty[..]);
    vfs_check(tr_init == gosling::TrapCode.None, "init_state ok");

    let dfd, ok_d = gosling::vfs_add_preopen_dir(src, "/app");
    vfs_check(ok_d && gosling::vfs_add_file(src, dfd, "state.txt", "ORIG_VFS_CONTENT", false), "seed src VFS");
    let chk_orig_v, tr_c0 = dispatch_vfs_call(src, mod, jit, use_jit, "read_checksum", empty[..]);
    vfs_check(tr_c0 == gosling::TrapCode.None && chk_orig_v.len == 1, "read_checksum orig");
    let orig_chk = chk_orig_v[0].bits;

    // Fork isolation
    var forked = gosling::Instance { .. };
    vfs_check(gosling::fork_instance(forked, src, lim), "fork_instance ok");
    let chk_f0, tr_f0 = dispatch_vfs_call(forked, mod, jit, use_jit, "read_checksum", empty[..]);
    let fv_before, ok_fvb = gosling::vfs_read_file(forked, dfd, "state.txt");
    vfs_check(tr_f0 == gosling::TrapCode.None && chk_f0.len == 1 && chk_f0[0].bits == orig_chk, "fork matches orig state");
    vfs_check(ok_fvb && fv_before == "ORIG_VFS_CONTENT", "fork inherits VFS");

    let _, tr_fm = dispatch_vfs_call(forked, mod, jit, use_jit, "mutate_all", empty[..]);
    vfs_check(tr_fm == gosling::TrapCode.None, "fork mutate_all ok");
    let _ = gosling::vfs_add_file(forked, dfd, "state.txt", "MUTATED_IN_FORK", false);
    let _ = gosling::vfs_add_file(forked, dfd, "evil_fork.txt", "LEAK", false);
    let _, tr_fp = dispatch_vfs_call(forked, mod, jit, use_jit, "test_passive_init", empty[..]);
    vfs_check(tr_fp != gosling::TrapCode.None, "fork passive init traps after drop");

    let chk_sa, tr_sa = dispatch_vfs_call(src, mod, jit, use_jit, "read_checksum", empty[..]);
    vfs_check(tr_sa == gosling::TrapCode.None && chk_sa.len == 1 && chk_sa[0].bits == orig_chk, "src isolated from fork");
    let sv_after, ok_sva = gosling::vfs_read_file(src, dfd, "state.txt");
    let _, ok_evil = gosling::vfs_read_file(src, dfd, "evil_fork.txt");
    vfs_check(ok_sva && sv_after == "ORIG_VFS_CONTENT" && !ok_evil, "src VFS isolated from fork");
    let _, tr_sp = dispatch_vfs_call(src, mod, jit, use_jit, "test_passive_init", empty[..]);
    vfs_check(tr_sp == gosling::TrapCode.None, "src dropped flags isolated from fork");

    // Snapshot & repeated restore
    var snap = gosling::InstanceSnapshot { .. };
    vfs_check(gosling::snapshot_instance(snap, src), "snapshot_instance ok");
    for _ in 2 {
        let _, tr_m = dispatch_vfs_call(src, mod, jit, use_jit, "mutate_all", empty[..]);
        vfs_check(tr_m == gosling::TrapCode.None, "mutate_all round");
        let _ = gosling::vfs_add_file(src, dfd, "state.txt", "DIRTY_ROUND", false);
        let _ = gosling::vfs_add_file(src, dfd, "dirty.txt", "LEAK_SNAP", false);
        vfs_check(gosling::restore_instance(src, snap), "restore_instance ok");
        let chk_r, tr_r = dispatch_vfs_call(src, mod, jit, use_jit, "read_checksum", empty[..]);
        vfs_check(tr_r == gosling::TrapCode.None && chk_r.len == 1 && chk_r[0].bits == orig_chk, "restore mem0..5/tbl0..5/globals/v128");
        let rv_after, ok_rva = gosling::vfs_read_file(src, dfd, "state.txt");
        let _, ok_dirty = gosling::vfs_read_file(src, dfd, "dirty.txt");
        vfs_check(ok_rva && rv_after == "ORIG_VFS_CONTENT" && !ok_dirty, "restore VFS state");
        let _, tr_rp = dispatch_vfs_call(src, mod, jit, use_jit, "test_passive_init", empty[..]);
        vfs_check(tr_rp == gosling::TrapCode.None, "restore data/elem dropped flags");
    }
}

fn run_linker_mode(path_a: const u8[:], path_b: const u8[:], export_name: const u8[:], call_args: const gosling::Val[:]) {
    var raw_a: u8[>..] = [];
    var raw_b: u8[>..] = [];
    guard read_file(path_a, raw_a) && read_file(path_b, raw_b) else {
        write_stdout("READ_ERR\n");
        return;
    }
    let lim = default_limits();
    var mod_a = gosling::Module { .. };
    var mod_b = gosling::Module { .. };
    let ea = gosling::parse_module(mod_a, raw_a[..], lim, true);
    if ea != gosling::WasmError.Ok {
        print("MOD_A_ERR ", gosling::wasm_error_name(ea), "\n");
        return;
    }
    let eb = gosling::parse_module(mod_b, raw_b[..], lim, true);
    if eb != gosling::WasmError.Ok {
        print("MOD_B_ERR ", gosling::wasm_error_name(eb), "\n");
        return;
    }

    for mode in 2 {
        let use_jit = mode == 1;
        let tag = if use_jit { "LINKER_JIT" } else { "LINKER_INTERP" };
        var lnk = gosling::Linker { .. };
        var store_mod = gosling::Module { .. };
        var inst = gosling::Instance { .. };
        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        gosling::linker_init(lnk, store_mod, inst, jit, lim);
        let slot_a, tr_a = gosling::linker_instantiate(lnk, store_mod, inst, jit, mod_a, "mod_a", use_jit);
        if tr_a != gosling::TrapCode.None {
            let empty: gosling::Val[..1] = [];
            print_outcome(tag, empty[..], tr_a, inst, 0, 0, false);
            continue;
        }
        let _ = gosling::linker_register(lnk, slot_a, "mod_a");
        let slot_b, tr_b = gosling::linker_instantiate(lnk, store_mod, inst, jit, mod_b, "mod_b", use_jit);
        if tr_b != gosling::TrapCode.None {
            let empty: gosling::Val[..1] = [];
            print_outcome(tag, empty[..], tr_b, inst, 0, 0, false);
            continue;
        }
        var res: gosling::Val[..32] = [];
        let tr_c = gosling::linker_call(lnk, store_mod, inst, jit, slot_b, export_name, call_args, use_jit, res);
        print_outcome(tag, res[..], tr_c, inst, 0, 0, false);
    }
}

fn main() {
    let argv = args();
    guard argv.len >= 3 else {
        write_stdout("usage: harness <validate|run|vfs-snap|linker> ...\n");
        return;
    }

    let mode = argv[1];
    if mode == "vfs-snap" {
        guard argv.len >= 4 else {
            write_stdout("usage: harness vfs-snap <wasi.wasm> <snap.wasm>\n");
            return;
        }
        run_vfs_tests(argv[2], false);
        run_vfs_tests(argv[2], true);
        run_snapshot_fork_tests(argv[3], false);
        run_snapshot_fork_tests(argv[3], true);
        print("VFS_SNAP_SUMMARY PASS=", g_vfs_pass, " FAIL=", g_vfs_fail, "\n");
        assert(g_vfs_fail == 0);
        return;
    }

    if mode == "linker" {
        guard argv.len >= 5 else {
            write_stdout("usage: harness linker <modA.wasm> <modB.wasm> <export> [args...]\n");
            return;
        }
        var call_args: gosling::Val[..16] = [];
        var i:         i64                = 5;
        while i < argv.len {
            let av, ok = parse_arg_val(argv[i]);
            guard ok else {
                write_stdout("ARG_ERR\n");
                return;
            }
            if call_args.len < call_args.cap { call_args.push(av); }
            i += 1;
        }
        run_linker_mode(argv[2], argv[3], argv[4], call_args[..]);
        return;
    }

    let path = argv[2];
    var raw: u8[>..] = [];
    guard read_file(path, raw) else {
        write_stdout("READ_ERR\n");
        return;
    }

    var lim = default_limits();
    var export_name: u8[..128]          = [];
    var call_args:   gosling::Val[..16] = [];
    var do_fuel_slices = true;
    var fuel_direct: u64 = 1000000;

    if mode == "run" {
        guard argv.len >= 4 else {
            write_stdout("ARG_ERR missing export\n");
            return;
        }
        guard argv[3].len <= export_name.cap else {
            write_stdout("ARG_ERR export too long\n");
            return;
        }
        export_name.append(argv[3]);

        var i: i64 = 4;
        while i < argv.len {
            let tok = argv[i];
            if tok == "--no-fuel" {
                do_fuel_slices = false;
            } else if tok == "--max-pages" && i + 1 < argv.len {
                i += 1;
                let v, ok = parse_uint(argv[i], 10);
                if ok { lim.max_memory_pages = v as! u32; }
            } else if tok == "--max-depth" && i + 1 < argv.len {
                i += 1;
                let v, ok = parse_uint(argv[i], 10);
                if ok { lim.max_call_depth = v as! i64; }
            } else if tok == "--fuel-limit" && i + 1 < argv.len {
                i += 1;
                let v, ok = parse_uint(argv[i], 10);
                if ok { fuel_direct = v; }
            } else {
                let av, ok = parse_arg_val(tok);
                guard ok else {
                    var line: u8[..1024] = [];
                    append_str(line, "ARG_ERR bad arg: ");
                    append_str(line, tok);
                    append_str(line, "\n");
                    write_stdout(line[..]);
                    return;
                }
                if call_args.len < call_args.cap { call_args.push(av); }
            }
            i += 1;
        }
    }

    var mod = gosling::Module { .. };
    let derr = gosling::decode_module(mod, raw[..], lim);
    if derr != gosling::WasmError.Ok {
        var line: u8[..1024] = [];
        append_str(line, "DECODE_ERR ");
        append_str(line, gosling::wasm_error_name(derr));
        append_str(line, "\n");
        write_stdout(line[..]);
        return;
    }
    let verr = gosling::validate_module(mod, false);
    if verr != gosling::WasmError.Ok {
        var line: u8[..1024] = [];
        append_str(line, "VALIDATE_ERR ");
        append_str(line, gosling::wasm_error_name(verr));
        append_str(line, "\n");
        write_stdout(line[..]);
        return;
    }

    if mode == "validate" {
        var line: u8[..1024] = [];
        append_str(line, "VALID_OK funcs=");
        append_u64_dec(line, mod.funcs.len as! u64);
        append_str(line, " ir=");
        append_u64_dec(line, mod.ir.len as! u64);
        append_str(line, "\n");
        write_stdout(line[..]);
        return;
    }

    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    let jit_ok = gosling::jit_compile_module(jit, mod);
    if jit_ok {
        write_stdout("JIT_OK true\n");
    } else {
        write_stdout("JIT_OK false\n");
    }

    {
        var inst = gosling::Instance { .. };
        let itr = gosling::instantiate(inst, mod, lim);
        if itr != gosling::TrapCode.None {
            let empty: gosling::Val[..1] = [];
            print_outcome("INTERP_INST", empty[..], itr, inst, 0, 0, false);
        } else {
            let res, tr = gosling::call(inst, mod, export_name[..], call_args[..]);
            print_outcome("INTERP", res[..], tr, inst, 0, 0, false);
        }
    }

    {
        var inst = gosling::Instance { .. };
        let itr = gosling::instantiate(inst, mod, lim);
        if itr != gosling::TrapCode.None {
            let empty: gosling::Val[..1] = [];
            print_outcome("JIT_INST", empty[..], itr, inst, 0, 0, false);
        } else {
            let res, tr = gosling::jit_call(inst, mod, jit, export_name[..], call_args[..]);
            print_outcome("JIT", res[..], tr, inst, 0, 0, false);
        }
    }

    {
        var flim = lim;
        flim.enable_fuel = true;
        flim.initial_fuel = fuel_direct;
        var inst = gosling::Instance { .. };
        let itr = gosling::instantiate(inst, mod, flim);
        if itr != gosling::TrapCode.None {
            let empty: gosling::Val[..1] = [];
            print_outcome("INTERP_FUEL_DIRECT_INST", empty[..], itr, inst, 0, 0, true);
        } else {
            let res, tr = gosling::call(inst, mod, export_name[..], call_args[..]);
            print_outcome("INTERP_FUEL_DIRECT", res[..], tr, inst, 0, gosling::remaining_fuel(inst), true);
        }
    }

    {
        var flim = lim;
        flim.enable_fuel = true;
        flim.initial_fuel = fuel_direct;
        var inst = gosling::Instance { .. };
        let itr = gosling::instantiate(inst, mod, flim);
        if itr != gosling::TrapCode.None {
            let empty: gosling::Val[..1] = [];
            print_outcome("JIT_FUEL_DIRECT_INST", empty[..], itr, inst, 0, 0, true);
        } else {
            let res, tr = gosling::jit_call(inst, mod, jit, export_name[..], call_args[..]);
            print_outcome("JIT_FUEL_DIRECT", res[..], tr, inst, 0, gosling::remaining_fuel(inst), true);
        }
    }

    if do_fuel_slices {
        let slices: u64[7] = [1, 2, 3, 5, 10, 50, 1000000];
        let tags_i: const u8[:][7] = [
            "STEP_INTERP_1", "STEP_INTERP_2", "STEP_INTERP_3",
            "STEP_INTERP_5", "STEP_INTERP_10", "STEP_INTERP_50", "STEP_INTERP_1000000",
        ];
        let tags_j: const u8[:][7] = [
            "STEP_JIT_1", "STEP_JIT_2", "STEP_JIT_3",
            "STEP_JIT_5", "STEP_JIT_10", "STEP_JIT_50", "STEP_JIT_1000000",
        ];
        for k in 7 {
            run_step_mode(tags_i[k], mod, jit, false, export_name[..], call_args[..], lim, slices[k]);
            run_step_mode(tags_j[k], mod, jit, true, export_name[..], call_args[..], lim, slices[k]);
        }
    }
}
