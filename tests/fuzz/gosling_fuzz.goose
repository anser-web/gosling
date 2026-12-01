// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Coverage-guided SanCov / libFuzzer harness for gosling.
// Run via: goose-lit fuzz tests/fuzz/gosling_fuzz.goose --runs 20000 --check-complexity
//
// Targets:
//   0: decode_validate   - parse_module() on raw untrusted Wasm binaries
//   1: parse_exec_fuel   - full parse -> instantiate -> fuel-bounded execution pipeline
//   2: body_validate     - wraps raw bytecode directly into a valid Wasm module skeleton
//   3: leb128_utf8       - LEB128 round-trip/rollback + RFC 3629 UTF-8 validator
//   4: wasi_externref    - WASI Preview 1 iovec/fd fault paths + ExternRefTable handle churn
import std;
import gosling from "../..";

// Reused global arenas so fuzz_driver.c enforces strict constant-RAM (RSS drift <= 1 MB).
var g_mod = gosling::Module { .. };
var g_inst = gosling::Instance { .. };
var g_refs = gosling::ExternRefTable { .. };
var g_buf: u8[>..] = [];

fn fuzz_limits() -> gosling::SandboxLimits {
    return gosling::SandboxLimits {
        max_memory_pages:   4,
        max_table_elements: 128,
        max_call_depth:     32,
        max_control_depth:  64,
        max_value_stack:    512,
        max_total_locals:   512,
        max_locals_per_fn:  512,
        max_functions:      256,
        max_types:          128,
        max_imports:        64,
        max_exports:        64,
        max_globals:        64,
        max_data_segments:  32,
        max_elem_segments:  32,
        initial_fuel:       1000,
        enable_fuel:        true,
    };
}

fn copy_name(src: const u8[:], dst: u8[:]) -> i32 {
    let n = min(src.len, dst.len);
    for i in n { dst[i] = src[i]; }
    return n as! i32;
}

export fn lit_fuzz_target_count() -> i32 {
    return 6;
}

export fn lit_fuzz_target_name(target_id: i32, dst: u8[:]) -> i32 {
    return match target_id {
        0 => copy_name("decode_validate", dst),
        1 => copy_name("parse_exec_fuel", dst),
        2 => copy_name("body_validate", dst),
        3 => copy_name("leb128_utf8", dst),
        4 => copy_name("wasi_externref", dst),
        5 => copy_name("wasm_structural", dst),
        _ => 0,
    };
}

fn append_sec(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

// Wraps raw fuzzed opcodes into a minimal valid Wasm module with 1 memory, 2 tables, and 2 globals
// so SanCov explores validator/compiler/interpreter branches without guessing headers.
fn build_body_harness_wasm(raw: const u8[:], out: u8[>..]&) {
    if out.len > 0 { out.clear(); }
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    // Type 0: () -> i32, Type 1: (i32) -> i32
    let types: u8[10] = [2, 0x60, 0, 1, 0x7F, 0x60, 1, 0x7F, 1, 0x7F];
    append_sec(out, 1, types[..]);

    // 2 functions: f0 (type 0, fuzzed body), f1 (type 1, identity helper)
    let funcs: u8[3] = [2, 0, 1];
    append_sec(out, 3, funcs[..]);

    // 2 tables: funcref (min 4) and externref (min 4)
    let tbls: u8[9] = [2, 0x70, 0x01, 4, 8, 0x6F, 0x01, 4, 8];
    append_sec(out, 4, tbls[..]);

    // 1 memory: min 1, max 2
    let mem: u8[4] = [1, 0x01, 1, 2];
    append_sec(out, 5, mem[..]);

    // 2 globals: mut i32 = 7, immut i64 = 11
    let globs: u8[11] = [2, 0x7F, 0x01, 0x41, 7, 0x0B, 0x7E, 0x00, 0x42, 11, 0x0B];
    append_sec(out, 6, globs[..]);

    // Export f0 as "f"
    let exps: u8[5] = [1, 1, 'f', 0x00, 0];
    append_sec(out, 7, exps[..]);

    // Active element segment initializing table 0 slot 0 -> f1
    let elem: u8[7] = [1, 0, 0x41, 0, 0x0B, 1, 1];
    append_sec(out, 9, elem[..]);

    // Code section: f0 has 2 i32 + 1 i64 + 1 f64 locals + fuzzed bytecode + 0x0B; f1 returns param 0
    let body_len = min(raw.len, 16384);
    var csec: u8[>..] = [];
    csec.push(2);
    // f0 body header: 3 local decl groups (2*i32, 1*i64, 1*f64) = 7 bytes + body_len + 1 (end)
    gosling::encode_u32_leb((7 + body_len + 1) as! u32, csec);
    csec.push(3);
    csec.push(2); csec.push(0x7F);
    csec.push(1); csec.push(0x7E);
    csec.push(1); csec.push(0x7C);
    csec.append(raw[..body_len]);
    csec.push(0x0B);
    // f1 body: 0 locals, local.get 0, end
    csec.push(4); csec.push(0); csec.push(0x20); csec.push(0); csec.push(0x0B);
    append_sec(out, 10, csec[..]);
}

fn fuzz_exec_exported_or_zero(mod: const gosling::Module&, inst: gosling::Instance&) -> u64 {
    var acc: u64 = 0;
    let empty: gosling::Val[..1] = [];
    for i in mod.exports.len {
        let e = mod.exports[i];
        guard e.kind == gosling::ExternalKind.Function else { continue; }
        let res, tr = gosling::call(inst, mod, gosling::export_name_slice(mod, e), empty[..]);
        let ok_bit: u64 = if tr == gosling::TrapCode.None { 1 } else { 2 };
        acc ^= ok_bit + (res.len as! u64);
        break;
    }
    return acc;
}

fn fuzz_leb128_and_utf8(raw: const u8[:]) -> u64 {
    var name_cur: i64 = 0;
    let _, name_err = gosling::read_wasm_name(raw, name_cur);
    var h:  u64 = if name_err == gosling::WasmError.Ok { 1 } else { 0 };
    var c1: i64 = 0;
    let u32v, ok1 = gosling::decode_u32_leb(raw, c1);
    if ok1 {
        if g_buf.len > 0 { g_buf.clear(); }
        gosling::encode_u32_leb(u32v, g_buf);
        var rc: i64 = 0;
        let u32v2, ok_rt = gosling::decode_u32_leb(g_buf[..], rc);
        assert(ok_rt && u32v2 == u32v && rc == g_buf.len);
        h ^= u32v;
    } else {
        assert(c1 == 0);
    }

    var c2: i64 = 0;
    let i32v, ok2 = gosling::decode_i32_leb(raw, c2);
    if ok2 { h ^= (i32v as! u32); } else { assert(c2 == 0); }

    var c3: i64 = 0;
    let i64v, ok3 = gosling::decode_i64_leb(raw, c3);
    if ok3 { h ^= (i64v as! u64); } else { assert(c3 == 0); }
    return h;
}

inline fn read_u32_le(b: const u8[:], off: i64) -> u32 {
    return b[off] | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16) | ((b[off + 3] as u32) << 24);
}

fn fuzz_wasi_and_externref(raw: const u8[:]) -> u64 {
    var h: u64 = 0;
    let _ = gosling::init_memory(g_inst.mem, 1, 2, true, 4);
    let copy_n = min(raw.len, 1024);
    if copy_n > 0 {
        let _ = gosling::memory_init(g_inst.mem, 0, raw[..copy_n]);
    }
    if g_inst.wasi.captured_stdout.len > 0 { g_inst.wasi.captured_stdout.clear(); }
    if g_inst.wasi.captured_stderr.len > 0 { g_inst.wasi.captured_stderr.clear(); }
    let _ = gosling::wasi_set_stdin(g_inst.wasi, raw[..copy_n]);
    gosling::wasi_set_deterministic_rng(g_inst.wasi, 0x123456789ABCDEF0);

    let a0 = if raw.len >= 4 { read_u32_le(raw, 0) as! i32 } else { 1 };
    let a1 = if raw.len >= 8 { read_u32_le(raw, 4) as! i32 } else { 0 };
    let a2 = if raw.len >= 12 { read_u32_le(raw, 8) as! i32 } else { 1 };
    let a3 = if raw.len >= 16 { read_u32_le(raw, 12) as! i32 } else { 64 };
    h ^= (gosling::wasi_fd_write(g_inst.wasi, g_inst.mem, a0 & 3, a1 & 0xFFFF, a2 & 7, a3 & 0xFFFF) as! u32);
    h ^= (gosling::wasi_fd_read(g_inst.wasi, g_inst.mem, 0, a1 & 0xFFFF, a2 & 7, a3 & 0xFFFF) as! u32);
    h ^= (gosling::wasi_random_get(g_inst.wasi, g_inst.mem, a1 & 0xFFFF, a2 & 63) as! u32);

    // Bounded ExternRefTable churn (alloc then free keeps table O(1) in size)
    let rounds = min(raw.len, 16);
    var hs = default<u32[16]>();
    var n_alloc: i64 = 0;
    for i in rounds {
        let handle, ok = gosling::externref_alloc(g_refs, raw[i]);
        if ok {
            let tag, ok_g = gosling::externref_get(g_refs, handle);
            assert(ok_g && tag == raw[i]);
            hs[n_alloc] = handle;
            n_alloc += 1;
            h ^= handle;
        }
    }
    for i in n_alloc {
        assert(gosling::externref_free(g_refs, hs[i]));
        let _, ok_after = gosling::externref_get(g_refs, hs[i]);
        assert(!ok_after);
    }
    return h;
}

var g_code_buf: u8[>..] = [];

// Translates arbitrary fuzzer bytes into a structurally-valid, dense Wasm instruction stream
// covering control flow, arithmetic, memory, tables, 0xFC bulk ops, and 0xFD SIMD so SanCov
// and the O(n) Complexity Gate exercise deep validator/compiler/VM paths on 1..16 KB inputs.
fn build_structural_wasm_ops(raw: const u8[:], ops_out: u8[>..]&) {
    if ops_out.len > 0 { ops_out.clear(); }
    var depth: i64 = 0;
    let limit = min(raw.len, 1024);
    for i in limit {
        let b = raw[i];
        let kind = b & 15;
        let arg = (b >> 4) & 15;
        if kind == 0 && depth < 16 {
            ops_out.push(0x02); ops_out.push(0x40); // block
            depth += 1;
        } else if kind == 1 && depth > 0 {
            ops_out.push(0x0B); // end block
            depth -= 1;
        } else if kind == 2 {
            // local 0 = (local 0 + arg) ^ local 1
            ops_out.push(0x20); ops_out.push(0);
            ops_out.push(0x41); ops_out.push(arg);
            ops_out.push(0x6A);
            ops_out.push(0x20); ops_out.push(1);
            ops_out.push(0x73);
            ops_out.push(0x21); ops_out.push(0);
        } else if kind == 3 && depth > 0 {
            // i32.const 0; br_if (arg % depth)
            ops_out.push(0x41); ops_out.push(0);
            ops_out.push(0x0D); ops_out.push((arg % (depth as! u8)));
        } else if kind == 4 {
            // i32.store / i32.load at safe offset
            ops_out.push(0x41); ops_out.push(arg * 4);
            ops_out.push(0x20); ops_out.push(0);
            ops_out.push(0x36); ops_out.push(2); ops_out.push(0);
            ops_out.push(0x41); ops_out.push(arg * 4);
            ops_out.push(0x28); ops_out.push(2); ops_out.push(0);
            ops_out.push(0x21); ops_out.push(1);
        } else if kind == 5 {
            // i64 arithmetic on local 2
            ops_out.push(0x20); ops_out.push(2);
            ops_out.push(0x42); ops_out.push(arg);
            ops_out.push(0x7C); // i64.add
            ops_out.push(0x21); ops_out.push(2);
        } else if kind == 6 {
            // f64 arithmetic on local 3
            ops_out.push(0x20); ops_out.push(3);
            ops_out.push(0x20); ops_out.push(3);
            ops_out.push(0xA0); // f64.add
            ops_out.push(0x21); ops_out.push(3);
        } else if kind == 7 {
            // call helper f1(local 0) -> local 1
            ops_out.push(0x20); ops_out.push(0);
            ops_out.push(0x10); ops_out.push(1);
            ops_out.push(0x21); ops_out.push(1);
        } else if kind == 8 {
            // call_indirect type 1 table 0 on slot 0
            ops_out.push(0x20); ops_out.push(0);
            ops_out.push(0x41); ops_out.push(0);
            ops_out.push(0x11); ops_out.push(1); ops_out.push(0);
            ops_out.push(0x21); ops_out.push(0);
        } else if kind == 9 {
            // memory.fill 4 bytes
            ops_out.push(0x41); ops_out.push(arg * 4);
            ops_out.push(0x41); ops_out.push(arg);
            ops_out.push(0x41); ops_out.push(4);
            ops_out.push(0xFC); ops_out.push(11); ops_out.push(0);
        } else if kind == 10 {
            // table.size 0; table.size 1; i32.add; local.set 1
            ops_out.push(0xFC); ops_out.push(16); ops_out.push(0);
            ops_out.push(0xFC); ops_out.push(16); ops_out.push(1);
            ops_out.push(0x6A);
            ops_out.push(0x21); ops_out.push(1);
        } else if kind == 11 {
            // select(local 0, local 1, arg & 1)
            ops_out.push(0x20); ops_out.push(0);
            ops_out.push(0x20); ops_out.push(1);
            ops_out.push(0x41); ops_out.push(arg & 1);
            ops_out.push(0x1B);
            ops_out.push(0x21); ops_out.push(0);
        } else if kind == 12 {
            // global.get 0; i32.const 1; i32.add; global.set 0
            ops_out.push(0x23); ops_out.push(0);
            ops_out.push(0x41); ops_out.push(1);
            ops_out.push(0x6A);
            ops_out.push(0x24); ops_out.push(0);
        } else if kind == 13 {
            // if (arg & 1) { local 0 = local 0 + 1 } else { local 1 = local 1 + 1 }
            ops_out.push(0x41); ops_out.push(arg & 1);
            ops_out.push(0x04); ops_out.push(0x40);
            ops_out.push(0x20); ops_out.push(0); ops_out.push(0x41); ops_out.push(1); ops_out.push(0x6A);
            ops_out.push(0x21); ops_out.push(0);
            ops_out.push(0x05);
            ops_out.push(0x20); ops_out.push(1); ops_out.push(0x41); ops_out.push(1); ops_out.push(0x6A);
            ops_out.push(0x21); ops_out.push(1);
            ops_out.push(0x0B);
        } else if kind == 14 {
            // v128 splat + i8x16.bitmask -> local 1
            ops_out.push(0x20); ops_out.push(0);
            ops_out.push(0xFD); ops_out.push(15); // i8x16.splat
            ops_out.push(0xFD); ops_out.push(100); // i8x16.bitmask
            ops_out.push(0x21); ops_out.push(1);
        } else {
            // i32.rotl / i32.clz / i32.popcnt
            ops_out.push(0x20); ops_out.push(0);
            ops_out.push(0x67); // clz
            ops_out.push(0x69); // popcnt
            ops_out.push(0x21); ops_out.push(1);
        }
    }
    while depth > 0 {
        ops_out.push(0x0B);
        depth -= 1;
    }
    ops_out.push(0x20); ops_out.push(0);
}

export fn lit_fuzz_test_one(target_id: i32, raw: const u8[:]) -> u64 {
    let lim = fuzz_limits();
    match target_id {
        0 => {
            let err = gosling::parse_module(g_mod, raw, lim);
            let ok_bit: u64 = if err == gosling::WasmError.Ok { 1 } else { 0 };
            return ok_bit ^ (g_mod.ir.len as! u64);
        },
        1 => {
            let err = gosling::parse_module(g_mod, raw, lim);
            guard err == gosling::WasmError.Ok else { return 0; }
            let tr = gosling::instantiate(g_inst, g_mod, lim);
            guard tr == gosling::TrapCode.None else { return 1; }
            return fuzz_exec_exported_or_zero(g_mod, g_inst);
        },
        2 => {
            build_body_harness_wasm(raw, g_buf);
            let err = gosling::parse_module(g_mod, g_buf[..], lim);
            guard err == gosling::WasmError.Ok else { return 0; }
            let tr = gosling::instantiate(g_inst, g_mod, lim);
            guard tr == gosling::TrapCode.None else { return 1; }
            return fuzz_exec_exported_or_zero(g_mod, g_inst);
        },
        3 => {
            return fuzz_leb128_and_utf8(raw);
        },
        4 => {
            return fuzz_wasi_and_externref(raw);
        },
        5 => {
            build_structural_wasm_ops(raw, g_code_buf);
            build_body_harness_wasm(g_code_buf[..], g_buf);
            let err = gosling::parse_module(g_mod, g_buf[..], lim);
            assert(err == gosling::WasmError.Ok);
            let tr = gosling::instantiate(g_inst, g_mod, lim);
            guard tr == gosling::TrapCode.None else { return 1; }
            return fuzz_exec_exported_or_zero(g_mod, g_inst);
        },
        _ => {
            return 0;
        },
    }
}

fn main() {
    // Pre-fault lazy data-stack arenas once during goose_init() so one-time OS chunk commits
    // are included in fuzz_driver.c's baseline RSS and any real leak trips the strict 1024 KB gate.
    let lim = fuzz_limits();
    let sample_ops: u8[8] = [0x41, 1, 0x41, 2, 0x6A, 0xFD, 0x0C, 0x00];
    build_structural_wasm_ops(sample_ops[..], g_code_buf);
    build_body_harness_wasm(g_code_buf[..], g_buf);
    let _ = gosling::parse_module(g_mod, g_buf[..], lim);
    let _ = gosling::instantiate(g_inst, g_mod, lim);
    let _ = gosling::inst_init_table(g_inst, 0, gosling::ValType.FuncRef, 4, 8, true, 128);
    let _ = gosling::inst_init_table(g_inst, 1, gosling::ValType.ExternRef, 4, 8, true, 128);
    let _ = gosling::inst_init_table(g_inst, 2, gosling::ValType.FuncRef, 4, 8, true, 128);
    let _ = gosling::inst_init_table(g_inst, 3, gosling::ValType.FuncRef, 4, 8, true, 128);
    let _ = gosling::inst_init_memory(g_inst, 0, 1, 4, true, 4);
    let _ = gosling::inst_init_memory(g_inst, 1, 1, 4, true, 4);
    let _ = gosling::inst_init_memory(g_inst, 2, 1, 4, true, 4);
    let _ = gosling::inst_init_memory(g_inst, 3, 1, 4, true, 4);
    g_inst.v128_hi.resize(512, 0);
    g_inst.regs.resize(1024, 0);
    g_inst.data_dropped.resize(32, false);
    g_inst.elem_dropped.resize(32, false);
    g_mod.const64.resize(256, 0);
    g_mod.br_tables.push(gosling::BrTableDesc { .. });
    g_mod.br_targets.push(0);
    g_mod.data_segments.push(gosling::DataSegment { .. });
    g_mod.elem_segments.push(gosling::ElementSegment { .. });
    g_mod.elem_funcs.push(0);
    let h, ok_h = gosling::externref_alloc(g_refs, 1);
    if ok_h { let _ = gosling::externref_free(g_refs, h); }
    gosling::reset_module(g_mod);
}
