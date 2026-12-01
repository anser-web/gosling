// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// RUN: goose build -O2 --include %prof_hook -o %t.exe %s && %t.exe | %FileCheck %s
// CHECK: CONST_MEM_PROXY_500_REQS: OK (net=0 B, pool_allocs=0)
//
// End-to-end integration & Interp-vs-JIT parity suite for real compiled C/Rust .wasm workloads:
//   1. Workload A: clang -O2 RFC 8259 JSON validator & field extractor
//   2. Workload B: clang -O2 IEEE CRC32 (active data segment) + LZ77/RLE compressor/decompressor
//   3. Workload C: clang -O2 Proxy-Wasm HTTP edge filter (HostCall, MemoryGrow deny, OutOfFuel DoS)
//   4. Workload D: rustc wasm32-wasip1 WASI Preview 1 CLI (args, env, fd_write, proc_exit)
//   5. 500-request constant-memory stress test on one reused Instance + shared JitModule
import std;
import gosling from "..";
import workloads_data from "../examples";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

const ARENA_BASE: u32 = 16384;

struct ParityHeader {
    name: u8[..64]  = [],
    val:  u8[..320] = [],
}

struct ProxyRunOutcome {
    req_headers:     ParityHeader[..8] = [],
    out_headers:     ParityHeader[..4] = [],
    log_buf:         u8[..512]         = [],
    log_count:       i64               = 0,
    host_calls:      i64               = 0,
    grow_intercepts: i64               = 0,
    denied:          bool              = false,
    deny_status:     i32               = 0,
    deny_reason:     u8[..64]          = [],
    http_status:     i32               = 0,
    trap:            gosling::TrapCode = gosling::TrapCode.None,
    fuel_used:       u64               = 0,
    final_pages:     u32               = 0,
}

fn outcome_reset(o: ProxyRunOutcome&) {
    o.req_headers.clear();
    o.out_headers.clear();
    o.log_buf.clear();
    o.log_count = 0;
    o.host_calls = 0;
    o.grow_intercepts = 0;
    o.denied = false;
    o.deny_status = 0;
    o.deny_reason.clear();
    o.http_status = 0;
    o.trap = gosling::TrapCode.None;
    o.fuel_used = 0;
    o.final_pages = 0;
}

fn outcome_add_req_hdr(o: ProxyRunOutcome&, name: const u8[:], val: const u8[:]) {
    guard o.req_headers.len < o.req_headers.cap else { return; }
    var h = ParityHeader { .. };
    if name.len <= h.name.cap { h.name.append(name); }
    if val.len <= h.val.cap { h.val.append(val); }
    o.req_headers.push(h);
}

fn proxy_dispatch_host(
    inst:      gosling::Instance&,
    mod:       const gosling::Module&,
    o:         ProxyRunOutcome&,
    imp_idx:   u32,
    args_base: i64,
) -> gosling::TrapCode {
    guard imp_idx < mod.import_funcs.len else { return gosling::TrapCode.InvalidFunctionIndex; }
    let imp = mod.import_funcs[imp_idx as i64];
    guard imp.module_name[..] == "env" else { return gosling::TrapCode.HostTrap; }
    guard args_base >= 0 && args_base <= inst.regs.len - 4 else { return gosling::TrapCode.ValueStackExhausted; }

    o.host_calls += 1;
    let fname = imp.field_name[..];
    if fname == "get_header" {
        let n_ptr = inst.regs[args_base] as! u32;
        let n_len = (inst.regs[args_base + 1] as! u32) as! i32;
        let v_ptr = inst.regs[args_base + 2] as! u32;
        let v_cap = (inst.regs[args_base + 3] as! u32) as! i32;
        var rc: i32 = -1;
        if n_len >= 0 && v_cap >= 0 {
            let ns, ok_n = gosling::get_memory_slice(inst, n_ptr, n_len as! u32);
            if ok_n {
                for &h in o.req_headers {
                    if h.name[..] == ns {
                        if h.val.len > v_cap {
                            rc = -2;
                        } else if gosling::memory_init(inst.mem, v_ptr, h.val[..]) == gosling::TrapCode.None {
                            rc = h.val.len as! i32;
                        }
                        break;
                    }
                }
            }
        }
        inst.regs[args_base] = rc as! u32;
        return gosling::TrapCode.None;
    }
    if fname == "set_header" {
        let n_ptr = inst.regs[args_base] as! u32;
        let n_len = (inst.regs[args_base + 1] as! u32) as! i32;
        let v_ptr = inst.regs[args_base + 2] as! u32;
        let v_len = (inst.regs[args_base + 3] as! u32) as! i32;
        var rc: i32 = -1;
        if o.out_headers.len < o.out_headers.cap && n_len >= 0 && v_len >= 0 {
            let ns, ok_n = gosling::get_memory_slice(inst, n_ptr, n_len as! u32);
            let vs, ok_v = gosling::get_memory_slice(inst, v_ptr, v_len as! u32);
            if ok_n && ok_v && ns.len <= 64 && vs.len <= 320 {
                var h = ParityHeader { .. };
                h.name.append(ns);
                h.val.append(vs);
                o.out_headers.push(h);
                rc = 0;
            }
        }
        inst.regs[args_base] = rc as! u32;
        return gosling::TrapCode.None;
    }
    if fname == "log" {
        let m_ptr = inst.regs[args_base + 1] as! u32;
        let m_len = (inst.regs[args_base + 2] as! u32) as! i32;
        if m_len > 0 {
            let ms, ok_m = gosling::get_memory_slice(inst, m_ptr, m_len as! u32);
            if ok_m {
                if o.log_buf.len > 0 && o.log_buf.len < o.log_buf.cap { o.log_buf.push(';'); }
                if ms.len <= o.log_buf.cap - o.log_buf.len { o.log_buf.append(ms); }
            }
        }
        o.log_count += 1;
        return gosling::TrapCode.None;
    }
    if fname == "deny_request" {
        let code = (inst.regs[args_base] as! u32) as! i32;
        let r_ptr = inst.regs[args_base + 1] as! u32;
        let r_len = (inst.regs[args_base + 2] as! u32) as! i32;
        o.denied = true;
        o.deny_status = code;
        o.deny_reason.clear();
        if r_len > 0 {
            let rs, ok_r = gosling::get_memory_slice(inst, r_ptr, r_len as! u32);
            if ok_r && rs.len <= o.deny_reason.cap { o.deny_reason.append(rs); }
        }
        return gosling::TrapCode.None;
    }
    return gosling::TrapCode.HostTrap;
}

fn run_proxy_once(
    inst:        gosling::Instance&,
    mod:         const gosling::Module&,
    jit:         const gosling::JitModule&,
    use_jit:     bool,
    o:           ProxyRunOutcome&,
    lim:         gosling::SandboxLimits,
    fuel_budget: u64,
) {
    let tr_i = gosling::instantiate(inst, mod, lim);
    guard tr_i == gosling::TrapCode.None else {
        o.trap = tr_i;
        o.http_status = 500;
        return;
    }
    gosling::set_fuel(inst, fuel_budget);

    var exec = gosling::ExecState { .. };
    let empty: gosling::Val[..1] = [];
    let ft, tr_b = gosling::begin_export_call(inst, mod, "on_request_headers", empty[..], exec, 0, 0, true);
    guard tr_b == gosling::TrapCode.None else {
        o.trap = tr_b;
        o.http_status = 500;
        return;
    }

    while true {
        let ev = if use_jit {
            gosling::jit_step(inst, mod, jit, exec)
        } else {
            gosling::step(inst, mod, exec)
        };
        match ev.kind {
            Done => {
                let res, tr_f = gosling::finish_export_call(inst, mod, ft, 0);
                o.trap = tr_f;
                o.http_status = if tr_f == gosling::TrapCode.None && res.len > 0 {
                    gosling::as_i32(res[0])
                } else {
                    500
                };
                break;
            },
            HostCall => {
                let tr_h = proxy_dispatch_host(inst, mod, o, ev.import_idx, ev.args_base);
                if tr_h != gosling::TrapCode.None {
                    o.trap = tr_h;
                    o.http_status = 500;
                    break;
                }
            },
            MemoryGrow => {
                o.grow_intercepts += 1;
                if ev.grow_dst >= 0 && ev.grow_dst < inst.regs.len {
                    inst.regs[ev.grow_dst] = 0xFFFFFFFF;
                }
            },
            OutOfFuel => {
                o.trap = gosling::TrapCode.OutOfFuel;
                o.denied = true;
                o.deny_status = 504;
                o.http_status = 504;
                break;
            },
            Trap => {
                o.trap = ev.trap;
                o.http_status = 500;
                break;
            },
        }
    }
    o.fuel_used = fuel_budget - gosling::remaining_fuel(inst);
    o.final_pages = inst.mem.pages;
}

fn assert_proxy_parity(sub: lit::T&, a: const ProxyRunOutcome&, b: const ProxyRunOutcome&) {
    sub.assert_eq(a.http_status, b.http_status, "http_status parity");
    sub.assert_eq(a.trap, b.trap, "trap parity");
    sub.assert_eq(a.denied, b.denied, "denied parity");
    sub.assert_eq(a.deny_status, b.deny_status, "deny_status parity");
    sub.assert_eq(a.deny_reason[..], b.deny_reason[..], "deny_reason parity");
    sub.assert_eq(a.host_calls, b.host_calls, "host_calls parity");
    sub.assert_eq(a.grow_intercepts, b.grow_intercepts, "grow_intercepts parity");
    sub.assert_eq(a.log_count, b.log_count, "log_count parity");
    sub.assert_eq(a.log_buf[..], b.log_buf[..], "log_buf parity");
    sub.assert_eq(a.fuel_used, b.fuel_used, "fuel_used parity");
    sub.assert_eq(a.final_pages, b.final_pages, "memory pages parity");
    sub.assert_eq(a.out_headers.len, b.out_headers.len, "injected header count parity");
    for i in min(a.out_headers.len, b.out_headers.len) {
        sub.assert_eq(a.out_headers[i].name[..], b.out_headers[i].name[..], "hdr name parity");
        sub.assert_eq(a.out_headers[i].val[..], b.out_headers[i].val[..], "hdr val parity");
    }
}

fn call_dual(
    inst_i: gosling::Instance&,
    inst_j: gosling::Instance&,
    mod:    const gosling::Module&,
    jit:    const gosling::JitModule&,
    exp:    const u8[:],
    args:   const gosling::Val[:],
    fuel:   u64,
) -> gosling::Val[..8], gosling::TrapCode, gosling::Val[..8], gosling::TrapCode, u64, u64 {
    gosling::set_fuel(inst_i, fuel);
    gosling::set_fuel(inst_j, fuel);
    let ri, ti = gosling::call(inst_i, mod, exp, args);
    let rj, tj = gosling::jit_call(inst_j, mod, jit, exp, args);
    return ri, ti, rj, tj, fuel - gosling::remaining_fuel(inst_i), fuel - gosling::remaining_fuel(inst_j);
}

fn test_workload_a_json_parser(t: lit::T&) {
    let lim = gosling::SandboxLimits { max_memory_pages: 4, initial_fuel: 5000000, enable_fuel: true, .. };
    var mod = gosling::Module { .. };
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };

    t.run("clang -O2 JSON validator & field extractor Interp vs JIT parity") { sub =>
        sub.assert_eq(gosling::parse_module(mod, workloads_data::WASM_JSON_PARSER[..], lim), gosling::WasmError.Ok, "parse json_parser.wasm");
        sub.assert_true(gosling::jit_compile_module(jit, mod), "jit compile json_parser.wasm");
        sub.assert_eq(gosling::instantiate(inst_i, mod, lim), gosling::TrapCode.None, "inst_i");
        sub.assert_eq(gosling::instantiate(inst_j, mod, lim), gosling::TrapCode.None, "inst_j");

        let sample = "{\"service\":\"gosling\\nedge\\t\\u0041\",\"version\":2.5e1,\"ok\":true,\"nested\":{\"arr\":[1,-2,null]},\"empty\":[]}";
        sub.assert_eq(gosling::memory_init(inst_i.mem, ARENA_BASE, sample), gosling::TrapCode.None, "write sample i");
        sub.assert_eq(gosling::memory_init(inst_j.mem, ARENA_BASE, sample), gosling::TrapCode.None, "write sample j");

        // 1. Validate & count keys
        let v_args: gosling::Val[2] = [gosling::val_u32(ARENA_BASE), gosling::val_i32(sample.len as! i32)];
        let ri, ti, rj, tj, fi, fj = call_dual(inst_i, inst_j, mod, jit, "json_validate", v_args[..], 500000);
        sub.assert_eq(ti, gosling::TrapCode.None, "validate interp ok");
        sub.assert_eq(tj, gosling::TrapCode.None, "validate jit ok");
        sub.assert_eq(gosling::as_i32(ri[0]), 1, "valid json returns 1");
        sub.assert_eq(gosling::as_i32(rj[0]), 1, "jit valid json returns 1");
        sub.assert_eq(fi, fj, "validate fuel parity");

        let ci, tci, cj, tcj, fci, fcj = call_dual(inst_i, inst_j, mod, jit, "json_count_keys", v_args[..], 500000);
        sub.assert_eq(tci, gosling::TrapCode.None, "count interp ok");
        sub.assert_eq(tcj, gosling::TrapCode.None, "count jit ok");
        sub.assert_eq(gosling::as_i32(ci[0]), 5, "5 top-level keys");
        sub.assert_eq(gosling::as_i32(cj[0]), 5, "jit 5 top-level keys");
        sub.assert_eq(fci, fcj, "count fuel parity");

        // 2. Extract escaped string field ("service")
        let key1 = "service";
        let key_ptr: u32 = ARENA_BASE + 1024;
        let out_ptr: u32 = ARENA_BASE + 2048;
        sub.assert_eq(gosling::memory_init(inst_i.mem, key_ptr, key1), gosling::TrapCode.None, "key i");
        sub.assert_eq(gosling::memory_init(inst_j.mem, key_ptr, key1), gosling::TrapCode.None, "key j");

        let e_args: gosling::Val[6] = [
            gosling::val_u32(ARENA_BASE),
            gosling::val_i32(sample.len as! i32),
            gosling::val_u32(key_ptr),
            gosling::val_i32(key1.len as! i32),
            gosling::val_u32(out_ptr),
            gosling::val_i32(128),
        ];
        let ei, tei, ej, tej, fei, fej = call_dual(inst_i, inst_j, mod, jit, "json_extract_field", e_args[..], 500000);
        sub.assert_eq(tei, gosling::TrapCode.None, "extract interp ok");
        sub.assert_eq(tej, gosling::TrapCode.None, "extract jit ok");
        let n_i = gosling::as_i32(ei[0]);
        let n_j = gosling::as_i32(ej[0]);
        sub.assert_eq(n_i, n_j, "extract len parity");
        sub.assert_eq(fei, fej, "extract fuel parity");
        let si, ok_si = gosling::get_memory_slice(inst_i, out_ptr, n_i as! u32);
        let sj, ok_sj = gosling::get_memory_slice(inst_j, out_ptr, n_j as! u32);
        sub.assert_true(ok_si && ok_sj, "extracted slices readable");
        sub.assert_eq(si, "gosling\nedge\tA", "unescaped string matches");
        sub.assert_eq(si, sj, "extracted bytes bit-exact parity");

        // 3. Extract missing key -> -1
        let miss = "nope";
        sub.assert_eq(gosling::memory_init(inst_i.mem, key_ptr, miss), gosling::TrapCode.None, "miss i");
        sub.assert_eq(gosling::memory_init(inst_j.mem, key_ptr, miss), gosling::TrapCode.None, "miss j");
        let m_args: gosling::Val[6] = [
            gosling::val_u32(ARENA_BASE),
            gosling::val_i32(sample.len as! i32),
            gosling::val_u32(key_ptr),
            gosling::val_i32(miss.len as! i32),
            gosling::val_u32(out_ptr),
            gosling::val_i32(128),
        ];
        let mi, _, mj, _, _, _ = call_dual(inst_i, inst_j, mod, jit, "json_extract_field", m_args[..], 500000);
        sub.assert_eq(gosling::as_i32(mi[0]), -1, "missing key returns -1");
        sub.assert_eq(gosling::as_i32(mj[0]), -1, "jit missing key returns -1");

        // 4. Negative cases: bad escape, leading zero, trailing garbage, depth overflow
        let bad_cases: (const u8[:])[4] = [
            "{\"k\":\"\\x\"}",
            "{\"n\":01}",
            "{\"a\":1} trailing",
            "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[0]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]",
        ];
        let exp_errs: i32[4] = [-3, -4, -6, -5];
        for k in 4 {
            let bc = bad_cases[k];
            sub.assert_eq(gosling::memory_init(inst_i.mem, ARENA_BASE, bc), gosling::TrapCode.None, "bad i");
            sub.assert_eq(gosling::memory_init(inst_j.mem, ARENA_BASE, bc), gosling::TrapCode.None, "bad j");
            let ba: gosling::Val[2] = [gosling::val_u32(ARENA_BASE), gosling::val_i32(bc.len as! i32)];
            let bi, tbi, bj, tbj, fbi, fbj = call_dual(inst_i, inst_j, mod, jit, "json_validate", ba[..], 500000);
            sub.assert_eq(tbi, gosling::TrapCode.None, "bad interp no trap");
            sub.assert_eq(tbj, gosling::TrapCode.None, "bad jit no trap");
            sub.assert_eq(gosling::as_i32(bi[0]), exp_errs[k], "expected negative error");
            sub.assert_eq(gosling::as_i32(bj[0]), exp_errs[k], "jit expected negative error");
            sub.assert_eq(fbi, fbj, "bad case fuel parity");
        }
    };
}

fn test_workload_b_crc_lz77(t: lit::T&) {
    let lim = gosling::SandboxLimits { max_memory_pages: 4, initial_fuel: 5000000, enable_fuel: true, .. };
    var mod = gosling::Module { .. };
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };

    t.run("clang -O2 CRC32 (active data segment) + LZ77/RLE round-trip parity") { sub =>
        sub.assert_eq(gosling::parse_module(mod, workloads_data::WASM_CRC_LZ77[..], lim), gosling::WasmError.Ok, "parse crc_lz77.wasm");
        sub.assert_true(gosling::jit_compile_module(jit, mod), "jit compile crc_lz77.wasm");
        sub.assert_eq(gosling::instantiate(inst_i, mod, lim), gosling::TrapCode.None, "inst_i");
        sub.assert_eq(gosling::instantiate(inst_j, mod, lim), gosling::TrapCode.None, "inst_j");

        // 1. Standard IEEE 802.3 CRC32 vector: "123456789" -> 0xCBF43926
        let vec = "123456789";
        sub.assert_eq(gosling::memory_init(inst_i.mem, ARENA_BASE, vec), gosling::TrapCode.None, "vec i");
        sub.assert_eq(gosling::memory_init(inst_j.mem, ARENA_BASE, vec), gosling::TrapCode.None, "vec j");
        let c_args: gosling::Val[2] = [gosling::val_u32(ARENA_BASE), gosling::val_i32(9)];
        let ri, ti, rj, tj, fi, fj = call_dual(inst_i, inst_j, mod, jit, "crc32_compute", c_args[..], 500000);
        sub.assert_eq(ti, gosling::TrapCode.None, "crc interp ok");
        sub.assert_eq(tj, gosling::TrapCode.None, "crc jit ok");
        sub.assert_eq(gosling::as_u32(ri[0]), 0xCBF43926, "IEEE CRC32 vector matches");
        sub.assert_eq(gosling::as_u32(rj[0]), 0xCBF43926, "JIT IEEE CRC32 matches");
        sub.assert_eq(fi, fj, "crc32 fuel parity");

        // 2. mix_hash32 rotation & XOR folding parity
        let h_args: gosling::Val[3] = [gosling::val_u32(ARENA_BASE), gosling::val_i32(9), gosling::val_u32(0xDEADBEEF)];
        let hi, _, hj, _, fhi, fhj = call_dual(inst_i, inst_j, mod, jit, "mix_hash32", h_args[..], 500000);
        sub.assert_eq(gosling::as_u32(hi[0]), gosling::as_u32(hj[0]), "mix_hash32 bit-exact parity");
        sub.assert_eq(fhi, fhj, "mix_hash32 fuel parity");

        // 3. LZ77 + RLE compression/decompression round-trip on repetitive HTTP log + RLE run
        var payload: u8[..1024] = [];
        for _ in 6 {
            payload.append("GET /api/v1/orders HTTP/1.1\r\nHost: edge.gosling.dev\r\nX-Wasm: gosling\r\n\r\n");
        }
        for _ in 40 { payload.push('Z'); }
        payload.append("END_MARKER_0123456789");

        let src_ptr:     u32 = ARENA_BASE;
        let scratch_ptr: u32 = ARENA_BASE + 2048;
        let out_ptr:     u32 = ARENA_BASE + 4096;
        sub.assert_eq(gosling::memory_init(inst_i.mem, src_ptr, payload[..]), gosling::TrapCode.None, "payload i");
        sub.assert_eq(gosling::memory_init(inst_j.mem, src_ptr, payload[..]), gosling::TrapCode.None, "payload j");

        let rt_args: gosling::Val[6] = [
            gosling::val_u32(src_ptr),
            gosling::val_i32(payload.len as! i32),
            gosling::val_u32(scratch_ptr),
            gosling::val_i32(2048),
            gosling::val_u32(out_ptr),
            gosling::val_i32(2048),
        ];
        let rti, trti, rtj, trtj, frti, frtj = call_dual(inst_i, inst_j, mod, jit, "roundtrip_verify", rt_args[..], 2000000);
        sub.assert_eq(trti, gosling::TrapCode.None, "roundtrip interp ok");
        sub.assert_eq(trtj, gosling::TrapCode.None, "roundtrip jit ok");
        let comp_i = gosling::as_i32(rti[0]);
        let comp_j = gosling::as_i32(rtj[0]);
        sub.assert_true(comp_i > 0 && comp_i < (payload.len / 2), "LZ77 achieved >50% compression");
        sub.assert_eq(comp_i, comp_j, "compressed length parity");
        sub.assert_eq(frti, frtj, "roundtrip fuel parity");

        // Verify bit-exact identical compressed stream AND restored output in guest linear memory
        let cmp_si, ok_ci = gosling::get_memory_slice(inst_i, scratch_ptr, comp_i as! u32);
        let cmp_sj, ok_cj = gosling::get_memory_slice(inst_j, scratch_ptr, comp_j as! u32);
        sub.assert_true(ok_ci && ok_cj, "compressed slices readable");
        sub.assert_eq(cmp_si, cmp_sj, "compressed bytes bit-exact parity");

        let dec_si, ok_di = gosling::get_memory_slice(inst_i, out_ptr, payload.len as! u32);
        let dec_sj, ok_dj = gosling::get_memory_slice(inst_j, out_ptr, payload.len as! u32);
        sub.assert_true(ok_di && ok_dj, "decompressed slices readable");
        sub.assert_eq(dec_si, payload[..], "decompressed matches original");
        sub.assert_eq(dec_si, dec_sj, "decompressed bytes bit-exact parity");

        // 4. Negative corrupt stream check (invalid back-reference distance -> -4)
        let bad_stream: u8[3] = [0x82, 0x05, 0x00];
        sub.assert_eq(gosling::memory_init(inst_i.mem, scratch_ptr, bad_stream[..]), gosling::TrapCode.None, "bad lz i");
        sub.assert_eq(gosling::memory_init(inst_j.mem, scratch_ptr, bad_stream[..]), gosling::TrapCode.None, "bad lz j");
        let d_args: gosling::Val[4] = [
            gosling::val_u32(scratch_ptr),
            gosling::val_i32(3),
            gosling::val_u32(out_ptr),
            gosling::val_i32(256),
        ];
        let di, _, dj, _, _, _ = call_dual(inst_i, inst_j, mod, jit, "lz77_decompress", d_args[..], 500000);
        sub.assert_eq(gosling::as_i32(di[0]), -4, "corrupt back-ref returns -4");
        sub.assert_eq(gosling::as_i32(dj[0]), -4, "jit corrupt back-ref returns -4");
    };
}

fn configure_proxy_scenario(o: ProxyRunOutcome&, scenario: i64) {
    outcome_reset(o);
    if scenario == 0 {
        outcome_add_req_hdr(o, ":method", "GET");
        outcome_add_req_hdr(o, ":path", "/api/v1/orders");
        outcome_add_req_hdr(o, "authorization", "Bearer edge-secret-42");
    } else if scenario == 1 {
        outcome_add_req_hdr(o, ":method", "GET");
        outcome_add_req_hdr(o, ":path", "/health");
    } else if scenario == 2 {
        outcome_add_req_hdr(o, ":method", "GET");
        outcome_add_req_hdr(o, ":path", "/admin/console");
        outcome_add_req_hdr(o, "authorization", "Bearer edge-secret-42");
    } else if scenario == 3 {
        outcome_add_req_hdr(o, ":method", "POST");
        outcome_add_req_hdr(o, ":path", "/api/v1/payments");
    } else if scenario == 4 {
        outcome_add_req_hdr(o, ":method", "POST");
        outcome_add_req_hdr(o, ":path", "/api/v1/blob");
        outcome_add_req_hdr(o, "authorization", "Bearer edge-secret-42");
        var big: u8[..320] = [];
        for _ in 300 { big.push('X'); }
        outcome_add_req_hdr(o, "x-custom-payload", big[..]);
    } else if scenario == 5 {
        outcome_add_req_hdr(o, ":method", "GET");
        outcome_add_req_hdr(o, ":path", "/grow/hostile");
        outcome_add_req_hdr(o, "authorization", "Bearer edge-secret-42");
    } else {
        outcome_add_req_hdr(o, ":method", "GET");
        outcome_add_req_hdr(o, ":path", "/spin/dos");
    }
}

fn test_workload_c_proxy_wasm_filter(t: lit::T&) {
    let lim = gosling::SandboxLimits { max_memory_pages: 4, initial_fuel: 20000, enable_fuel: true, .. };
    var mod = gosling::Module { .. };
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    var out_i = ProxyRunOutcome { .. };
    var out_j = ProxyRunOutcome { .. };

    t.run("clang -O2 Proxy-Wasm filter Interp vs JIT parity (incl. hostile grow & DoS)") { sub =>
        sub.assert_eq(gosling::parse_module(mod, workloads_data::WASM_PROXY_FILTER[..], lim), gosling::WasmError.Ok, "parse proxy_wasm_filter.wasm");
        sub.assert_true(gosling::jit_compile_module(jit, mod), "jit compile proxy_wasm_filter.wasm");

        let expected_status: i32[7] = [200, 200, 403, 401, 413, 507, 504];
        for s in 7 {
            configure_proxy_scenario(out_i, s);
            configure_proxy_scenario(out_j, s);
            run_proxy_once(inst_i, mod, jit, false, out_i, lim, 20000);
            run_proxy_once(inst_j, mod, jit, true, out_j, lim, 20000);
            sub.assert_eq(out_i.http_status, expected_status[s], "expected scenario status");
            assert_proxy_parity(sub, out_i, out_j);
        }

        // Verify specific injected headers on scenario 0 (allowed GET)
        configure_proxy_scenario(out_j, 0);
        run_proxy_once(inst_j, mod, jit, true, out_j, lim, 20000);
        sub.assert_eq(out_j.out_headers.len, 2, "2 injected headers");
        sub.assert_eq(out_j.out_headers[0].name[..], "X-Wasm-Filter", "filter header name");
        sub.assert_eq(out_j.out_headers[0].val[..], "gosling", "filter header val");
        sub.assert_eq(out_j.out_headers[1].name[..], "X-Request-Hash", "hash header name");
        sub.assert_eq(out_j.out_headers[1].val.len, 8, "8-char hex request hash");

        // Verify hostile memory.grow was intercepted and guest memory stayed at 1 page
        configure_proxy_scenario(out_j, 5);
        run_proxy_once(inst_j, mod, jit, true, out_j, lim, 20000);
        sub.assert_eq(out_j.grow_intercepts, 1, "intercepted 1 memory.grow");
        sub.assert_eq(out_j.final_pages, 1, "pages stayed at 1");
        sub.assert_eq(out_j.deny_reason[..], "memory quota exceeded", "deny reason");

        // Verify hostile CPU DoS hit OutOfFuel and sandbox recovered cleanly on next request
        configure_proxy_scenario(out_j, 6);
        run_proxy_once(inst_j, mod, jit, true, out_j, lim, 20000);
        sub.assert_eq(out_j.trap, gosling::TrapCode.OutOfFuel, "DoS stopped by OutOfFuel");
        configure_proxy_scenario(out_j, 0);
        run_proxy_once(inst_j, mod, jit, true, out_j, lim, 20000);
        sub.assert_eq(out_j.http_status, 200, "instance recovered cleanly after DoS");
    };
}

fn test_workload_d_rust_wasi(t: lit::T&) {
    let lim = gosling::SandboxLimits { max_memory_pages: 8, initial_fuel: 2000000, enable_fuel: true, .. };
    var mod = gosling::Module { .. };
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };

    t.run("rustc wasm32-wasip1 WASI CLI (_start, args, env, fd_write, proc_exit) parity") { sub =>
        sub.assert_eq(gosling::parse_module(mod, workloads_data::WASM_RUST_WASI_CLI[..], lim), gosling::WasmError.Ok, "parse rust wasi_cli.wasm");
        sub.assert_true(gosling::jit_compile_module(jit, mod), "jit compile rust wasi_cli.wasm");

        sub.assert_true(gosling::wasi_add_arg(inst_i.wasi, "gosling-cli"), "arg0 i");
        sub.assert_true(gosling::wasi_add_arg(inst_i.wasi, "--mode=edge"), "arg1 i");
        sub.assert_true(gosling::wasi_add_arg(inst_i.wasi, "req-99"), "arg2 i");
        sub.assert_true(gosling::wasi_add_env(inst_i.wasi, "ENV=prod"), "env0 i");
        sub.assert_true(gosling::wasi_add_env(inst_i.wasi, "REGION=eu-west"), "env1 i");

        sub.assert_true(gosling::wasi_add_arg(inst_j.wasi, "gosling-cli"), "arg0 j");
        sub.assert_true(gosling::wasi_add_arg(inst_j.wasi, "--mode=edge"), "arg1 j");
        sub.assert_true(gosling::wasi_add_arg(inst_j.wasi, "req-99"), "arg2 j");
        sub.assert_true(gosling::wasi_add_env(inst_j.wasi, "ENV=prod"), "env0 j");
        sub.assert_true(gosling::wasi_add_env(inst_j.wasi, "REGION=eu-west"), "env1 j");

        sub.assert_eq(gosling::instantiate(inst_i, mod, lim), gosling::TrapCode.None, "inst_i");
        sub.assert_eq(gosling::instantiate(inst_j, mod, lim), gosling::TrapCode.None, "inst_j");

        let empty: gosling::Val[..1] = [];
        let _, ti, _, tj, fi, fj = call_dual(inst_i, inst_j, mod, jit, "_start", empty[..], 1000000);
        sub.assert_eq(ti, gosling::TrapCode.WasiExit, "interp WasiExit");
        sub.assert_eq(tj, gosling::TrapCode.WasiExit, "jit WasiExit");
        sub.assert_eq(inst_i.wasi.exit_code, 0, "interp exit code 0");
        sub.assert_eq(inst_j.wasi.exit_code, 0, "jit exit code 0");
        sub.assert_eq(fi, fj, "rust wasi fuel parity");

        let out_i = gosling::captured_stdout(inst_i);
        let out_j = gosling::captured_stdout(inst_j);
        sub.assert_eq(out_i, out_j, "rust wasi stdout bit-exact parity");
        let expected_prefix = "rust-wasi args=3 [gosling-cli,--mode=edge,req-99] env=2 [ENV=prod,REGION=eu-west] fnv32=";
        sub.assert_true(out_i.len == expected_prefix.len + 9, "stdout length matches format");
        sub.assert_eq(out_i[0..expected_prefix.len], expected_prefix, "stdout args/env summary matches");
    };
}

fn verify_proxy_500_const_mem() {
    let lim = gosling::SandboxLimits { max_memory_pages: 4, initial_fuel: 20000, enable_fuel: true, .. };
    var mod = gosling::Module { .. };
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    var inst = gosling::Instance { .. };
    var out = ProxyRunOutcome { .. };
    var probe: u8[>..] = [];
    var diag:  u8[>..] = [];

    assert(gosling::parse_module(mod, workloads_data::WASM_PROXY_FILTER[..], lim) == gosling::WasmError.Ok);
    assert(gosling::jit_compile_module(jit, mod));

    // Warm up every scenario once so steady-state Instance buffers reach their plateau.
    for s in 7 {
        configure_proxy_scenario(out, s);
        run_proxy_once(inst, mod, jit, true, out, lim, 20000);
    }

    let steady_mem = inst.mem.bytes.len;
    let steady_regs = inst.regs.len;
    let steady_frames = inst.fast_frames.len;

    lit::prof_reset();
    let ok_zero = lit::verify_zero_allocs(probe, diag) {
        lit::prof_span("const.proxy_500_reqs") {
            for r in 500 {
                let s = r % 7;
                configure_proxy_scenario(out, s);
                run_proxy_once(inst, mod, jit, true, out, lim, 20000);
                let exp: i32 = match s {
                    0, 1 => 200,
                    2 => 403,
                    3 => 401,
                    4 => 413,
                    5 => 507,
                    _ => 504,
                };
                assert(out.http_status == exp);
            }
        };
    };
    assert(ok_zero);
    assert(inst.mem.bytes.len == steady_mem);
    assert(inst.regs.len == steady_regs);
    assert(inst.fast_frames.len == steady_frames);

    let sid = lit::prof_find_stage("const.proxy_500_reqs");
    assert(sid >= 0);
    let net_b = lit::prof_stage_net_bytes(sid);
    let allocs = lit::prof_stage_pool_allocs(sid);
    assert(net_b == 0 && allocs == 0);
    print("CONST_MEM_PROXY_500_REQS: OK (net=", net_b, " B, pool_allocs=", allocs, ")\n");
}

fn main() {
    var runner = lit::new_runner("Gosling Real-World C/Rust Wasm Integration Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Workload A: clang -O2 JSON Parser & Extractor (Interp vs JIT)", test_workload_a_json_parser);
    lit::run_case(runner, "2. Workload B: clang -O2 CRC32 + LZ77/RLE Round-Trip (Interp vs JIT)", test_workload_b_crc_lz77);
    lit::run_case(runner, "3. Workload C: clang -O2 Proxy-Wasm Edge Filter & Hostile Isolation", test_workload_c_proxy_wasm_filter);
    lit::run_case(runner, "4. Workload D: rustc wasm32-wasip1 WASI CLI (Interp vs JIT)", test_workload_d_rust_wasi);
    let ok = lit::finish(runner);
    assert(ok);

    verify_proxy_500_const_mem();
}
