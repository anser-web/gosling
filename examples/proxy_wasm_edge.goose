// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Vulkan-style Sans-IO Proxy-Wasm Edge Filter example for gosling.
//
// Architecture:
//   - Compiles the real clang-built Proxy-Wasm C filter ONCE into an immutable
//     `Module` + ONE shared `JitModule` (analogous to a `VkPipeline`).
//   - Reuses a single caller-owned `Instance` across all requests with 0 B
//     surviving data-stack growth per request.
//   - Drives execution via a flat Sans-IO command loop (`jit_step`) handling
//     `HostCall`, `MemoryGrow` interception, `OutOfFuel` DoS cutoffs, `Done`,
//     and `Trap` without re-entrant host callbacks or OS signal handlers.
import std;
import os;
import gosling from "..";
import workloads_data from ".";

const MAX_REQ_HEADERS:      i64 = 8;
const MAX_INJECTED_HEADERS: i64 = 4;
const PER_REQ_FUEL_BUDGET:  u64 = 20000;

struct HttpHeader {
    name: u8[..64]  = [],
    val:  u8[..320] = [],
}

struct EdgeRequestCtx {
    req_headers:     HttpHeader[..8]   = [],
    out_headers:     HttpHeader[..4]   = [],
    log_buf:         u8[..512]         = [],
    log_count:       i64               = 0,
    host_calls:      i64               = 0,
    grow_intercepts: i64               = 0,
    denied:          bool              = false,
    deny_status:     i32               = 0,
    deny_reason:     u8[..64]          = [],
    http_status:     i32               = 0,
    verdict_trap:    gosling::TrapCode = gosling::TrapCode.None,
    fuel_used:       u64               = 0,
}

fn reset_ctx(ctx: EdgeRequestCtx&) {
    ctx.req_headers.clear();
    ctx.out_headers.clear();
    ctx.log_buf.clear();
    ctx.log_count = 0;
    ctx.host_calls = 0;
    ctx.grow_intercepts = 0;
    ctx.denied = false;
    ctx.deny_status = 0;
    ctx.deny_reason.clear();
    ctx.http_status = 0;
    ctx.verdict_trap = gosling::TrapCode.None;
    ctx.fuel_used = 0;
}

fn add_req_header(ctx: EdgeRequestCtx&, name: const u8[:], val: const u8[:]) {
    guard ctx.req_headers.len < MAX_REQ_HEADERS && name.len <= 64 else { return; }
    var h = HttpHeader { .. };
    h.name.append(name);
    let n_val = min(val.len, h.val.cap);
    if n_val > 0 { h.val.append(val[0..n_val]); }
    ctx.req_headers.push(h);
}

fn handle_get_header(inst: gosling::Instance&, ctx: const EdgeRequestCtx&, args_base: i64) -> i32 {
    let name_ptr = inst.regs[args_base] as! u32;
    let name_len = (inst.regs[args_base + 1] as! u32) as! i32;
    let val_ptr = inst.regs[args_base + 2] as! u32;
    let val_cap = (inst.regs[args_base + 3] as! u32) as! i32;
    guard name_len >= 0 && val_cap >= 0 else { return -1; }

    let name_slice, ok_n = gosling::get_memory_slice(inst, name_ptr, name_len as! u32);
    guard ok_n else { return -1; }

    for &h in ctx.req_headers {
        if h.name[..] == name_slice {
            if h.val.len > val_cap {
                return -2;
            }
            let tr = gosling::memory_init(inst.mem, val_ptr, h.val[..]);
            guard tr == gosling::TrapCode.None else { return -1; }
            return h.val.len as! i32;
        }
    }
    return -1;
}

fn handle_set_header(inst: const gosling::Instance&, ctx: EdgeRequestCtx&, args_base: i64) -> i32 {
    guard ctx.out_headers.len < MAX_INJECTED_HEADERS else { return -1; }
    let name_ptr = inst.regs[args_base] as! u32;
    let name_len = (inst.regs[args_base + 1] as! u32) as! i32;
    let val_ptr = inst.regs[args_base + 2] as! u32;
    let val_len = (inst.regs[args_base + 3] as! u32) as! i32;
    guard name_len >= 0 && val_len >= 0 else { return -1; }

    let name_s, ok_n = gosling::get_memory_slice(inst, name_ptr, name_len as! u32);
    let val_s, ok_v = gosling::get_memory_slice(inst, val_ptr, val_len as! u32);
    guard ok_n && ok_v else { return -1; }

    var h = HttpHeader { .. };
    guard name_s.len <= h.name.cap && val_s.len <= h.val.cap else { return -1; }
    h.name.append(name_s);
    h.val.append(val_s);
    ctx.out_headers.push(h);
    return 0;
}

fn handle_host_call(
    inst:      gosling::Instance&,
    mod:       const gosling::Module&,
    ctx:       EdgeRequestCtx&,
    imp_idx:   u32,
    args_base: i64,
) -> gosling::TrapCode {
    guard imp_idx < mod.import_funcs.len else { return gosling::TrapCode.InvalidFunctionIndex; }
    let imp = mod.import_funcs[imp_idx as i64];
    guard imp.module_name[..] == "env" else { return gosling::TrapCode.HostTrap; }
    guard args_base >= 0 && args_base <= inst.regs.len - 4 else { return gosling::TrapCode.ValueStackExhausted; }

    ctx.host_calls += 1;
    let fname = imp.field_name[..];
    if fname == "get_header" {
        let rc = handle_get_header(inst, ctx, args_base);
        inst.regs[args_base] = rc as! u32;
        return gosling::TrapCode.None;
    }
    if fname == "set_header" {
        let rc = handle_set_header(inst, ctx, args_base);
        inst.regs[args_base] = rc as! u32;
        return gosling::TrapCode.None;
    }
    if fname == "log" {
        let msg_ptr = inst.regs[args_base + 1] as! u32;
        let msg_len = (inst.regs[args_base + 2] as! u32) as! i32;
        if msg_len > 0 {
            let msg_s, ok_m = gosling::get_memory_slice(inst, msg_ptr, msg_len as! u32);
            if ok_m {
                if ctx.log_buf.len > 0 && ctx.log_buf.len < ctx.log_buf.cap {
                    ctx.log_buf.push(';');
                }
                if msg_s.len <= ctx.log_buf.cap - ctx.log_buf.len {
                    ctx.log_buf.append(msg_s);
                }
            }
        }
        ctx.log_count += 1;
        return gosling::TrapCode.None;
    }
    if fname == "deny_request" {
        let code = (inst.regs[args_base] as! u32) as! i32;
        let r_ptr = inst.regs[args_base + 1] as! u32;
        let r_len = (inst.regs[args_base + 2] as! u32) as! i32;
        ctx.denied = true;
        ctx.deny_status = code;
        ctx.deny_reason.clear();
        if r_len > 0 {
            let r_s, ok_r = gosling::get_memory_slice(inst, r_ptr, r_len as! u32);
            if ok_r && r_s.len <= ctx.deny_reason.cap {
                ctx.deny_reason.append(r_s);
            }
        }
        return gosling::TrapCode.None;
    }
    return gosling::TrapCode.HostTrap;
}

// Executes one HTTP request against the shared pipeline (`mod` + `jit`) using a
// flat Sans-IO step loop with strict fuel metering and `memory.grow` interception.
fn process_http_request(
    inst:        gosling::Instance&,
    mod:         const gosling::Module&,
    jit:         const gosling::JitModule&,
    ctx:         EdgeRequestCtx&,
    limits:      gosling::SandboxLimits,
    fuel_budget: u64,
) {
    let tr_init = gosling::instantiate(inst, mod, limits);
    guard tr_init == gosling::TrapCode.None else {
        ctx.verdict_trap = tr_init;
        ctx.http_status = 500;
        return;
    }
    gosling::set_fuel(inst, fuel_budget);

    var exec = gosling::ExecState { .. };
    let empty: gosling::Val[..1] = [];
    let ft, tr_b = gosling::begin_export_call(inst, mod, "on_request_headers", empty[..], exec, 0, 0, true);
    guard tr_b == gosling::TrapCode.None else {
        ctx.verdict_trap = tr_b;
        ctx.http_status = 500;
        return;
    }

    while true {
        let ev = gosling::jit_step(inst, mod, jit, exec);
        match ev.kind {
            Done => {
                let res, tr_f = gosling::finish_export_call(inst, mod, ft, 0);
                ctx.verdict_trap = tr_f;
                ctx.http_status = if tr_f == gosling::TrapCode.None && res.len > 0 {
                    gosling::as_i32(res[0])
                } else {
                    500
                };
                break;
            },
            HostCall => {
                let tr_h = handle_host_call(inst, mod, ctx, ev.import_idx, ev.args_base);
                if tr_h != gosling::TrapCode.None {
                    ctx.verdict_trap = tr_h;
                    ctx.http_status = 500;
                    break;
                }
            },
            MemoryGrow => {
                // Deny unauthorized guest memory expansion without crashing the host worker.
                ctx.grow_intercepts += 1;
                if ev.grow_dst >= 0 && ev.grow_dst < inst.regs.len {
                    inst.regs[ev.grow_dst] = 0xFFFFFFFF;
                }
            },
            OutOfFuel => {
                ctx.verdict_trap = gosling::TrapCode.OutOfFuel;
                ctx.denied = true;
                ctx.deny_status = 504;
                ctx.deny_reason.clear();
                ctx.deny_reason.append("fuel budget exhausted");
                ctx.http_status = 504;
                break;
            },
            Trap => {
                ctx.verdict_trap = ev.trap;
                ctx.http_status = 500;
                break;
            },
        }
    }
    ctx.fuel_used = fuel_budget - gosling::remaining_fuel(inst);
}

fn print_verdict(label: const u8[:], ctx: const EdgeRequestCtx&) {
    print(
        "[", label, "] status=", ctx.http_status, " fuel=", ctx.fuel_used,
        " host_calls=", ctx.host_calls, " grow_blocks=", ctx.grow_intercepts,
    );
    if ctx.verdict_trap != gosling::TrapCode.None {
        print("  trap=", gosling::trap_code_name(ctx.verdict_trap));
    }
    if ctx.denied {
        print("  denied=\"", ctx.deny_reason[..], "\"");
    }
    for &h in ctx.out_headers {
        print("  +header ", h.name[..], ": ", h.val[..]);
    }
}

fn main() {
    print("=== Gosling Proxy-Wasm Edge Filter (Vulkan-Style Sans-IO + JIT) ===");

    let limits = gosling::SandboxLimits {
        max_memory_pages: 4,
        initial_fuel:     PER_REQ_FUEL_BUDGET,
        enable_fuel:      true,
        ..
    };

    // 1. Parse & validate once into an immutable Module, then compile once into a shared JitModule.
    var mod = gosling::Module { .. };
    let parse_err = gosling::parse_module(mod, workloads_data::WASM_PROXY_FILTER[..], limits);
    guard parse_err == gosling::WasmError.Ok else {
        print("parse_module failed: ", gosling::wasm_error_name(parse_err));
        assert(false);
        return;
    }

    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    let jit_ok = gosling::jit_compile_module(jit, mod);
    print(
        "Pipeline ready: wasm=", workloads_data::WASM_PROXY_FILTER.len,
        " B, jit_ready=", jit_ok, ", jit_code=", jit.code_len, " B",
    );

    // 2. Allocate ONE reusable Instance + ONE reusable EdgeRequestCtx for all requests.
    var inst = gosling::Instance { .. };
    var ctx = EdgeRequestCtx { .. };

    // Case 1: Allowed authenticated GET request
    reset_ctx(ctx);
    add_req_header(ctx, ":method", "GET");
    add_req_header(ctx, ":path", "/api/v1/orders");
    add_req_header(ctx, "authorization", "Bearer gosling-edge-token-01");
    process_http_request(inst, mod, jit, ctx, limits, PER_REQ_FUEL_BUDGET);
    print_verdict("GET /api/v1/orders (auth)", ctx);
    assert(ctx.http_status == 200 && !ctx.denied && ctx.out_headers.len == 2);

    // Case 2: Forbidden /admin path -> HTTP 403
    reset_ctx(ctx);
    add_req_header(ctx, ":method", "GET");
    add_req_header(ctx, ":path", "/admin/secrets");
    add_req_header(ctx, "authorization", "Bearer gosling-edge-token-01");
    process_http_request(inst, mod, jit, ctx, limits, PER_REQ_FUEL_BUDGET);
    print_verdict("GET /admin/secrets", ctx);
    assert(ctx.http_status == 403 && ctx.denied);

    // Case 3: Missing Authorization header -> HTTP 401
    reset_ctx(ctx);
    add_req_header(ctx, ":method", "POST");
    add_req_header(ctx, ":path", "/api/v1/checkout");
    process_http_request(inst, mod, jit, ctx, limits, PER_REQ_FUEL_BUDGET);
    print_verdict("POST /api/v1/checkout (no auth)", ctx);
    assert(ctx.http_status == 401 && ctx.denied);

    // Case 4: Oversized custom header (>256 B) -> HTTP 413
    reset_ctx(ctx);
    add_req_header(ctx, ":method", "POST");
    add_req_header(ctx, ":path", "/api/v1/upload");
    add_req_header(ctx, "authorization", "Bearer gosling-edge-token-01");
    var big_val: u8[..320] = [];
    for _ in 300 { big_val.push('A'); }
    add_req_header(ctx, "x-custom-payload", big_val[..]);
    process_http_request(inst, mod, jit, ctx, limits, PER_REQ_FUEL_BUDGET);
    print_verdict("POST /api/v1/upload (300B hdr)", ctx);
    assert(ctx.http_status == 413 && ctx.denied);

    // Case 5: Hostile unauthorized memory.grow -> intercepted & denied (HTTP 507)
    reset_ctx(ctx);
    add_req_header(ctx, ":method", "GET");
    add_req_header(ctx, ":path", "/grow/attack");
    add_req_header(ctx, "authorization", "Bearer gosling-edge-token-01");
    process_http_request(inst, mod, jit, ctx, limits, PER_REQ_FUEL_BUDGET);
    print_verdict("GET /grow/attack (hostile grow)", ctx);
    assert(ctx.http_status == 507 && ctx.grow_intercepts == 1 && inst.mem.pages == 1);

    // Case 6: Hostile infinite spin loop -> cut off deterministically by fuel (OutOfFuel)
    reset_ctx(ctx);
    add_req_header(ctx, ":method", "GET");
    add_req_header(ctx, ":path", "/spin/dos");
    process_http_request(inst, mod, jit, ctx, limits, PER_REQ_FUEL_BUDGET);
    print_verdict("GET /spin/dos (CPU DoS cutoff)", ctx);
    assert(ctx.http_status == 504 && ctx.verdict_trap == gosling::TrapCode.OutOfFuel);

    // Case 7: Batch throughput benchmark (500 requests on the same reused Instance)
    let batch_n: i64 = 500;
    let t0 = clock_ns();
    var ok_count: i64 = 0;
    for _ in batch_n {
        reset_ctx(ctx);
        add_req_header(ctx, ":method", "GET");
        add_req_header(ctx, ":path", "/api/v1/orders");
        add_req_header(ctx, "authorization", "Bearer gosling-edge-token-01");
        process_http_request(inst, mod, jit, ctx, limits, PER_REQ_FUEL_BUDGET);
        if ctx.http_status == 200 { ok_count += 1; }
    }
    let dt_ns = clock_ns() - t0;
    let us_total = max(dt_ns / 1000, 1);
    let rps = (batch_n * 1000000) / us_total;
    print(
        "Batch throughput: ", ok_count, "/", batch_n,
        " requests in ", us_total, " us (~", rps, " req/s, zero allocs/req)",
    );
    assert(ok_count == batch_n);
}
