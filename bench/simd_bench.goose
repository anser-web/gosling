// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Standalone Wasm SIMD kernel benchmark comparing interpreter vs x86-64 XMM JIT.
// Runs two linear-memory vector loops (f32x4 AXPY and i32x4 xor/add/mul) plus a cold-op
// baseline (i32x4.shl) so the lowered-vs-cold delta is visible directly.
import std;
import gosling from "..";

fn append_sec(dst: u8[>..]&, sec_id: u8, payload: const u8[:]) {
    dst.push(sec_id);
    gosling::encode_u32_leb(payload.len as! u32, dst);
    dst.append(payload);
}

fn push_body(code: u8[>..]&, body: const u8[:]) {
    gosling::encode_u32_leb(body.len as! u32, code);
    code.append(body);
}

fn push_fd(dst: u8[>..]&, sub_op: u32) {
    dst.push(0xFD);
    gosling::encode_u32_leb(sub_op, dst);
}

// Builds a 1-page module with:
//   f0: f32x4_axpy(iters)  - hot v128.load / f32x4.mul / f32x4.add / v128.store loop
//   f1: i32x4_mix(iters)   - hot v128.load / i32x4.add / i32x4.mul / v128.xor / v128.store loop
//   f2: i32x4_shl_cold(it) - RUN_COLD fallback baseline (v128.load / i32x4.shl / v128.store)
fn build_simd_bench_wasm(out: u8[>..]&) {
    let hdr: u8[8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
    out.append(hdr[..]);

    let types: u8[7] = [1, 0x60, 1, 0x7F, 1, 0x7F, 0];
    append_sec(out, 1, types[0..6]);

    let funcs: u8[4] = [3, 0, 0, 0];
    append_sec(out, 3, funcs[..]);

    let mem: u8[4] = [1, 0x01, 1, 1];
    append_sec(out, 5, mem[..]);

    var exp: u8[>..] = [];
    exp.push(3);
    exp.push(10); exp.append("f32x4_axpy"); exp.push(0x00); exp.push(0);
    exp.push(9);  exp.append("i32x4_mix");  exp.push(0x00); exp.push(1);
    exp.push(12); exp.append("i32x4_shl_cd"); exp.push(0x00); exp.push(2);
    append_sec(out, 7, exp[..]);

    var code: u8[>..] = [];
    code.push(3);

    // f0: f32x4_axpy(iters): processes 256 vectors (4 KiB) per outer iter
    var b: u8[>..] = [];
    b.push(2); b.push(1); b.push(0x7F); b.push(2); b.push(0x7B); // local 1=off, 2=acc, 3=scale
    // scale = f32x4.splat(1.001f)
    let scale_bits: u8[4] = [0x8D, 0x20, 0x80, 0x3F];
    b.push(0x43); b.append(scale_bits[..]);
    push_fd(b, gosling::OP_SIMD_F32X4_SPLAT);
    b.push(0x21); b.push(3);
    b.push(0x03); b.push(0x40); // outer loop
    b.push(0x41); b.push(0); b.push(0x21); b.push(1); // off = 0
    b.push(0x03); b.push(0x40); // inner loop
    b.push(0x20); b.push(1); // store dst
    b.push(0x20); b.push(1); push_fd(b, gosling::OP_SIMD_V128_LOAD); b.push(4); b.push(0);
    b.push(0x20); b.push(3); push_fd(b, gosling::OP_SIMD_F32X4_MUL);
    b.push(0x20); b.push(2); push_fd(b, gosling::OP_SIMD_F32X4_ADD);
    b.push(0x22); b.push(2);
    push_fd(b, gosling::OP_SIMD_V128_STORE); b.push(4); b.push(0);
    b.push(0x20); b.push(1); b.push(0x41); b.push(16); b.push(0x6A); b.push(0x22); b.push(1);
    b.push(0x41); gosling::encode_i32_leb(4096, b); b.push(0x49); // lt_u 4096
    b.push(0x0D); b.push(0);
    b.push(0x0B);
    b.push(0x20); b.push(0); b.push(0x41); b.push(1); b.push(0x6B); b.push(0x22); b.push(0);
    b.push(0x0D); b.push(0);
    b.push(0x0B);
    b.push(0x20); b.push(2); push_fd(b, gosling::OP_SIMD_I32X4_EXTRACT); b.push(0);
    b.push(0x0B);
    push_body(code, b[..]);

    // f1: i32x4_mix(iters)
    b.clear();
    b.push(2); b.push(1); b.push(0x7F); b.push(2); b.push(0x7B);
    b.push(0x41); gosling::encode_i32_leb(1664525, b);
    push_fd(b, gosling::OP_SIMD_I32X4_SPLAT);
    b.push(0x21); b.push(3);
    b.push(0x03); b.push(0x40);
    b.push(0x41); b.push(0); b.push(0x21); b.push(1);
    b.push(0x03); b.push(0x40);
    b.push(0x20); b.push(1);
    b.push(0x20); b.push(1); push_fd(b, gosling::OP_SIMD_V128_LOAD); b.push(4); b.push(0);
    b.push(0x20); b.push(3); push_fd(b, gosling::OP_SIMD_I32X4_MUL);
    b.push(0x20); b.push(2); push_fd(b, gosling::OP_SIMD_I32X4_ADD);
    b.push(0x20); b.push(3); push_fd(b, gosling::OP_SIMD_V128_XOR);
    b.push(0x22); b.push(2);
    push_fd(b, gosling::OP_SIMD_V128_STORE); b.push(4); b.push(0);
    b.push(0x20); b.push(1); b.push(0x41); b.push(16); b.push(0x6A); b.push(0x22); b.push(1);
    b.push(0x41); gosling::encode_i32_leb(4096, b); b.push(0x49);
    b.push(0x0D); b.push(0);
    b.push(0x0B);
    b.push(0x20); b.push(0); b.push(0x41); b.push(1); b.push(0x6B); b.push(0x22); b.push(0);
    b.push(0x0D); b.push(0);
    b.push(0x0B);
    b.push(0x20); b.push(2); push_fd(b, gosling::OP_SIMD_I32X4_EXTRACT); b.push(0);
    b.push(0x0B);
    push_body(code, b[..]);

    // f2: i32x4_shl_cd(iters) (uses cold i32x4.shl)
    b.clear();
    b.push(2); b.push(1); b.push(0x7F); b.push(1); b.push(0x7B);
    b.push(0x03); b.push(0x40);
    b.push(0x41); b.push(0); b.push(0x21); b.push(1);
    b.push(0x03); b.push(0x40);
    b.push(0x20); b.push(1);
    b.push(0x20); b.push(1); push_fd(b, gosling::OP_SIMD_V128_LOAD); b.push(4); b.push(0);
    b.push(0x41); b.push(1); push_fd(b, gosling::OP_SIMD_I32X4_SHL);
    b.push(0x22); b.push(2);
    push_fd(b, gosling::OP_SIMD_V128_STORE); b.push(4); b.push(0);
    b.push(0x20); b.push(1); b.push(0x41); b.push(16); b.push(0x6A); b.push(0x22); b.push(1);
    b.push(0x41); gosling::encode_i32_leb(4096, b); b.push(0x49);
    b.push(0x0D); b.push(0);
    b.push(0x0B);
    b.push(0x20); b.push(0); b.push(0x41); b.push(1); b.push(0x6B); b.push(0x22); b.push(0);
    b.push(0x0D); b.push(0);
    b.push(0x0B);
    b.push(0x20); b.push(2); push_fd(b, gosling::OP_SIMD_I32X4_EXTRACT); b.push(0);
    b.push(0x0B);
    push_body(code, b[..]);

    append_sec(out, 10, code[..]);
}

fn measure_kernel(
    label: const u8[:],
    mod:   const gosling::Module&,
    jit:   const gosling::JitModule&,
    iters: i32,
) {
    let lim = gosling::SandboxLimits { max_memory_pages: 4, enable_fuel: false, .. };
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    let _ = gosling::instantiate(inst_i, mod, lim);
    let _ = gosling::instantiate(inst_j, mod, lim);
    let args: gosling::Val[1] = [gosling::val_i32(iters)];

    // Warm up
    let _, _ = gosling::call(inst_i, mod, label, args[..]);
    let _, _ = gosling::jit_call(inst_j, mod, jit, label, args[..]);

    let ti0 = clock_ns();
    let ri, tri = gosling::call(inst_i, mod, label, args[..]);
    let ti1 = clock_ns();
    let tj0 = clock_ns();
    let rj, trj = gosling::jit_call(inst_j, mod, jit, label, args[..]);
    let tj1 = clock_ns();

    let interp_us = ((ti1 - ti0) as u64) / 1000;
    let jit_us = ((tj1 - tj0) as u64) / 1000;
    let res_i = if ri.len > 0 { gosling::as_i32(ri[0]) } else { 0 };
    let res_j = if rj.len > 0 { gosling::as_i32(rj[0]) } else { 0 };
    print(
        label, ": interp=", interp_us, "us jit=", jit_us,
        "us trap_i=", gosling::trap_code_name(tri),
        " trap_j=", gosling::trap_code_name(trj),
        " parity=", (res_i == res_j), "\n",
    );
}

fn main() {
    var wasm: u8[>..] = [];
    build_simd_bench_wasm(wasm);
    var mod = gosling::Module { .. };
    let lim = gosling::SandboxLimits { max_memory_pages: 4, enable_fuel: false, .. };
    let err = gosling::parse_module(mod, wasm[..], lim);
    guard err == gosling::WasmError.Ok else {
        print("parse failed: ", gosling::wasm_error_name(err), "\n");
        return;
    }
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    guard gosling::jit_compile_module(jit, mod) else {
        print("jit compile failed\n");
        return;
    }
    measure_kernel("f32x4_axpy", mod, jit, 200);
    measure_kernel("i32x4_mix", mod, jit, 200);
    measure_kernel("i32x4_shl_cd", mod, jit, 200);
}
