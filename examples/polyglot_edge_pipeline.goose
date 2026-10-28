// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Polyglot Self-Hosted Edge Pipeline Demonstration:
// 1. Compiles Goose networking, SIMD DPI, and cryptographic source code directly to a W3C .wasm binary in memory.
// 2. Instantiates and runs the module in the Gosling Wasm VM with L4 Host Socket I/O and 128-bit SIMD inspection.
// 3. Extracts the hot-path MAC function bytecode, JIT-compiles it to native x86_64 machine code,
//    and executes it directly on the hardware CPU, verifying bit-exact parity with the Wasm VM.
import std;
import core from "..";
import gosling from "..";

fn format_hex_slice(src: const u8[:], count: i64, out: u8[..64]&) {
    out.clear();
    let hex = "0123456789ABCDEF";
    let limit = if count < src.len { count } else { src.len };
    for i in limit {
        let b = src[i];
        out.push(hex[(b >> 4) & 0x0F]);
        out.push(hex[b & 0x0F]);
        if i + 1 < limit {
            out.push(' ');
        }
    }
}

fn main() {
    print("========================================================================");
    print("  GOSLING POLYGLOT EDGE PIPELINE: GOOSE -> WASM + SIMD + L4 + x86_64 JIT");
    print("========================================================================\n");

    // ------------------------------------------------------------------------
    // Stage 1: On-the-fly Self-Hosted Compilation (Goose Source -> Wasm Binary)
    // ------------------------------------------------------------------------
    print("[Stage 1] Compiling Goose Edge Firewall & Crypto Source to Wasm...");

    let edge_source = """
        extern fn tcp_listen(port: i32) -> i64 = "wing_tcp_listen";
        extern fn tcp_connect(port: i32) -> i64 = "wing_tcp_connect";
        extern fn tcp_accept(lis: i64) -> i64 = "wing_tcp_accept";
        extern fn tcp_send(fd: i64, ptr: i32, len: i32) -> i32 = "wing_tcp_send";
        extern fn tcp_recv(fd: i64, ptr: i32, len: i32) -> i32 = "wing_tcp_recv";
        extern fn tcp_close(fd: i64) = "wing_tcp_close";

        var g_frames_inspected: i64 = 0;

        enum SecurityVerdict {
            AllowStream,
            BlockMalicious,
            ThrottleRate,
        }

        struct EdgeFrame {
            stream_id: i32,
            slash_mask: i32,
            verdict_code: i32,
            bytes_transferred: i32,
        }

        export fn execute_edge_dpi_pipeline() -> i64 {
            let lis = tcp_listen(9443);
            let cli = tcp_connect(9443);
            let srv = tcp_accept(lis);

            defer {
                tcp_close(cli);
                tcp_close(srv);
                tcp_close(lis);
            }

            // Client transmits 16-byte wire request over virtual L4 socket
            let wire_req = "GET /pq/h3 HTTP!";
            let sent = tcp_send(cli, wire_req, 16);
            guard sent == 16 else { return -10; }

            // Server receives 16 bytes into linear memory at address 4096
            let rx_addr: i32 = 4096;
            let rcvd = tcp_recv(srv, rx_addr, 16);
            guard rcvd == 16 else { return -20; }

            // 128-bit Wasm SIMD Deep-Packet Inspection (0xFD prefix):
            // Load all 16 bytes in 1 instruction and locate all '/' (ASCII 47) characters
            let packet_vec: v128 = simd_v128_load(rx_addr);
            let slash_Filter: v128 = simd_i8x16_splat(47);
            let eq_lanes: v128 = simd_i8x16_eq(packet_vec, slash_Filter);
            let slash_bitmask: i32 = simd_i8x16_bitmask(eq_lanes);

            // In "GET /pq/h3 HTTP!", '/' is at index 4 (bit 4 = 16) and index 7 (bit 7 = 128) -> mask = 144
            let verdict = if slash_bitmask == 144 {
                SecurityVerdict.AllowStream
            } else {
                SecurityVerdict.BlockMalicious
            };

            let status_code = match verdict {
                AllowStream => 200,
                BlockMalicious => 403,
                _ => 429,
            };

            var frame = EdgeFrame {
                stream_id: 101,
                slash_mask: slash_bitmask,
                verdict_code: status_code,
                bytes_transferred: rcvd,
            };

            // Server sends verified response back to client
            let wire_resp = "H3-200-SIMD-OK!";
            let resp_sent = tcp_send(srv, wire_resp, 15);
            let cli_rx_addr: i32 = 4200;
            let cli_rcvd = tcp_recv(cli, cli_rx_addr, 15);

            frame.bytes_transferred += cli_rcvd;
            g_frames_inspected += 1;

            // Pack results into 64-bit telemetry word:
            // (verdict_code * 1000000) + (slash_mask * 1000) + bytes_transferred + g_frames_inspected
            return ((frame.verdict_code as i64) * 1000000) +
                   ((frame.slash_mask as i64) * 1000) +
                   (frame.bytes_transferred as i64) +
                   g_frames_inspected;
        }

        export fn compute_stream_mac(nonce: i64, payload_tag: i64) -> i64 {
            let mixed = (nonce ^ payload_tag) * 0x517CC1B727220A95;
            let rotated = (mixed << 13) | (mixed >> 51);
            return (rotated ^ 0x2545F4914F6CDD1D) + (nonce * 31);
        }
    """;

    let t0 = core::monotonic_now().nanos / 1000;
    let wasm_bytes, ok_comp = gosling::compile_goose_to_wasm(edge_source);
    let t1 = core::monotonic_now().nanos / 1000;

    guard ok_comp else {
        print("FATAL: Compilation failed!");
        return;
    }

    var hex_buf: u8[..64] = [];
    format_hex_slice(wasm_bytes[..], 8, hex_buf);
    print("  Compilation Status:  SUCCESS (Zero external dependencies)");
    print("  Compile Time:        ", t1 - t0, " us");
    print("  Wasm Binary Size:    ", wasm_bytes.len, " bytes");
    print("  Wasm Header Magic:   ", hex_buf[..], "\n");

    // ------------------------------------------------------------------------
    // Stage 2: W3C WebAssembly Module Parsing & Section Introspection
    // ------------------------------------------------------------------------
    print("[Stage 2] Validating W3C WebAssembly Binary Sections...");
    let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
    guard parse_err == gosling::WasmError.Ok else {
        print("FATAL: Module validation failed!");
        return;
    }
    print("  Function Types:      ", mod.types.len);
    print("  Host Socket Imports: ", mod.import_func_count, " (env.wing_tcp_*)");
    print("  Internal Functions:  ", mod.funcs.len);
    print("  Linear Memory Pages: ", mod.memories[0].limits.min, " (64 KiB initial, 1 MiB max)");
    print("  Global Variables:    ", mod.globals.len);
    print("  Exported Symbols:    ", mod.exports.len);
    print("  Active Data Segs:    ", mod.data_segments.len, "\n");

    // ------------------------------------------------------------------------
    // Stage 3: Executing L4 Socket + 128-bit SIMD Pipeline in Wasm VM
    // ------------------------------------------------------------------------
    print("[Stage 3] Executing L4 Socket & 128-bit SIMD DPI inside Gosling VM...");
    let exp_dpi, found_dpi = gosling::find_export(mod, "execute_edge_dpi_pipeline");
    guard found_dpi else { return; }

    var vm = gosling::new_vm(mod);
    let t_vm0 = core::monotonic_now().nanos / 1000;
    let trap = gosling::execute_function(vm, exp_dpi.index);
    let t_vm1 = core::monotonic_now().nanos / 1000;

    guard trap == gosling::TrapCode.None else {
        print("FATAL: VM trapped: ", gosling::trap_code_name(trap));
        return;
    }

    let dpi_res_val, _ = gosling::pop(vm.vs);
    let telemetry = gosling::as_i64(dpi_res_val);
    // Expected: 200 * 1_000_000 + 144 * 1000 + 31 + 1 = 200_144_032
    print("  VM Execution Time:   ", t_vm1 - t_vm0, " us");
    print("  Telemetry Word:      ", telemetry);
    print("    -> HTTP Status:    ", telemetry / 1000000, " OK");
    print("    -> SIMD '/' Mask:  ", (telemetry / 1000) % 1000, " (bits 4 & 7 matched in 1 SIMD op)");
    print("    -> Socket Bytes:   ", (telemetry % 1000) - 1, " bytes (16 TX + 15 RX)");
    print("    -> Global Counter: ", gosling::as_i64(vm.globals[0]), " frame(s) inspected\n");

    // ------------------------------------------------------------------------
    // Stage 4: Single-Pass Wasm -> Native x86_64 JIT Compilation & Execution
    // ------------------------------------------------------------------------
    print("[Stage 4] Extracting Hot-Path Wasm Bytecode -> Native x86_64 CPU JIT...");
    let exp_mac, found_mac = gosling::find_export(mod, "compute_stream_mac");
    guard found_mac else { return; }

    let internal_mac_idx = (exp_mac.index - mod.import_func_count) as! i64;
    let wasm_mac_code = mod.funcs[internal_mac_idx].code;

    // 4a. Execute in Wasm Interpreter
    let _ = gosling::push(vm.vs, gosling::val_i64(0x1337CAFE));
    let _ = gosling::push(vm.vs, gosling::val_i64(0xDEAD10CC));
    let _ = gosling::execute_function(vm, exp_mac.index);
    let vm_mac_val, _ = gosling::pop(vm.vs);
    let vm_mac = gosling::as_i64(vm_mac_val);

    // 4b. Compile Wasm bytecode to native x86_64 machine code
    let t_jit0 = core::monotonic_now().nanos / 1000;
    let x64_buf, ok_jit = gosling::compile_wasm_to_x64(wasm_mac_code, 2, 3, true);
    let t_jit1 = core::monotonic_now().nanos / 1000;
    guard ok_jit else { return; }

    format_hex_slice(x64_buf.bytes[..], 16, hex_buf);
    print("  Wasm Bytecode Len:   ", wasm_mac_code.len, " bytes");
    print("  x86_64 Machine Code: ", x64_buf.bytes.len, " bytes (compiled in ", t_jit1 - t_jit0, " us)");
    print("  x86_64 Hex Prefix:   ", hex_buf[..], " ...");

    // 4c. Execute directly on hardware CPU via VirtualAlloc (PAGE_EXECUTE_READWRITE)
    let t_cpu0 = core::monotonic_now().nanos / 1000;
    let cpu_mac = gosling::native_jit_exec(x64_buf.bytes[..], 0x1337CAFE, 0xDEAD10CC);
    let t_cpu1 = core::monotonic_now().nanos / 1000;

    print("  Wasm VM MAC Result:  ", vm_mac);
    print("  Native x86_64 CPU:   ", cpu_mac, " (executed in ", t_cpu1 - t_cpu0, " us)");
    print("  Bit-Exact Parity:    ", vm_mac == cpu_mac, "\n");

    assert(telemetry == 200144032);
    assert(vm_mac == cpu_mac);

    print("========================================================================");
    print("  ALL 4 STAGES VERIFIED: SELF-HOSTED WASM + SIMD + SOCKETS + x86_64 JIT");
    print("========================================================================");
}
