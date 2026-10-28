// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// tests/repl_test.goose - In-memory Goose REPL evaluation and session persistence suite
import std;
import core from "..";
import gosling from "..";

fn test_repl_arithmetic_and_precedence(t: core::T&) {
    t.run("Binary arithmetic and operator precedence") { sub =>
        var s = gosling::new_repl_session();

        let r1 = gosling::repl_eval_line(s, "10 + 20 * 3");
        sub.assert_true(r1.outcome == gosling::ReplOutcome.Value, "r1 outcome is Value");
        sub.assert_eq(r1.int_val, 70, "10 + 20 * 3 == 70");

        let r2 = gosling::repl_eval_line(s, "(10 + 20) * 3");
        sub.assert_true(r2.outcome == gosling::ReplOutcome.Value, "r2 outcome is Value");
        sub.assert_eq(r2.int_val, 90, "(10 + 20) * 3 == 90");

        let r3 = gosling::repl_eval_line(s, "100 - 55");
        sub.assert_eq(r3.int_val, 45, "100 - 55 == 45");

        let r4 = gosling::repl_eval_line(s, "256 >> 4");
        sub.assert_eq(r4.int_val, 16, "256 >> 4 == 16");
    };
}

fn test_repl_variable_persistence_and_mutation(t: core::T&) {
    t.run("Variable definition and session persistence") { sub =>
        var s = gosling::new_repl_session();

        let r1 = gosling::repl_eval_line(s, "let a = 15;");
        sub.assert_true(r1.outcome == gosling::ReplOutcome.VarDefined, "r1 defined var a");
        sub.assert_eq(r1.int_val, 15, "a initialized to 15");

        let r2 = gosling::repl_eval_line(s, "let b = 25;");
        sub.assert_eq(r2.int_val, 25, "b initialized to 25");

        let r3 = gosling::repl_eval_line(s, "a + b");
        sub.assert_true(r3.outcome == gosling::ReplOutcome.Value, "r3 evaluated expression with session vars");
        sub.assert_eq(r3.int_val, 40, "a + b == 40");

        // Mutate session variable
        let r4 = gosling::repl_eval_line(s, "a += 10;");
        sub.assert_true(r4.outcome == gosling::ReplOutcome.Void, "r4 statement outcome is Void");

        let r5 = gosling::repl_eval_line(s, "a * 2");
        sub.assert_eq(r5.int_val, 50, "mutated a is 25, a * 2 == 50");
    };
}

fn test_repl_function_definitions(t: core::T&) {
    t.run("Top-level function declarations and recursion") { sub =>
        var s = gosling::new_repl_session();

        let r_fn = gosling::repl_eval_line(s, "fn cube(x: i64) -> i64 { return x * x * x; }");
        sub.assert_true(r_fn.outcome == gosling::ReplOutcome.DeclarationAdded, "fn cube declaration accepted");

        let r_call = gosling::repl_eval_line(s, "cube(5)");
        sub.assert_true(r_call.outcome == gosling::ReplOutcome.Value, "cube(5) returns Value");
        sub.assert_eq(r_call.int_val, 125, "cube(5) == 125");

        let r_rec = gosling::repl_eval_line(s, "fn sum_to(n: i64) -> i64 { if n <= 0 { return 0; } return n + sum_to(n - 1); }");
        sub.assert_true(r_rec.outcome == gosling::ReplOutcome.DeclarationAdded, "fn sum_to declaration accepted");

        let r_call2 = gosling::repl_eval_line(s, "sum_to(10)");
        sub.assert_eq(r_call2.int_val, 55, "sum_to(10) == 55");

        // Hot Reload / Function Redefinition Invariant
        let r_init = gosling::repl_eval_line(s, "fn compute(x: i64) -> i64 { return x * 2; }");
        sub.assert_true(r_init.outcome == gosling::ReplOutcome.DeclarationAdded, "fn compute initial definition");
        let r_c1 = gosling::repl_eval_line(s, "compute(10)");
        sub.assert_eq(r_c1.int_val, 20, "compute(10) == 20 under initial definition");

        // Redefine compute in-place without restarting session
        let r_redef = gosling::repl_eval_line(s, "fn compute(x: i64) -> i64 { return x * 10; }");
        sub.assert_true(r_redef.outcome == gosling::ReplOutcome.DeclarationAdded, "redefinition accepted");
        sub.assert_eq(r_redef.msg[..], "Redefined 'compute'", "REPL reports Redefined 'compute'");

        let r_c2 = gosling::repl_eval_line(s, "compute(10)");
        sub.assert_eq(r_c2.int_val, 100, "compute(10) == 100 under hot-reloaded definition");
    };

    t.run("Universal Function Call Syntax (UFCS) in REPL: val.method(...)") { sub =>
        var s = gosling::new_repl_session();

        let _ = gosling::repl_eval_line(s, "fn double(x: i64) -> i64 { return x * 2; }");
        let _ = gosling::repl_eval_line(s, "fn add_bias(x: i64, b: i64) -> i64 { return x + b; }");

        // UFCS method call without extra args: 10.double()
        let r1 = gosling::repl_eval_line(s, "10.double()");
        sub.assert_true(r1.outcome == gosling::ReplOutcome.Value, "10.double() evaluates as value");
        sub.assert_eq(r1.int_val, 20, "10.double() == 20");

        // Chained UFCS: 10.double().double()
        let r2 = gosling::repl_eval_line(s, "10.double().double()");
        sub.assert_eq(r2.int_val, 40, "10.double().double() == 40");

        // UFCS with second argument: 15.add_bias(27)
        let r3 = gosling::repl_eval_line(s, "15.add_bias(27)");
        sub.assert_eq(r3.int_val, 42, "15.add_bias(27) == 42");
    };
}

fn test_repl_l4_networking_and_simd_memory(t: core::T&) {
    t.run("Interactive L4 sockets and 128-bit SIMD in linear memory") { sub =>
        var s = gosling::new_repl_session();

        // 1. Open virtual listener on port 8443
        let r_lis = gosling::repl_eval_line(s, "let lis = tcp_listen(8443);");
        sub.assert_eq(r_lis.int_val, 1, "lis fd == 1");

        // 2. Client connects to 8443
        let r_cli = gosling::repl_eval_line(s, "let cli = tcp_connect(8443);");
        sub.assert_eq(r_cli.int_val, 2, "cli fd == 2");

        // 3. Server accepts connection
        let r_srv = gosling::repl_eval_line(s, "let srv = tcp_accept(lis);");
        sub.assert_eq(r_srv.int_val, 3, "srv fd == 3");

        // 4. Client transmits 8-byte wire frame "WING-99!"
        let r_send = gosling::repl_eval_line(s, "tcp_send(cli, \"WING-99!\", 8)");
        sub.assert_eq(r_send.int_val, 8, "tcp_send sent 8 bytes");

        // 5. Server receives into persistent linear memory at address 4096
        let r_recv = gosling::repl_eval_line(s, "tcp_recv(srv, 4096, 8)");
        sub.assert_eq(r_recv.int_val, 8, "tcp_recv received 8 bytes into addr 4096");

        // 6. In a subsequent turn, inspect persistent memory at 4096 using 128-bit SIMD:
        // Locate '-' (ASCII 45) in "WING-99!" (at index 4 -> bitmask bit 4 = 16)
        let r_simd = gosling::repl_eval_line(s, "simd_i8x16_bitmask(simd_i8x16_eq(simd_v128_load(4096), simd_i8x16_splat(45)))");
        sub.assert_eq(r_simd.int_val, 16, "SIMD found '-' at index 4 (bitmask 16)");

        // 7. Cleanup sockets
        let r_close = gosling::repl_eval_line(s, "tcp_close(cli)");
        sub.assert_true(r_close.outcome == gosling::ReplOutcome.Void, "tcp_close executed");
    };
}

fn test_repl_meta_commands(t: core::T&) {
    t.run("Meta commands :help, :vars, :wasm, :jit, :reset") { sub =>
        var s = gosling::new_repl_session();

        let r_help = gosling::repl_eval_line(s, ":help");
        sub.assert_true(r_help.outcome == gosling::ReplOutcome.CommandResult, ":help returned CommandResult");

        let _ = gosling::repl_eval_line(s, "let score = 999;");
        let r_vars = gosling::repl_eval_line(s, ":vars");
        sub.assert_true(r_vars.outcome == gosling::ReplOutcome.CommandResult, ":vars returned CommandResult");

        let r_wasm = gosling::repl_eval_line(s, ":wasm 42 * 2");
        sub.assert_true(r_wasm.outcome == gosling::ReplOutcome.CommandResult, ":wasm returned CommandResult");
        sub.assert_true(core::contains(r_wasm.msg[..], "const"), ":wasm contains const mnemonic");

        let r_jit = gosling::repl_eval_line(s, ":jit 100 + 200");
        sub.assert_true(r_jit.outcome == gosling::ReplOutcome.CommandResult, ":jit returned CommandResult");
        sub.assert_eq(r_jit.int_val, 300, ":jit executed 100 + 200 on CPU -> 300");

        // JIT with comparisons & division on native CPU
        let r_jit_cmp = gosling::repl_eval_line(s, ":jit 50 > 25");
        sub.assert_eq(r_jit_cmp.int_val, 1, ":jit 50 > 25 on CPU -> 1");

        let r_jit_div = gosling::repl_eval_line(s, ":jit 100 / 4");
        sub.assert_eq(r_jit_div.int_val, 25, ":jit 100 / 4 on CPU -> 25");

        // JIT direct function call with parameters
        let _ = gosling::repl_eval_line(s, "fn multiply(a: i64, b: i64) -> i64 { return a * b; }");
        let r_jit_fn = gosling::repl_eval_line(s, ":jit multiply(6, 7)");
        sub.assert_true(r_jit_fn.outcome == gosling::ReplOutcome.CommandResult, ":jit multiply(6, 7) succeeded");
        sub.assert_eq(r_jit_fn.int_val, 42, ":jit multiply(6, 7) returned 42 from native CPU");

        // Memory inspection command :mem
        let _ = gosling::repl_eval_line(s, "store_u32(2048, 123456)");
        let r_mem = gosling::repl_eval_line(s, ":mem 2048 32");
        sub.assert_true(r_mem.outcome == gosling::ReplOutcome.CommandResult, ":mem returned CommandResult");
        sub.assert_true(r_mem.msg.len > 0, ":mem returned non-empty hexdump");

        let r_reset = gosling::repl_eval_line(s, ":reset");
        sub.assert_true(r_reset.outcome == gosling::ReplOutcome.CommandResult, ":reset succeeded");
        sub.assert_eq(s.vars.len, 0, "session vars cleared after reset");
    };
}

fn test_repl_project_file_loading_and_decls(t: core::T&) {
    t.run("Project file loading (:load), symbol listing (:decls), undefining (:undef)") { sub =>
        var s = gosling::new_repl_session();

        // Typed variable declaration: let port: i64 = 8443;
        let r_typed = gosling::repl_eval_line(s, "let port: i64 = 8443;");
        sub.assert_true(r_typed.outcome == gosling::ReplOutcome.VarDefined, "typed var defined");
        sub.assert_eq(r_typed.int_val, 8443, "port is 8443");
        sub.assert_eq(r_typed.msg[..], "port", "variable name is port without type suffix");

        // Load project declarations from fixture file
        let r_load = gosling::repl_eval_line(s, ":load tests/sample_decl.goose");
        sub.assert_true(r_load.outcome == gosling::ReplOutcome.CommandResult, ":load returned CommandResult");
        sub.assert_true(core::contains(r_load.msg[..], "Loaded 'tests/sample_decl.goose'"), ":load message confirms file");

        // Evaluate functions loaded from file
        let r_algo = gosling::repl_eval_line(s, "sample_algo(15)");
        sub.assert_true(r_algo.outcome == gosling::ReplOutcome.Value, "sample_algo evaluated");
        sub.assert_eq(r_algo.int_val, 30, "sample_algo(15) == 30");

        let r_guard = gosling::repl_eval_line(s, "sample_edge_guard(10, 100)");
        sub.assert_true(r_guard.outcome == gosling::ReplOutcome.Value, "sample_edge_guard evaluated");
        // (10 ^ 100) * 31 + 7 = 110 * 31 + 7 = 3417
        sub.assert_eq(r_guard.int_val, 3417, "sample_edge_guard(10, 100) == 3417");

        // List active declarations
        let r_decls = gosling::repl_eval_line(s, ":decls");
        sub.assert_true(r_decls.outcome == gosling::ReplOutcome.CommandResult, ":decls returned CommandResult");
        sub.assert_true(core::contains(r_decls.msg[..], "sample_algo"), ":decls contains sample_algo");
        sub.assert_true(core::contains(r_decls.msg[..], "sample_edge_guard"), ":decls contains sample_edge_guard");

        // Undefine sample_algo
        let r_undef = gosling::repl_eval_line(s, ":undef sample_algo");
        sub.assert_true(r_undef.outcome == gosling::ReplOutcome.CommandResult, ":undef succeeded");
        sub.assert_true(core::contains(r_undef.msg[..], "Undefined 'sample_algo'"), ":undef confirms removal");

        // Calling removed function should now fail with CompileError
        let r_gone = gosling::repl_eval_line(s, "sample_algo(10)");
        sub.assert_true(r_gone.outcome == gosling::ReplOutcome.CompileError, "undefined function call fails");
    };
}

fn test_repl_crap_safety_and_complexity(t: core::T&) {
    t.run("Static risk analysis (:crap) conforming to goose-crap model") { sub =>
        var s = gosling::new_repl_session();

        let _ = gosling::repl_eval_line(s, "fn evaluate_risk_flow(x: i64) -> i64 { if x > 10 { if x > 20 { return x * 3; } return x * 2; } return x; }");

        // Audit single function
        let r_crap_fn = gosling::repl_eval_line(s, ":crap evaluate_risk_flow");
        sub.assert_true(r_crap_fn.outcome == gosling::ReplOutcome.CommandResult, ":crap returned CommandResult");
        sub.assert_true(core::contains(r_crap_fn.msg[..], "evaluate_risk_flow"), "table lists evaluate_risk_flow");
        sub.assert_true(core::contains(r_crap_fn.msg[..], "G-CRAP"), "table has G-CRAP column");

        // Audit with simulated branch coverage (85%)
        let r_crap_cov = gosling::repl_eval_line(s, ":crap evaluate_risk_flow 0.85");
        sub.assert_true(r_crap_cov.outcome == gosling::ReplOutcome.CommandResult, ":crap with cov returned CommandResult");
        sub.assert_true(core::contains(r_crap_cov.msg[..], "85%"), "table indicates 85% simulated branch cov");
    };
}

fn test_repl_wire_packet_injection_and_simd(t: core::T&) {
    t.run("Network packet injection (:pkt) and 128-bit SIMD lane inspection (:simd)") { sub =>
        var s = gosling::new_repl_session();

        // Inject ASCII wire frame at address 4096 (Wing DPI scenario)
        let r_pkt_str = gosling::repl_eval_line(s, ":pkt 4096 \"GET /pq/h3 HTTP!\"");
        sub.assert_true(r_pkt_str.outcome == gosling::ReplOutcome.CommandResult, ":pkt string returned CommandResult");
        sub.assert_true(core::contains(r_pkt_str.msg[..], "Injected 16 bytes"), ":pkt confirms 16 bytes");

        // Inspect 128-bit SIMD window for target byte 47 ('/')
        let r_simd = gosling::repl_eval_line(s, ":simd 4096 47");
        sub.assert_true(r_simd.outcome == gosling::ReplOutcome.CommandResult, ":simd returned CommandResult");
        // In "GET /pq/h3 HTTP!", '/' is at index 4 and index 7 -> bitmask 144
        sub.assert_true(core::contains(r_simd.msg[..], "144"), "SIMD bitmask found 144");
        sub.assert_true(core::contains(r_simd.msg[..], "2 lane match(es)"), "SIMD reports 2 matches");

        // Inject raw hex frame at address 4200 (HTTP/2 9-byte frame header)
        let r_pkt_hex = gosling::repl_eval_line(s, ":pkt 4200 000018010500000065");
        sub.assert_true(r_pkt_hex.outcome == gosling::ReplOutcome.CommandResult, ":pkt hex returned CommandResult");
        sub.assert_true(core::contains(r_pkt_hex.msg[..], "Injected 9 bytes"), ":pkt confirms 9 bytes");

        // Inspect memory at 4096
        let r_mem = gosling::repl_eval_line(s, ":mem 4096 16");
        sub.assert_true(core::contains(r_mem.msg[..], "GET /pq/h3 HTTP!"), ":mem confirms injected ASCII frame");
    };
}

fn test_repl_wasm_disassembly_and_microbench(t: core::T&) {
    t.run("Wasm bytecode disassembly (:wasm) and VM vs JIT benchmarking (:bench)") { sub =>
        var s = gosling::new_repl_session();

        let _ = gosling::repl_eval_line(s, "fn cube_test(x: i64) -> i64 { return x * x * x; }");

        // Disassemble named function
        let r_wasm_fn = gosling::repl_eval_line(s, ":wasm cube_test");
        sub.assert_true(r_wasm_fn.outcome == gosling::ReplOutcome.CommandResult, ":wasm cube_test succeeded");
        sub.assert_true(core::contains(r_wasm_fn.msg[..], "local.get"), ":wasm shows local.get instruction");
        sub.assert_true(core::contains(r_wasm_fn.msg[..], "i64.mul"), ":wasm shows i64.mul instruction");

        // Execute JIT with verification
        let r_jit = gosling::repl_eval_line(s, ":jit cube_test(5)");
        sub.assert_true(r_jit.outcome == gosling::ReplOutcome.CommandResult, ":jit cube_test(5) succeeded");
        sub.assert_eq(r_jit.int_val, 125, "cube_test(5) == 125");
        sub.assert_true(core::contains(r_jit.msg[..], "BIT-EXACT MATCH"), "JIT reports BIT-EXACT MATCH with VM");

        // Run microbenchmark
        let r_bench = gosling::repl_eval_line(s, ":bench cube_test(5) 1000");
        sub.assert_true(r_bench.outcome == gosling::ReplOutcome.CommandResult, ":bench succeeded");
        sub.assert_true(core::contains(r_bench.msg[..], "Microbenchmark"), ":bench output header");
        sub.assert_true(core::contains(r_bench.msg[..], "Wasm VM:"), ":bench reports Wasm VM time");
        sub.assert_true(core::contains(r_bench.msg[..], "x86_64 JIT:"), ":bench reports JIT time");
        sub.assert_true(core::contains(r_bench.msg[..], "BIT-EXACT MATCH"), ":bench verifies parity");
    };
}

fn test_repl_gate_assertions_and_batch_scripts(t: core::T&) {
    t.run("Hardware Gate (:gate), Assertions (:assert), and Batch Script Runner") { sub =>
        var s = gosling::new_repl_session();

        // 1. Successful assertion
        let r_ass_ok = gosling::repl_eval_line(s, ":assert 40 + 2 == 42");
        sub.assert_true(r_ass_ok.outcome == gosling::ReplOutcome.CommandResult, ":assert equality returned CommandResult");
        sub.assert_true(core::contains(r_ass_ok.msg[..], "ASSERTION PASSED"), ":assert message confirms pass");

        // 2. Failing assertion returns CompileError (to trip exit 1 in CI)
        let r_ass_fail = gosling::repl_eval_line(s, ":assert 10 * 10 == 99");
        sub.assert_true(r_ass_fail.outcome == gosling::ReplOutcome.CompileError, ":assert mismatch returns CompileError");
        sub.assert_true(core::contains(r_ass_fail.msg[..], "ASSERTION FAILED"), ":assert message details failure");

        // 3. Load clean fixture and test :gate
        let _ = gosling::repl_eval_line(s, ":load tests/sample_decl.goose");
        let r_gate_ok = gosling::repl_eval_line(s, ":gate 30 0.85");
        sub.assert_true(r_gate_ok.outcome == gosling::ReplOutcome.CommandResult, ":gate passes for clean functions");
        sub.assert_true(core::contains(r_gate_ok.msg[..], "GATE PASSED"), ":gate message confirms pass");

        // 4. Overly strict gate thresholds reject with CompileError
        let r_gate_fail = gosling::repl_eval_line(s, ":gate 0 0.0");
        sub.assert_true(r_gate_fail.outcome == gosling::ReplOutcome.CompileError, ":gate rejects with CompileError");
        sub.assert_true(core::contains(r_gate_fail.msg[..], "GATE REJECTED"), ":gate message confirms rejection");

        // 5. Batch script runner with comments and assertions
        var script_session = gosling::new_repl_session();
        var out_log: u8[>..] = [];
        let script = "# Automated Gate Script\nlet base = 100;\nlet step = 25;\n:assert base + step == 125\n";
        let ok_batch = gosling::run_repl_script(script_session, script, out_log);
        sub.assert_true(ok_batch, "batch script executed cleanly");
        sub.assert_true(core::contains(out_log[..], "ASSERTION PASSED"), "batch output contains assertion pass");

        // 6. Batch script aborts on first failure
        var fail_log: u8[>..] = [];
        let bad_script = "let x = 10;\n:assert x == 999\nlet y = 20;\n";
        let ok_bad = gosling::run_repl_script(script_session, bad_script, fail_log);
        sub.assert_true(!ok_bad, "batch script returned false on assertion failure");
    };
}

fn main() {
    var runner = core::new_runner("Gosling Interactive REPL Verification Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. Basic Expression Evaluation", test_repl_arithmetic_and_precedence);
    core::run_case(runner, "2. Variable Persistence & Replay", test_repl_variable_persistence_and_mutation);
    core::run_case(runner, "3. Persistent Function Definitions", test_repl_function_definitions);
    core::run_case(runner, "4. Interactive L4 Sockets & SIMD Linear Memory", test_repl_l4_networking_and_simd_memory);
    core::run_case(runner, "5. REPL Meta-Commands", test_repl_meta_commands);
    core::run_case(runner, "6. Project File Loading & Decl Management", test_repl_project_file_loading_and_decls);
    core::run_case(runner, "7. G-CRAP Complexity & Risk Audit", test_repl_crap_safety_and_complexity);
    core::run_case(runner, "8. Wire Packet Injection & 128-bit SIMD", test_repl_wire_packet_injection_and_simd);
    core::run_case(runner, "9. Wasm Disassembly & VM vs JIT Benchmarking", test_repl_wasm_disassembly_and_microbench);
    core::run_case(runner, "10. Hardware Gate & Batch Scripts", test_repl_gate_assertions_and_batch_scripts);
    let ok = core::finish(runner);
    assert(ok);
}
