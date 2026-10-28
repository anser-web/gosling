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

fn main() {
    var runner = core::new_runner("Gosling Interactive REPL Verification Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. Basic Expression Evaluation", test_repl_arithmetic_and_precedence);
    core::run_case(runner, "2. Variable Persistence & Replay", test_repl_variable_persistence_and_mutation);
    core::run_case(runner, "3. Persistent Function Definitions", test_repl_function_definitions);
    core::run_case(runner, "4. Interactive L4 Sockets & SIMD Linear Memory", test_repl_l4_networking_and_simd_memory);
    core::run_case(runner, "5. REPL Meta-Commands", test_repl_meta_commands);
    let ok = core::finish(runner);
    assert(ok);
}
