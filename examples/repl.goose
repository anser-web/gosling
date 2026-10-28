// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// examples/repl.goose - Standalone Interactive & Batch Hardware Gate REPL.
// Powered by Gosling's in-memory Wasm compiler, 128-bit SIMD VM, and x86_64 JIT engine.
import std;
import os;
import core from "..";
import gosling from "..";

extern fn sys_exit(code: i32) = "exit";

fn print_usage() {
    print("Usage: gosling-repl [options] [script.repl]");
    print("");
    print("Gosling Zero-Allocation Interactive & Batch Gate Analysis Console.");
    print("");
    print("Modes:");
    print("  (no args)                        Start interactive REPL terminal");
    print("  <script.repl>                    Execute batch verification script file");
    print("  --gate <file.goose> [max] [cov]  Execute hardware gate audit on target file");
    print("  -e <command/expression>          Evaluate a single expression or meta-command");
    print("  -h, --help                       Show this help text");
}

fn main() {
    let cli_args = args();
    var s = gosling::new_repl_session();

    if cli_args.len <= 1 {
        gosling::run_repl(s);
        return;
    }

    let first_arg = cli_args[1];
    if first_arg == "-h" || first_arg == "--help" {
        print_usage();
        return;
    }

    if first_arg == "-e" {
        if cli_args.len < 3 {
            print("Error: -e requires a command string");
            sys_exit(1);
        }
        var cmd: u8[>..] = [];
        for i: i64 in 2..cli_args.len {
            for b in cli_args[i] { cmd.push(b); }
            if i + 1 < cli_args.len { cmd.push(' '); }
        }
        var out_log: u8[>..] = [];
        let ok = gosling::run_repl_script(s, cmd[..], out_log);
        if out_log.len > 0 { write_stdout(out_log); }
        if !ok { sys_exit(1); }
        return;
    }

    if first_arg == "--gate" {
        if cli_args.len < 3 {
            print("Error: --gate requires a target .goose file");
            sys_exit(1);
        }
        let target_file = cli_args[2];
        var max_gcrap: const u8[:] = "25";
        var cov_val: const u8[:] = "0.85";
        if cli_args.len >= 4 { max_gcrap = cli_args[3]; }
        if cli_args.len >= 5 { cov_val = cli_args[4]; }

        var script: u8[>..] = [];
        script.append(":load ");
        script.append(target_file);
        script.push('\n');
        script.append(":crap\n");
        script.append(":gate ");
        script.append(max_gcrap);
        script.push(' ');
        script.append(cov_val);
        script.push('\n');

        var out_log: u8[>..] = [];
        let ok = gosling::run_repl_script(s, script[..], out_log);
        if out_log.len > 0 { write_stdout(out_log); }
        if !ok { sys_exit(1); }
        return;
    }

    // Default positional arg: path to .repl script file
    var out_log: u8[>..] = [];
    let ok = gosling::run_repl_script_file(s, first_arg, out_log);
    if out_log.len > 0 { write_stdout(out_log); }
    if !ok { sys_exit(1); }
}
