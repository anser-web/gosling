// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Standalone CLI runner and module inspector for gosling.
// Supports `inspect <file.wasm>` and `run <file.wasm> [--jit] [--fuel N] [--export name] [-- args...]`.
import std;
import os;
import gosling from "..";

fn kind_name(k: gosling::ExternalKind) -> const u8[:] {
    return match k {
        Function => "func",
        Table => "table",
        Memory => "memory",
        Global => "global",
        Tag => "tag",
    };
}

fn print_usage() {
    print("gosling CLI - Sandboxed WebAssembly Runtime\n");
    print("Usage:\n");
    print("  gosling_cli inspect <file.wasm>\n");
    print("  gosling_cli run <file.wasm> [--jit] [--fuel N] [--export name] [-- args...]\n");
}

fn cli_limits() -> gosling::SandboxLimits {
    return gosling::SandboxLimits {
        max_memory_pages:   2048,
        max_table_elements: 65536,
        initial_fuel:       100000000,
        enable_fuel:        true,
        ..
    };
}

fn run_inspect(path: const u8[:]) {
    var raw: u8[>..] = [];
    guard read_file(path, raw) else {
        write_stderr("error: failed to read wasm file\n");
        return;
    }

    var mod = gosling::Module { .. };
    let err = gosling::parse_module(mod, raw[..], cli_limits());
    guard err == gosling::WasmError.Ok else {
        print("error: parse/validate failed: ", gosling::wasm_error_name(err), "\n");
        return;
    }

    print("Module: ", path, " (", raw.len, " bytes)\n");
    print("  types:         ", mod.types.len, "\n");
    print("  imports:       ", mod.import_funcs.len, " (funcs)\n");
    print("  functions:     ", mod.funcs.len, "\n");
    print("  tables:        ", mod.tables.len, "\n");
    print("  memories:      ", mod.memories.len, "\n");
    print("  globals:       ", mod.globals.len, "\n");
    print("  tags:          ", mod.tags.len, "\n");
    print("  exports:       ", mod.exports.len, "\n");
    print("  data_segments: ", mod.data_segments.len, "\n");
    print("  elem_segments: ", mod.elem_segments.len, "\n");
    print("  ir_instrs:     ", mod.ir.len, "\n");
    print("  start_func:    ", mod.start_func_idx, "\n");
    print("  uses_v128:     ", mod.uses_v128, "\n");

    if mod.import_funcs.len > 0 {
        print("Imports:\n");
        for &imp, i in mod.import_funcs {
            print("  [", i, "] ", imp.module_name[..], ".", imp.field_name[..], " (func type=", imp.type_idx, ")\n");
        }
    }
    if mod.exports.len > 0 {
        print("Exports:\n");
        for &exp, i in mod.exports {
            print("  [", i, "] ", gosling::export_name_slice(mod, exp), " -> ", kind_name(exp.kind), " #", exp.index, "\n");
        }
    }
}

fn print_val(v: const gosling::Val&) {
    match v.kind {
        I32 => { print(gosling::as_i32(v)); },
        I64 => { print(gosling::as_i64(v)); },
        F32 => { print(gosling::as_f32(v)); },
        F64 => { print(gosling::as_f64(v)); },
        FuncRef => { print("funcref(", gosling::as_u32(v), ")"); },
        ExternRef => { print("externref(", gosling::as_u32(v), ")"); },
        ExnRef => { print("exnref(", gosling::as_u32(v), ")"); },
        V128 => { print("v128(", v.bits, ",", v.bits_hi, ")"); },
        EmptyBlock => { print("void"); },
    }
}

fn run_exec(argv: u8[:][:]) {
    guard argv.len >= 3 else {
        print_usage();
        return;
    }
    let path = argv[2];
    var use_jit = false;
    var has_fuel = false;
    var fuel_val:    u64       = 100000000;
    var export_name: u8[..128] = [];
    export_name.append("_start");

    var guest_arg_start: i64 = argv.len;
    var idx:             i64 = 3;
    while idx < argv.len {
        let a = argv[idx];
        if a == "--" {
            guest_arg_start = idx + 1;
            break;
        } else if a == "--jit" {
            use_jit = true;
        } else if a == "--fuel" {
            guard idx + 1 < argv.len else {
                write_stderr("error: --fuel requires a numeric value\n");
                return;
            }
            idx += 1;
            let parsed, ok = parse_uint(argv[idx], 10);
            guard ok else {
                write_stderr("error: invalid --fuel value\n");
                return;
            }
            fuel_val = parsed;
            has_fuel = true;
        } else if a == "--export" {
            guard idx + 1 < argv.len else {
                write_stderr("error: --export requires a function name\n");
                return;
            }
            idx += 1;
            guard argv[idx].len <= export_name.cap else {
                write_stderr("error: --export name too long\n");
                return;
            }
            export_name.clear();
            export_name.append(argv[idx]);
        } else {
            print("error: unknown option: ", a, "\n");
            return;
        }
        idx += 1;
    }

    var raw: u8[>..] = [];
    guard read_file(path, raw) else {
        write_stderr("error: failed to read wasm file\n");
        return;
    }

    var lim = cli_limits();
    if has_fuel {
        lim.enable_fuel = true;
        lim.initial_fuel = fuel_val;
    }

    var mod = gosling::Module { .. };
    let err = gosling::parse_module(mod, raw[..], lim);
    guard err == gosling::WasmError.Ok else {
        print("error: parse/validate failed: ", gosling::wasm_error_name(err), "\n");
        return;
    }

    var inst = gosling::Instance { .. };
    guard gosling::wasi_add_arg(inst.wasi, path) else {
        write_stderr("error: guest argv exceeds 4096-byte WASI buffer or contains NUL\n");
        return;
    }
    var gi = guest_arg_start;
    while gi < argv.len {
        guard gosling::wasi_add_arg(inst.wasi, argv[gi]) else {
            write_stderr("error: guest argv exceeds 4096-byte WASI buffer or contains NUL\n");
            return;
        }
        gi += 1;
    }

    let inst_tr = gosling::instantiate(inst, mod, lim);
    guard inst_tr == gosling::TrapCode.None else {
        print("error: instantiate trapped: ", gosling::trap_code_name(inst_tr), "\n");
        return;
    }

    let empty_args: gosling::Val[..1] = [];
    var results: gosling::Val[..8] = [];
    var call_tr = gosling::TrapCode.None;

    if use_jit {
        var jit = gosling::JitModule { .. };
        defer gosling::jit_free(jit);
        let ok_j = gosling::jit_compile_module(jit, mod);
        if !ok_j {
            write_stderr("warning: JIT unavailable, falling back to interpreter\n");
        }
        let r, tr = gosling::jit_call(inst, mod, jit, export_name[..], empty_args[..]);
        results = r;
        call_tr = tr;
    } else {
        let r, tr = gosling::call(inst, mod, export_name[..], empty_args[..]);
        results = r;
        call_tr = tr;
    }

    let out = gosling::captured_stdout(inst);
    if out.len > 0 { write_stdout(out); }
    let err_out = gosling::captured_stderr(inst);
    if err_out.len > 0 { write_stderr(err_out); }

    if call_tr == gosling::TrapCode.WasiExit {
        print("[wasi] exited with code ", inst.wasi.exit_code, "\n");
    } else if call_tr != gosling::TrapCode.None {
        print("[trap] ", gosling::trap_code_name(call_tr), "\n");
    } else if results.len > 0 {
        print("[result] ");
        for &v, i in results {
            if i > 0 { print(", "); }
            print_val(v);
        }
        print("\n");
    }
}

fn main() {
    let argv = args();
    guard argv.len >= 2 else {
        print_usage();
        return;
    }
    let cmd = argv[1];
    if cmd == "inspect" && argv.len >= 3 {
        run_inspect(argv[2]);
    } else if cmd == "run" && argv.len >= 3 {
        run_exec(argv[..]);
    } else {
        print_usage();
    }
}
