// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// In-Memory Interactive Read-Eval-Print Loop (REPL) for the Goose Programming Language.
// Powered by Gosling's direct-to-WebAssembly compiler, 128-bit SIMD VM, and x86_64 JIT engine.
namespace gosling;

import std;
import core from "..";
import wasm.types;
import wasm.memory;
import wasm.wasi;
import wasm.interp;
import wasm.jit_x64;
import compiler.emitter;

extern fn native_write_stdout(slice: const u8[:]) = "gosling_write_stdout";
extern fn native_read_stdin_line(dst: u8[:]) -> i64 = "gosling_read_stdin_line";

enum ReplOutcome {
    Value,
    Void,
    DeclarationAdded,
    VarDefined,
    CommandResult,
    CompileError,
    RuntimeTrap,
    Quit,
}

struct ReplVar {
    name: u8[..64] = [],
    val: i64 = 0,
}

struct ReplResult {
    outcome: ReplOutcome = ReplOutcome.Void,
    int_val: i64 = 0,
    msg: u8[..2048] = [],
}

struct ReplSession {
    vars: ReplVar[..32] = [],
    persistent_mem: u8[65536] = [0; 65536],
    has_mem: bool = false,
    wasi_ctx: WasiContext = WasiContext { .. },
    decls_src: u8[..32768] = [],
    last_wasm_bytes: u8[>..] = [],
}

fn append_str(dst: u8[..32768]&, s: const u8[:]) {
    for b in s {
        if dst.len < dst.cap {
            dst.push(b);
        }
    }
}

fn append_str_grow(dst: u8[>..]&, s: const u8[:]) {
    for b in s {
        dst.push(b);
    }
}

fn append_msg(dst: u8[..2048]&, s: const u8[:]) {
    for b in s {
        if dst.len < dst.cap {
            dst.push(b);
        }
    }
}

fn parse_u64_str(s: const u8[:]) -> u64, bool {
    let t = trim_spaces(s);
    if t.len == 0 { return 0, false; }
    if t.len > 2 && (t[0] == '0' && (t[1] == 'x' || t[1] == 'X')) {
        var val: u64 = 0;
        for i: i64 in 2..t.len {
            let b = t[i];
            var digit: u64 = 0;
            if b >= '0' && b <= '9' { digit = b - '0'; }
            else if b >= 'a' && b <= 'f' { digit = b - 'a' + 10; }
            else if b >= 'A' && b <= 'F' { digit = b - 'A' + 10; }
            else { return 0, false; }
            val = (val << 4) | digit;
        }
        return val, true;
    }
    var val: u64 = 0;
    for b in t {
        if b < '0' || b > '9' { return 0, false; }
        val = val * 10 + (b - '0');
    }
    return val, true;
}

fn parse_i64_str(s: const u8[:]) -> i64, bool {
    let t = trim_spaces(s);
    if t.len == 0 { return 0, false; }
    var is_neg = false;
    var start: i64 = 0;
    if t[0] == '-' {
        is_neg = true;
        start = 1;
    } else if t[0] == '+' {
        start = 1;
    }
    let rest = t[start..];
    let uval, ok = parse_u64_str(rest);
    if !ok { return 0, false; }
    let res = if is_neg { 0 - (uval as! i64) } else { uval as! i64 };
    return res, true;
}

fn format_mem_hexdump(s: const ReplSession&, start_addr: u64, dump_len: u64, out: u8[..2048]&) {
    let hex_chars = "0123456789ABCDEF";
    var offset: u64 = 0;
    while offset < dump_len {
        let cur_addr = start_addr + offset;
        if cur_addr >= 65536 { break; }

        append_msg(out, "[0x");
        out.push(hex_chars[((cur_addr >> 12) & 0xF) as! i64]);
        out.push(hex_chars[((cur_addr >> 8) & 0xF) as! i64]);
        out.push(hex_chars[((cur_addr >> 4) & 0xF) as! i64]);
        out.push(hex_chars[(cur_addr & 0xF) as! i64]);
        append_msg(out, "]  ");

        let row_bytes = if (dump_len - offset) < 16 { (dump_len - offset) as! i64 } else { 16 };
        for i: i64 in 0..16 {
            if i < row_bytes && (cur_addr + (i as! u64)) < 65536 {
                let b = s.persistent_mem[(cur_addr + (i as! u64)) as! i64];
                out.push(hex_chars[((b >> 4) & 0xF) as! i64]);
                out.push(hex_chars[(b & 0xF) as! i64]);
                out.push(' ');
            } else {
                append_msg(out, "   ");
            }
            if i == 7 {
                out.push(' ');
            }
        }

        append_msg(out, " |");
        for i: i64 in 0..row_bytes {
            if (cur_addr + (i as! u64)) < 65536 {
                let b = s.persistent_mem[(cur_addr + (i as! u64)) as! i64];
                if b >= 32 && b <= 126 {
                    out.push(b);
                } else {
                    out.push('.');
                }
            }
        }
        append_msg(out, "|\n");

        offset += 16;
    }
}

fn extract_decl_name(line: const u8[:], out: u8[..64]&) -> bool {
    let t = trim_spaces(line);
    var cursor: i64 = 0;
    while cursor < t.len {
        let rest = t[cursor..];
        if starts_with(rest, "export ") { cursor += 7; continue; }
        if starts_with(rest, "inline ") { cursor += 7; continue; }
        if starts_with(rest, "recursive ") { cursor += 10; continue; }
        if starts_with(rest, "checkfree ") { cursor += 10; continue; }
        if starts_with(rest, "extern ") { cursor += 7; continue; }
        break;
    }
    let rest = trim_spaces(t[cursor..]);
    var name_start: i64 = 0;
    if starts_with(rest, "fn ") {
        name_start = 3;
    } else if starts_with(rest, "struct ") {
        name_start = 7;
    } else if starts_with(rest, "enum ") {
        name_start = 5;
    } else if starts_with(rest, "const ") {
        name_start = 6;
    } else {
        return false;
    }

    let sub = trim_spaces(rest[name_start..]);
    var end_idx: i64 = 0;
    while end_idx < sub.len {
        let c = sub[end_idx];
        if c == '(' || c == '{' || c == ':' || c == '=' || c == ' ' || c == '\t' || c == '\r' || c == '\n' {
            break;
        }
        end_idx += 1;
    }
    if end_idx == 0 { return false; }
    let name = sub[0..end_idx];
    out.clear();
    for b in name {
        if out.len < out.cap {
            out.push(b);
        }
    }
    return true;
}

fn remove_decl_from_source(decls: u8[..32768]&, name: const u8[:]) -> bool {
    if decls.len < name.len + 3 { return false; }
    var found = false;

    var i: i64 = 0;
    while i <= decls.len - name.len {
        if decls[i..(i + name.len)] == name {
            let after_c = if (i + name.len) < decls.len { decls[i + name.len] } else { 0 };
            let valid_after = after_c == '(' || after_c == ' ' || after_c == '{' ||
                              after_c == ':' || after_c == '<' || after_c == '\t' ||
                              after_c == '\r' || after_c == '\n';
            if valid_after {
                var decl_start = i;
                while decl_start > 0 && decls[decl_start - 1] != '\n' && decls[decl_start - 1] != ';' {
                    decl_start -= 1;
                }
                while decl_start < i && (decls[decl_start] == ' ' || decls[decl_start] == '\t') {
                    decl_start += 1;
                }
                let prefix = decls[decl_start..i];
                let is_decl = contains_str(prefix, "fn ") || contains_str(prefix, "struct ") ||
                              contains_str(prefix, "enum ") || contains_str(prefix, "const ");
                if is_decl {
                    var decl_end = i + name.len;
                    var brace_depth: i32 = 0;
                    var has_braces = false;
                    while decl_end < decls.len {
                        let c = decls[decl_end];
                        if c == '{' {
                            brace_depth += 1;
                            has_braces = true;
                        } else if c == '}' {
                            if brace_depth > 0 {
                                brace_depth -= 1;
                                if brace_depth == 0 {
                                    decl_end += 1;
                                    break;
                                }
                            }
                        } else if c == ';' && !has_braces {
                            decl_end += 1;
                            break;
                        }
                        decl_end += 1;
                    }
                    while decl_end < decls.len && (decls[decl_end] == '\r' || decls[decl_end] == '\n') {
                        decl_end += 1;
                    }

                    let remove_len = decl_end - decl_start;
                    for k: i64 in decl_start..(decls.len - remove_len) {
                        decls[k] = decls[k + remove_len];
                    }
                    for _ in remove_len {
                        if decls.len > 0 {
                            let _ = decls.pop();
                        }
                    }
                    found = true;
                    i = decl_start;
                    continue;
                }
            }
        }
        i += 1;
    }
    return found;
}

fn new_repl_session() -> ReplSession {
    var s = ReplSession {
        vars: [],
        persistent_mem: [0; 65536],
        has_mem: false,
        wasi_ctx: new_wasi_context(true),
        decls_src: [],
        last_wasm_bytes: [],
    };

    // Pre-populate standard L4 host socket imports for instant networking
    append_str(s.decls_src, "extern fn tcp_listen(port: i32) -> i64 = \"wing_tcp_listen\";\n");
    append_str(s.decls_src, "extern fn tcp_connect(port: i32) -> i64 = \"wing_tcp_connect\";\n");
    append_str(s.decls_src, "extern fn tcp_accept(lis: i64) -> i64 = \"wing_tcp_accept\";\n");
    append_str(s.decls_src, "extern fn tcp_send(fd: i64, ptr: i32, len: i32) -> i32 = \"wing_tcp_send\";\n");
    append_str(s.decls_src, "extern fn tcp_recv(fd: i64, ptr: i32, len: i32) -> i32 = \"wing_tcp_recv\";\n");
    append_str(s.decls_src, "extern fn tcp_close(fd: i64) = \"wing_tcp_close\";\n");

    return s;
}

fn find_repl_var(s: const ReplSession&, name: const u8[:]) -> i32 {
    for i in s.vars.len {
        if s.vars[i].name[..] == name {
            return i as! i32;
        }
    }
    return -1;
}

fn trim_spaces(src: const u8[:]) -> const u8[:] {
    var start: i64 = 0;
    if src.len >= 3 && src[0] == 0xEF && src[1] == 0xBB && src[2] == 0xBF {
        start = 3;
    }
    while start < src.len && (src[start] == ' ' || src[start] == '\t' || src[start] == '\r' || src[start] == '\n') {
        start += 1;
    }
    var end = src.len;
    while end > start && (src[end - 1] == ' ' || src[end - 1] == '\t' || src[end - 1] == '\r' || src[end - 1] == '\n') {
        end -= 1;
    }
    return src[start..end];
}

fn starts_with(src: const u8[:], prefix: const u8[:]) -> bool {
    if src.len < prefix.len { return false; }
    return src[0..prefix.len] == prefix;
}

fn contains_str(src: const u8[:], needle: const u8[:]) -> bool {
    if needle.len == 0 { return true; }
    if src.len < needle.len { return false; }
    let max_i = src.len - needle.len;
    for i: i64 in 0..(max_i + 1) {
        if src[i..(i + needle.len)] == needle {
            return true;
        }
    }
    return false;
}

fn build_session_globals_src(s: const ReplSession&, out: u8[>..]&) {
    for i in s.vars.len {
        append_str_grow(out, "var ");
        append_str_grow(out, s.vars[i].name[..]);
        append_str_grow(out, ": i64 = ");
        let val = s.vars[i].val;
        if val < 0 {
            append_str_grow(out, "-");
            core::format_u64_dec((0 - val) as! u64, out);
        } else {
            core::format_u64_dec(val as! u64, out);
        }
        append_str_grow(out, ";\n");
    }
}

// Executes a compiled WebAssembly module in the persistent session environment
fn run_repl_module(s: ReplSession&, wasm_bytes: const u8[:]) -> ReplResult {
    let mod, parse_err = parse_module(wasm_bytes);
    guard parse_err == WasmError.Ok else {
        var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
        append_msg(res.msg, "Wasm binary validation failed");
        return res;
    }

    var vm = new_vm(mod);

    // 1. Restore persistent linear memory (above 2048 to preserve active string data segments)
    if s.has_mem {
        for i: i64 in 2048..65536 {
            vm.mem.bytes[i] = s.persistent_mem[i];
        }
    }

    // 2. Restore persistent WASI and L4 socket context
    vm.wasi_ctx = s.wasi_ctx;

    // 3. Restore global variables
    for i in s.vars.len {
        if i < vm.globals_count {
            vm.globals[i] = val_i64(s.vars[i].val);
        }
    }

    // 4. Find entry export
    let exp, found = find_export(mod, "__repl_eval");
    guard found else {
        var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
        append_msg(res.msg, "No __repl_eval entry found in module");
        return res;
    }

    // 5. Execute in Wasm VM
    let trap = execute_function(vm, exp.index);
    if trap != TrapCode.None {
        var res = ReplResult { outcome: ReplOutcome.RuntimeTrap, int_val: 0, msg: [] };
        append_msg(res.msg, trap_code_name(trap));
        return res;
    }

    // 6. Capture updated globals back to session
    for i in s.vars.len {
        if i < vm.globals_count {
            s.vars[i].val = as_i64(vm.globals[i]);
        }
    }

    // 7. Save persistent memory & sockets
    for i: i64 in 2048..65536 {
        s.persistent_mem[i] = vm.mem.bytes[i];
    }
    s.has_mem = true;
    s.wasi_ctx = vm.wasi_ctx;

    // 8. Pop return value
    if vm.vs.top > 0 {
        let v, _ = pop(vm.vs);
        return ReplResult { outcome: ReplOutcome.Value, int_val: as_i64(v), msg: [] };
    }

    return ReplResult { outcome: ReplOutcome.Void, int_val: 0, msg: [] };
}

// Evaluates a single line or command in the REPL session
fn repl_eval_line(s: ReplSession&, raw_line: const u8[:]) -> ReplResult {
    let line = trim_spaces(raw_line);
    if line.len == 0 {
        return ReplResult { outcome: ReplOutcome.Void, int_val: 0, msg: [] };
    }

    // ------------------------------------------------------------------------
    // 1. Meta Commands (:help, :vars, :sockets, :mem, :wasm, :jit, :reset, :quit)
    // ------------------------------------------------------------------------
    if line[0] == ':' {
        if line == ":quit" || line == ":exit" || line == ":q" {
            return ReplResult { outcome: ReplOutcome.Quit, int_val: 0, msg: [] };
        }
        if line == ":help" || line == ":h" {
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            append_msg(res.msg, "Goose REPL commands:\n");
            append_msg(res.msg, "  :vars              List active session variables\n");
            append_msg(res.msg, "  :sockets           List active virtual L4 sockets\n");
            append_msg(res.msg, "  :mem [addr] [len]  Hex & ASCII dump of linear memory\n");
            append_msg(res.msg, "  :wasm <expr>       Show compiled Wasm bytecode\n");
            append_msg(res.msg, "  :jit <fn|expr>     JIT compile to native x86_64 CPU\n");
            append_msg(res.msg, "  :reset             Reset session declarations & memory\n");
            append_msg(res.msg, "  :quit              Exit the REPL");
            return res;
        }
        if line == ":vars" {
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            if s.vars.len == 0 {
                append_msg(res.msg, "No session variables defined.");
            } else {
                append_msg(res.msg, "Active variables:\n");
                for i in s.vars.len {
                    append_msg(res.msg, "  ");
                    append_msg(res.msg, s.vars[i].name[..]);
                    append_msg(res.msg, " = ");
                    let v = s.vars[i].val;
                    if v < 0 {
                        append_msg(res.msg, "-");
                        core::format_u64_dec((0 - v) as! u64, res.msg);
                    } else {
                        core::format_u64_dec(v as! u64, res.msg);
                    }
                    if i + 1 < s.vars.len { append_msg(res.msg, "\n"); }
                }
            }
            return res;
        }
        if line == ":sockets" {
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            var active_count: i32 = 0;
            append_msg(res.msg, "Virtual L4 sockets:\n");
            for i: i64 in 1..8 {
                if s.wasi_ctx.sockets[i].active {
                    active_count += 1;
                    append_msg(res.msg, "  fd=");
                    core::format_u64_dec(i as! u64, res.msg);
                    if s.wasi_ctx.sockets[i].is_listener {
                        append_msg(res.msg, " [LISTENER port=");
                        core::format_u64_dec(s.wasi_ctx.sockets[i].port as! u64, res.msg);
                        append_msg(res.msg, "]");
                    } else {
                        append_msg(res.msg, " [STREAM peer=");
                        core::format_u64_dec(s.wasi_ctx.sockets[i].peer_fd as! u64, res.msg);
                        append_msg(res.msg, " rx_avail=");
                        let unread = s.wasi_ctx.sockets[i].rx_buf.len - s.wasi_ctx.sockets[i].rx_cursor;
                        core::format_u64_dec((if unread > 0 { unread } else { 0 }) as! u64, res.msg);
                        append_msg(res.msg, "B]");
                    }
                    append_msg(res.msg, "\n");
                }
            }
            if active_count == 0 {
                res.msg.clear();
                append_msg(res.msg, "No active sockets (use tcp_listen/tcp_connect to open).");
            }
            return res;
        }
        if line == ":mem" || starts_with(line, ":mem ") {
            var addr: u64 = 2048;
            var dump_len: u64 = 64;
            if starts_with(line, ":mem ") {
                let args_part = trim_spaces(line[5..]);
                var space_pos: i64 = -1;
                for i in args_part.len {
                    if args_part[i] == ' ' || args_part[i] == '\t' {
                        space_pos = i;
                        break;
                    }
                }
                if space_pos > 0 {
                    let addr_str = trim_spaces(args_part[0..space_pos]);
                    let len_str = trim_spaces(args_part[(space_pos + 1)..]);
                    let parsed_a, ok_a = parse_u64_str(addr_str);
                    if ok_a { addr = parsed_a; }
                    let parsed_l, ok_l = parse_u64_str(len_str);
                    if ok_l { dump_len = parsed_l; }
                } else if args_part.len > 0 {
                    let parsed_a, ok_a = parse_u64_str(args_part);
                    if ok_a { addr = parsed_a; }
                }
            }

            if addr >= 65536 {
                var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                append_msg(res.msg, "Address out of bounds (max 65535)");
                return res;
            }
            if dump_len > 256 {
                dump_len = 256;
            }
            if addr + dump_len > 65536 {
                dump_len = 65536 - addr;
            }

            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            append_msg(res.msg, "Linear Memory Dump [0x");
            let hex_chars = "0123456789ABCDEF";
            res.msg.push(hex_chars[((addr >> 12) & 0xF) as! i64]);
            res.msg.push(hex_chars[((addr >> 8) & 0xF) as! i64]);
            res.msg.push(hex_chars[((addr >> 4) & 0xF) as! i64]);
            res.msg.push(hex_chars[(addr & 0xF) as! i64]);
            append_msg(res.msg, "..+");
            core::format_u64_dec(dump_len, res.msg);
            append_msg(res.msg, "B]:\n");
            format_mem_hexdump(s, addr, dump_len, res.msg);
            return res;
        }
        if line == ":reset" {
            s = new_repl_session();
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            append_msg(res.msg, "Session reset.");
            return res;
        }
        if starts_with(line, ":wasm ") {
            let expr = trim_spaces(line[6..]);
            var src: u8[>..] = [];
            append_str_grow(src, s.decls_src[..]);
            build_session_globals_src(s, src);
            append_str_grow(src, "export fn __repl_eval() -> i64 { return (");
            append_str_grow(src, expr);
            append_str_grow(src, "); }\n");

            let wasm_bytes, ok_comp = compile_goose_to_wasm(src[..]);
            if !ok_comp {
                var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                append_msg(res.msg, "Wasm compilation failed for expression");
                return res;
            }
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            append_msg(res.msg, "Compiled Wasm size: ");
            core::format_u64_dec(wasm_bytes.len as! u64, res.msg);
            append_msg(res.msg, " bytes\nHex: ");
            let hex = "0123456789ABCDEF";
            let limit = if wasm_bytes.len < 32 { wasm_bytes.len } else { 32 };
            for i in limit {
                let b = wasm_bytes[i];
                res.msg.push(hex[(b >> 4) & 0x0F]);
                res.msg.push(hex[b & 0x0F]);
                res.msg.push(' ');
            }
            if wasm_bytes.len > 32 { append_msg(res.msg, "..."); }
            return res;
        }
        if starts_with(line, ":jit ") {
            let input = trim_spaces(line[5..]);
            var open_p: i64 = -1;
            for i in input.len {
                if input[i] == '(' {
                    open_p = i;
                    break;
                }
            }

            var executed_direct = false;
            var cpu_res: i64 = 0;
            var code_size: i64 = 0;

            if open_p > 0 && input.len > open_p + 1 && input[input.len - 1] == ')' {
                let fn_name = trim_spaces(input[0..open_p]);
                let args_str = trim_spaces(input[(open_p + 1)..(input.len - 1)]);

                var arg0: i64 = 0;
                var arg1: i64 = 0;

                if args_str.len > 0 {
                    var comma_idx: i64 = -1;
                    for i in args_str.len {
                        if args_str[i] == ',' {
                            comma_idx = i;
                            break;
                        }
                    }
                    if comma_idx > 0 {
                        let a0_str = trim_spaces(args_str[0..comma_idx]);
                        let a1_str = trim_spaces(args_str[(comma_idx + 1)..]);
                        let v0, ok0 = parse_i64_str(a0_str);
                        let v1, ok1 = parse_i64_str(a1_str);
                        if ok0 && ok1 {
                            arg0 = v0; arg1 = v1;
                        }
                    } else {
                        let v0, ok0 = parse_i64_str(args_str);
                        if ok0 {
                            arg0 = v0;
                        }
                    }
                }

                // Check if fn_name exists in compiled declarations
                var dummy_src: u8[>..] = [];
                append_str_grow(dummy_src, s.decls_src[..]);
                build_session_globals_src(s, dummy_src);
                append_str_grow(dummy_src, "export fn __repl_eval() -> i64 { return 0; }\n");

                let wasm_bytes, ok_comp = compile_goose_to_wasm(dummy_src[..]);
                if ok_comp {
                    let mod, ok_m = parse_module(wasm_bytes[..]);
                    if ok_m == WasmError.Ok {
                        let exp, found = find_export(mod, fn_name);
                        if found && exp.kind == ExternalKind.Function {
                            let internal_idx = (exp.index - mod.import_func_count) as! i64;
                            let fbody = mod.funcs[internal_idx];
                            let type_idx = fbody.type_idx;
                            let p_count = mod.types[type_idx].params.len as! u32;
                            let x64_buf, ok_jit = compile_wasm_to_x64(fbody.code, p_count, 0, true);
                            if ok_jit {
                                cpu_res = native_jit_exec(x64_buf.bytes[..], arg0, arg1);
                                code_size = x64_buf.bytes.len;
                                executed_direct = true;
                            }
                        }
                    }
                }
            }

            if !executed_direct {
                var src: u8[>..] = [];
                append_str_grow(src, s.decls_src[..]);
                build_session_globals_src(s, src);
                append_str_grow(src, "export fn __repl_eval() -> i64 { return (");
                append_str_grow(src, input);
                append_str_grow(src, "); }\n");

                let wasm_bytes, ok_comp = compile_goose_to_wasm(src[..]);
                if !ok_comp {
                    var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                    append_msg(res.msg, "Compilation failed for JIT inspection");
                    return res;
                }
                let mod, ok_m = parse_module(wasm_bytes[..]);
                if ok_m != WasmError.Ok {
                    var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                    append_msg(res.msg, "Module parsing failed");
                    return res;
                }
                let exp, found = find_export(mod, "__repl_eval");
                if !found {
                    var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                    append_msg(res.msg, "Entry point not found");
                    return res;
                }
                let internal_idx = (exp.index - mod.import_func_count) as! i64;
                let code = mod.funcs[internal_idx].code;
                let x64_buf, ok_jit = compile_wasm_to_x64(code, 0, 0, true);
                if !ok_jit {
                    var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                    append_msg(res.msg, "x86_64 JIT compilation failed");
                    return res;
                }
                cpu_res = native_jit_exec(x64_buf.bytes[..], 0, 0);
                code_size = x64_buf.bytes.len;
            }

            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: cpu_res, msg: [] };
            append_msg(res.msg, "JIT x86_64 machine code: ");
            core::format_u64_dec(code_size as! u64, res.msg);
            append_msg(res.msg, " bytes -> native CPU returned: ");
            if cpu_res < 0 {
                append_msg(res.msg, "-");
                core::format_u64_dec((0 - cpu_res) as! u64, res.msg);
            } else {
                core::format_u64_dec(cpu_res as! u64, res.msg);
            }
            return res;
        }

        var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
        append_msg(res.msg, "Unknown command. Type :help for list.");
        return res;
    }

    // ------------------------------------------------------------------------
    // 2. Top-level declarations (fn, export fn, extern fn, struct, enum, const)
    // ------------------------------------------------------------------------
    let is_decl = starts_with(line, "fn ") || starts_with(line, "export fn ") ||
                  starts_with(line, "inline fn ") || starts_with(line, "recursive fn ") ||
                  starts_with(line, "checkfree fn ") || starts_with(line, "extern fn ") ||
                  starts_with(line, "struct ") || starts_with(line, "enum ") ||
                  starts_with(line, "const ");

    if is_decl {
        // Validate by compiling with dummy entry
        var test_src: u8[>..] = [];
        append_str_grow(test_src, s.decls_src[..]);
        build_session_globals_src(s, test_src);
        append_str_grow(test_src, line);
        append_str_grow(test_src, "\nexport fn __repl_eval() -> i64 { return 0; }\n");

        let wasm_bytes, ok_comp = compile_goose_to_wasm(test_src[..]);
        if !ok_comp {
            var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
            append_msg(res.msg, "Declaration compilation error");
            return res;
        }

        // Commit declaration to session: remove old definition of same name if present
        var decl_name: u8[..64] = [];
        let has_name = extract_decl_name(line, decl_name);
        var was_redefined = false;
        if has_name {
            was_redefined = remove_decl_from_source(s.decls_src, decl_name[..]);
        }

        append_str(s.decls_src, line);
        append_str(s.decls_src, "\n");

        var res = ReplResult { outcome: ReplOutcome.DeclarationAdded, int_val: 0, msg: [] };
        if was_redefined {
            append_msg(res.msg, "Redefined '");
            append_msg(res.msg, decl_name[..]);
            append_msg(res.msg, "'");
        } else if has_name {
            append_msg(res.msg, "Added '");
            append_msg(res.msg, decl_name[..]);
            append_msg(res.msg, "'");
        }
        return res;
    }

    // ------------------------------------------------------------------------
    // 3. Variable definition (let <name> = <expr> or var <name> = <expr>)
    // ------------------------------------------------------------------------
    let is_let = starts_with(line, "let ");
    let is_var = starts_with(line, "var ");

    if is_let || is_var {
        let after_kw = trim_spaces(line[4..]);
        var eq_pos: i64 = -1;
        for i in after_kw.len {
            if after_kw[i] == '=' {
                eq_pos = i;
                break;
            }
        }
        if eq_pos > 0 {
            let var_name = trim_spaces(after_kw[0..eq_pos]);
            var expr_part = trim_spaces(after_kw[(eq_pos + 1)..]);
            if expr_part.len > 0 && expr_part[expr_part.len - 1] == ';' {
                expr_part = trim_spaces(expr_part[0..expr_part.len - 1]);
            }

            // Register variable in session
            var v_idx = find_repl_var(s, var_name);
            if v_idx < 0 {
                var rvar = ReplVar { name: [], val: 0 };
                for b in var_name { if rvar.name.len < rvar.name.cap { rvar.name.push(b); } }
                if s.vars.len < s.vars.cap {
                    s.vars.push(rvar);
                    v_idx = (s.vars.len - 1) as! i32;
                }
            }

            // Compile snippet assigning expression to global
            var src: u8[>..] = [];
            append_str_grow(src, s.decls_src[..]);
            build_session_globals_src(s, src);
            append_str_grow(src, "export fn __repl_eval() -> i64 {\n    ");
            append_str_grow(src, var_name);
            append_str_grow(src, " = (");
            append_str_grow(src, expr_part);
            append_str_grow(src, ");\n    return ");
            append_str_grow(src, var_name);
            append_str_grow(src, ";\n}\n");

            let wasm_bytes, ok_comp = compile_goose_to_wasm(src[..]);
            if !ok_comp {
                var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                append_msg(res.msg, "Variable assignment compilation failed");
                return res;
            }

            let exec_res = run_repl_module(s, wasm_bytes[..]);
            if exec_res.outcome == ReplOutcome.Value {
                var res = ReplResult { outcome: ReplOutcome.VarDefined, int_val: exec_res.int_val, msg: [] };
                append_msg(res.msg, var_name);
                return res;
            }
            return exec_res;
        }
    }

    // ------------------------------------------------------------------------
    // 4. Expression Evaluation (or statement block)
    // ------------------------------------------------------------------------
    var clean_line = line;
    if clean_line.len > 0 && clean_line[clean_line.len - 1] == ';' {
        clean_line = trim_spaces(clean_line[0..clean_line.len - 1]);
    }

    let is_void_call = starts_with(clean_line, "tcp_close(") ||
                       starts_with(clean_line, "store_u8(") ||
                       starts_with(clean_line, "store_u16(") ||
                       starts_with(clean_line, "store_u32(") ||
                       starts_with(clean_line, "store_u64(") ||
                       starts_with(clean_line, "memory_copy(") ||
                       starts_with(clean_line, "memory_fill(") ||
                       starts_with(clean_line, "simd_v128_store(");

    let is_stmt = is_void_call || (line.len > 0 && line[line.len - 1] == ';') ||
                  contains_str(line, "+=") || contains_str(line, "-=") ||
                  contains_str(line, "*=") || contains_str(line, "/=") ||
                  contains_str(line, "&=") || contains_str(line, "|=") ||
                  contains_str(line, "^=") ||
                  starts_with(clean_line, "for ") || starts_with(clean_line, "while ") ||
                  starts_with(clean_line, "loop ");

    // 4a. If not a statement, first attempt: evaluate as value expression `return (<clean_line>);`
    if !is_stmt {
        var expr_src: u8[>..] = [];
        append_str_grow(expr_src, s.decls_src[..]);
        build_session_globals_src(s, expr_src);
        append_str_grow(expr_src, "export fn __repl_eval() -> i64 {\n    return (");
        append_str_grow(expr_src, clean_line);
        append_str_grow(expr_src, ");\n}\n");

        let wasm_expr, ok_expr = compile_goose_to_wasm(expr_src[..]);
        if ok_expr {
            s.last_wasm_bytes.clear();
            for b in wasm_expr { s.last_wasm_bytes.push(b); }
            return run_repl_module(s, wasm_expr[..]);
        }
    }

    // 4b. Evaluate as statement block `<line>; return 0;`
    var stmt_src: u8[>..] = [];
    append_str_grow(stmt_src, s.decls_src[..]);
    build_session_globals_src(s, stmt_src);
    append_str_grow(stmt_src, "export fn __repl_eval() -> i64 {\n    ");
    append_str_grow(stmt_src, line);
    if line[line.len - 1] != ';' && line[line.len - 1] != '}' {
        append_str_grow(stmt_src, ";");
    }
    append_str_grow(stmt_src, "\n    return 0;\n}\n");

    let wasm_stmt, ok_stmt = compile_goose_to_wasm(stmt_src[..]);
    if ok_stmt {
        s.last_wasm_bytes.clear();
        for b in wasm_stmt { s.last_wasm_bytes.push(b); }
        let res = run_repl_module(s, wasm_stmt[..]);
        if res.outcome == ReplOutcome.Value {
            return ReplResult { outcome: ReplOutcome.Void, int_val: 0, msg: [] };
        }
        return res;
    }

    var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
    append_msg(res.msg, "Syntax or typecheck error");
    return res;
}

// Interactive terminal driver
fn run_repl(s: ReplSession&) {
    print("========================================================================");
    print("  GOSLING REPL: ZERO-ALLOCATION IN-MEMORY GOOSE / WASM / SIMD / JIT");
    print("  Type expressions or Goose code. Commands start with ':'. ':help' for help.");
    print("========================================================================\n");

    var line_buf: u8[4096] = [0; 4096];
    var acc_input: u8[>..] = [];
    var open_braces: i32 = 0;

    loop {
        if open_braces == 0 {
            native_write_stdout("goose> ");
        } else {
            native_write_stdout("  ... > ");
        }

        let len = native_read_stdin_line(line_buf[..]);
        if len < 0 {
            // EOF (Ctrl+D / Ctrl+Z)
            print("\nExiting REPL.");
            break;
        }

        let cur_line = line_buf[0..len];
        for b in cur_line {
            if b == '{' { open_braces += 1; }
            else if b == '}' && open_braces > 0 { open_braces -= 1; }
        }

        append_str_grow(acc_input, cur_line);
        append_str_grow(acc_input, "\n");

        if open_braces > 0 {
            continue;
        }

        let res = repl_eval_line(s, acc_input[..]);
        acc_input.clear();
        if res.outcome == ReplOutcome.Quit {
            print("Bye!");
            break;
        } else if res.outcome == ReplOutcome.Value {
            print("=> ", res.int_val);
        } else if res.outcome == ReplOutcome.VarDefined {
            print("=> ", res.msg[..], " = ", res.int_val);
        } else if res.outcome == ReplOutcome.DeclarationAdded {
            print("=> ok (declaration added)");
        } else if res.outcome == ReplOutcome.CommandResult {
            print(res.msg[..]);
        } else if res.outcome == ReplOutcome.CompileError {
            print("error: ", res.msg[..]);
        } else if res.outcome == ReplOutcome.RuntimeTrap {
            print("trap: ", res.msg[..]);
        }
    }
}
