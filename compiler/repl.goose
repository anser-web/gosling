// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// In-Memory Interactive Read-Eval-Print Loop (REPL) for the Goose Programming Language.
// Powered by Gosling's direct-to-WebAssembly compiler, 128-bit SIMD VM, and x86_64 JIT engine.
namespace gosling;

import std;
import os;
import core from "..";
import wasm.types;
import wasm.leb128;
import wasm.opcodes;
import wasm.memory;
import wasm.module;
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
    msg: u8[..4096] = [],
}

struct ReplSession {
    vars: ReplVar[..32] = [],
    persistent_mem: u8[65536] = [0; 65536],
    has_mem: bool = false,
    wasi_ctx: WasiContext = WasiContext { .. },
    decls_src: u8[..65536] = [],
    last_wasm_bytes: u8[>..] = [],
}

fn append_str(dst: u8[..65536]&, s: const u8[:]) {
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

fn append_msg(dst: u8[..4096]&, s: const u8[:]) {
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

fn format_mem_hexdump(s: const ReplSession&, start_addr: u64, dump_len: u64, out: u8[..4096]&) {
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

fn remove_decl_from_source(decls: u8[..65536]&, name: const u8[:]) -> bool {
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

fn parse_f64_simple(s: const u8[:]) -> f64, bool {
    let t = trim_spaces(s);
    if t.len == 0 { return 0.0, false; }
    var dot_pos: i64 = -1;
    for i in t.len {
        if t[i] == '.' {
            dot_pos = i;
            break;
        }
    }
    if dot_pos < 0 {
        let iv, ok = parse_i64_str(t);
        if !ok { return 0.0, false; }
        return iv, true;
    }
    let int_part = t[0..dot_pos];
    let frac_part = t[(dot_pos + 1)..];
    var iv: f64 = 0.0;
    if int_part.len > 0 {
        let v, ok = parse_i64_str(int_part);
        if !ok { return 0.0, false; }
        iv = v;
    }
    var fv: f64 = 0.0;
    var divisor: f64 = 1.0;
    for b in frac_part {
        if b < '0' || b > '9' { return 0.0, false; }
        fv = fv * 10.0 + (b - '0');
        divisor = divisor * 10.0;
    }
    let res = iv + (fv / divisor);
    return res, true;
}

fn disassemble_wasm_to_msg(code: const u8[:], out: u8[..4096]&, max_lines: i64 = 30) {
    let hex_chars = "0123456789ABCDEF";
    var cursor: i64 = 0;
    var line_count: i64 = 0;

    while cursor < code.len && line_count < max_lines {
        let op_offset = cursor;
        let op = code[cursor];
        cursor += 1;

        append_msg(out, "  [0x");
        out.push(hex_chars[((op_offset >> 12) & 0xF) as! i64]);
        out.push(hex_chars[((op_offset >> 8) & 0xF) as! i64]);
        out.push(hex_chars[((op_offset >> 4) & 0xF) as! i64]);
        out.push(hex_chars[(op_offset & 0xF) as! i64]);
        append_msg(out, "]  ");

        if op == OP_UNREACHABLE {
            append_msg(out, "unreachable");
        } else if op == OP_NOP {
            append_msg(out, "nop");
        } else if op == OP_BLOCK {
            append_msg(out, "block");
            if cursor < code.len {
                let bt = code[cursor];
                if bt == 0x40 || (bt >= 0x7B && bt <= 0x7F) { cursor += 1; }
                else { let _, _ = decode_i32_leb(code, cursor); }
            }
        } else if op == OP_LOOP {
            append_msg(out, "loop");
            if cursor < code.len {
                let bt = code[cursor];
                if bt == 0x40 || (bt >= 0x7B && bt <= 0x7F) { cursor += 1; }
                else { let _, _ = decode_i32_leb(code, cursor); }
            }
        } else if op == OP_IF {
            append_msg(out, "if");
            if cursor < code.len {
                let bt = code[cursor];
                if bt == 0x40 || (bt >= 0x7B && bt <= 0x7F) { cursor += 1; }
                else { let _, _ = decode_i32_leb(code, cursor); }
            }
        } else if op == OP_ELSE {
            append_msg(out, "else");
        } else if op == OP_END {
            append_msg(out, "end");
        } else if op == OP_BR {
            let depth, _ = decode_u32_leb(code, cursor);
            append_msg(out, "br depth=");
            core::format_u64_dec(depth, out);
        } else if op == OP_BR_IF {
            let depth, _ = decode_u32_leb(code, cursor);
            append_msg(out, "br_if depth=");
            core::format_u64_dec(depth, out);
        } else if op == OP_RETURN {
            append_msg(out, "return");
        } else if op == OP_CALL {
            let fidx, _ = decode_u32_leb(code, cursor);
            append_msg(out, "call func[");
            core::format_u64_dec(fidx, out);
            append_msg(out, "]");
        } else if op == OP_CALL_INDIRECT {
            let tidx, _ = decode_u32_leb(code, cursor);
            let _, _ = decode_u32_leb(code, cursor);
            append_msg(out, "call_indirect type=");
            core::format_u64_dec(tidx, out);
        } else if op == OP_DROP {
            append_msg(out, "drop");
        } else if op == OP_SELECT {
            append_msg(out, "select");
        } else if op == OP_LOCAL_GET {
            let lidx, _ = decode_u32_leb(code, cursor);
            append_msg(out, "local.get ");
            core::format_u64_dec(lidx, out);
        } else if op == OP_LOCAL_SET {
            let lidx, _ = decode_u32_leb(code, cursor);
            append_msg(out, "local.set ");
            core::format_u64_dec(lidx, out);
        } else if op == OP_LOCAL_TEE {
            let lidx, _ = decode_u32_leb(code, cursor);
            append_msg(out, "local.tee ");
            core::format_u64_dec(lidx, out);
        } else if op == OP_GLOBAL_GET {
            let gidx, _ = decode_u32_leb(code, cursor);
            append_msg(out, "global.get ");
            core::format_u64_dec(gidx, out);
        } else if op == OP_GLOBAL_SET {
            let gidx, _ = decode_u32_leb(code, cursor);
            append_msg(out, "global.set ");
            core::format_u64_dec(gidx, out);
        } else if op == OP_I32_LOAD {
            let _, _ = decode_u32_leb(code, cursor);
            let off, _ = decode_u32_leb(code, cursor);
            append_msg(out, "i32.load off=");
            core::format_u64_dec(off, out);
        } else if op == OP_I64_LOAD {
            let _, _ = decode_u32_leb(code, cursor);
            let off, _ = decode_u32_leb(code, cursor);
            append_msg(out, "i64.load off=");
            core::format_u64_dec(off, out);
        } else if op == OP_I32_STORE {
            let _, _ = decode_u32_leb(code, cursor);
            let off, _ = decode_u32_leb(code, cursor);
            append_msg(out, "i32.store off=");
            core::format_u64_dec(off, out);
        } else if op == OP_I64_STORE {
            let _, _ = decode_u32_leb(code, cursor);
            let off, _ = decode_u32_leb(code, cursor);
            append_msg(out, "i64.store off=");
            core::format_u64_dec(off, out);
        } else if op == OP_I32_CONST {
            let v, _ = decode_i32_leb(code, cursor);
            append_msg(out, "i32.const ");
            if v < 0 {
                append_msg(out, "-");
                core::format_u64_dec((0 - v) as! u64, out);
            } else {
                core::format_u64_dec(v as! u64, out);
            }
        } else if op == OP_I64_CONST {
            let v, _ = decode_i64_leb(code, cursor);
            append_msg(out, "i64.const ");
            if v < 0 {
                append_msg(out, "-");
                core::format_u64_dec((0 - v) as! u64, out);
            } else {
                core::format_u64_dec(v as! u64, out);
            }
        } else if op == OP_I32_EQZ { append_msg(out, "i32.eqz"); }
        else if op == OP_I32_EQ { append_msg(out, "i32.eq"); }
        else if op == OP_I32_NE { append_msg(out, "i32.ne"); }
        else if op == OP_I32_LT_S { append_msg(out, "i32.lt_s"); }
        else if op == OP_I32_LT_U { append_msg(out, "i32.lt_u"); }
        else if op == OP_I32_GT_S { append_msg(out, "i32.gt_s"); }
        else if op == OP_I32_GT_U { append_msg(out, "i32.gt_u"); }
        else if op == OP_I32_LE_S { append_msg(out, "i32.le_s"); }
        else if op == OP_I32_LE_U { append_msg(out, "i32.le_u"); }
        else if op == OP_I32_GE_S { append_msg(out, "i32.ge_s"); }
        else if op == OP_I32_GE_U { append_msg(out, "i32.ge_u"); }
        else if op == OP_I64_EQZ { append_msg(out, "i64.eqz"); }
        else if op == OP_I64_EQ { append_msg(out, "i64.eq"); }
        else if op == OP_I64_NE { append_msg(out, "i64.ne"); }
        else if op == OP_I64_LT_S { append_msg(out, "i64.lt_s"); }
        else if op == OP_I64_LT_U { append_msg(out, "i64.lt_u"); }
        else if op == OP_I64_GT_S { append_msg(out, "i64.gt_s"); }
        else if op == OP_I64_GT_U { append_msg(out, "i64.gt_u"); }
        else if op == OP_I64_LE_S { append_msg(out, "i64.le_s"); }
        else if op == OP_I64_LE_U { append_msg(out, "i64.le_u"); }
        else if op == OP_I64_GE_S { append_msg(out, "i64.ge_s"); }
        else if op == OP_I64_GE_U { append_msg(out, "i64.ge_u"); }
        else if op == OP_I32_ADD { append_msg(out, "i32.add"); }
        else if op == OP_I32_SUB { append_msg(out, "i32.sub"); }
        else if op == OP_I32_MUL { append_msg(out, "i32.mul"); }
        else if op == OP_I32_DIV_S { append_msg(out, "i32.div_s"); }
        else if op == OP_I32_DIV_U { append_msg(out, "i32.div_u"); }
        else if op == OP_I32_AND { append_msg(out, "i32.and"); }
        else if op == OP_I32_OR { append_msg(out, "i32.or"); }
        else if op == OP_I32_XOR { append_msg(out, "i32.xor"); }
        else if op == OP_I32_SHL { append_msg(out, "i32.shl"); }
        else if op == OP_I32_SHR_S { append_msg(out, "i32.shr_s"); }
        else if op == OP_I32_SHR_U { append_msg(out, "i32.shr_u"); }
        else if op == OP_I64_ADD { append_msg(out, "i64.add"); }
        else if op == OP_I64_SUB { append_msg(out, "i64.sub"); }
        else if op == OP_I64_MUL { append_msg(out, "i64.mul"); }
        else if op == OP_I64_DIV_S { append_msg(out, "i64.div_s"); }
        else if op == OP_I64_DIV_U { append_msg(out, "i64.div_u"); }
        else if op == OP_I64_AND { append_msg(out, "i64.and"); }
        else if op == OP_I64_OR { append_msg(out, "i64.or"); }
        else if op == OP_I64_XOR { append_msg(out, "i64.xor"); }
        else if op == OP_I64_SHL { append_msg(out, "i64.shl"); }
        else if op == OP_I64_SHR_S { append_msg(out, "i64.shr_s"); }
        else if op == OP_I64_SHR_U { append_msg(out, "i64.shr_u"); }
        else if op == OP_I64_ROTL { append_msg(out, "i64.rotl"); }
        else if op == OP_I64_ROTR { append_msg(out, "i64.rotr"); }
        else if op == OP_I32_WRAP_I64 { append_msg(out, "i32.wrap_i64"); }
        else if op == OP_I64_EXTEND_I32_S { append_msg(out, "i64.extend_i32_s"); }
        else if op == OP_I64_EXTEND_I32_U { append_msg(out, "i64.extend_i32_u"); }
        else if op == OP_PREFIX_FC {
            let sub_op, _ = decode_u32_leb(code, cursor);
            if sub_op == OP_FC_MEMORY_COPY {
                cursor += 2;
                append_msg(out, "memory.copy");
            } else if sub_op == OP_FC_MEMORY_FILL {
                cursor += 1;
                append_msg(out, "memory.fill");
            } else {
                append_msg(out, "0xFC subop=");
                core::format_u64_dec(sub_op, out);
            }
        } else if op == OP_PREFIX_FD {
            let sub_op, _ = decode_u32_leb(code, cursor);
            if sub_op == OP_SIMD_V128_LOAD {
                let _, _ = decode_u32_leb(code, cursor);
                let off, _ = decode_u32_leb(code, cursor);
                append_msg(out, "v128.load off=");
                core::format_u64_dec(off, out);
            } else if sub_op == OP_SIMD_V128_STORE {
                let _, _ = decode_u32_leb(code, cursor);
                let off, _ = decode_u32_leb(code, cursor);
                append_msg(out, "v128.store off=");
                core::format_u64_dec(off, out);
            } else if sub_op == OP_SIMD_V128_CONST {
                cursor += 16;
                append_msg(out, "v128.const");
            } else if sub_op == OP_SIMD_I8X16_SPLAT { append_msg(out, "i8x16.splat"); }
            else if sub_op == OP_SIMD_I8X16_EQ { append_msg(out, "i8x16.eq"); }
            else if sub_op == OP_SIMD_I8X16_NE { append_msg(out, "i8x16.ne"); }
            else if sub_op == OP_SIMD_I8X16_BITMASK { append_msg(out, "i8x16.bitmask"); }
            else if sub_op == OP_SIMD_I8X16_ADD { append_msg(out, "i8x16.add"); }
            else if sub_op == OP_SIMD_I8X16_SUB { append_msg(out, "i8x16.sub"); }
            else if sub_op == OP_SIMD_V128_AND { append_msg(out, "v128.and"); }
            else if sub_op == OP_SIMD_V128_OR { append_msg(out, "v128.or"); }
            else if sub_op == OP_SIMD_V128_XOR { append_msg(out, "v128.xor"); }
            else if sub_op == OP_SIMD_V128_NOT { append_msg(out, "v128.not"); }
            else if sub_op == OP_SIMD_V128_ANDNOT { append_msg(out, "v128.andnot"); }
            else {
                append_msg(out, "0xFD SIMD subop=");
                core::format_u64_dec(sub_op, out);
            }
        } else {
            append_msg(out, "0x");
            out.push(hex_chars[((op >> 4) & 0xF) as! i64]);
            out.push(hex_chars[(op & 0xF) as! i64]);
            skip_op_immediates(code, cursor, op);
        }

        append_msg(out, "\n");
        line_count += 1;
    }

    if cursor < code.len {
        append_msg(out, "  ... (truncated ");
        core::format_u64_dec((code.len - cursor) as! u64, out);
        append_msg(out, " bytes)\n");
    }
}

fn parse_pkt_command(s: ReplSession&, args: const u8[:], out: u8[..4096]&) -> bool {
    let t = trim_spaces(args);
    if t.len == 0 {
        append_msg(out, "Usage: :pkt <addr> <hex_or_string>");
        return false;
    }
    var space_idx: i64 = -1;
    for i in t.len {
        if t[i] == ' ' || t[i] == '\t' {
            space_idx = i;
            break;
        }
    }
    if space_idx <= 0 {
        append_msg(out, "Usage: :pkt <addr> <hex_or_string>");
        return false;
    }
    let addr_str = trim_spaces(t[0..space_idx]);
    var payload_str = trim_spaces(t[(space_idx + 1)..]);
    let addr, ok_a = parse_u64_str(addr_str);
    if !ok_a || addr >= 65536 {
        append_msg(out, "Invalid address (must be 0..65535)");
        return false;
    }

    var injected: u64 = 0;
    if payload_str.len >= 2 && payload_str[0] == '"' && payload_str[payload_str.len - 1] == '"' {
        let inner = payload_str[1..(payload_str.len - 1)];
        var i: i64 = 0;
        while i < inner.len {
            if addr + injected >= 65536 { break; }
            let b = inner[i];
            if b == '\\' && i + 1 < inner.len {
                let nb = inner[i + 1];
                if nb == 'r' { s.persistent_mem[(addr + injected) as! i64] = 13; i += 2; }
                else if nb == 'n' { s.persistent_mem[(addr + injected) as! i64] = 10; i += 2; }
                else if nb == 't' { s.persistent_mem[(addr + injected) as! i64] = 9; i += 2; }
                else if nb == '\\' { s.persistent_mem[(addr + injected) as! i64] = 92; i += 2; }
                else if nb == '"' { s.persistent_mem[(addr + injected) as! i64] = 34; i += 2; }
                else { s.persistent_mem[(addr + injected) as! i64] = nb; i += 2; }
            } else {
                s.persistent_mem[(addr + injected) as! i64] = b;
                i += 1;
            }
            injected += 1;
        }
    } else {
        if payload_str.len >= 2 && (payload_str[0] == '0' && (payload_str[1] == 'x' || payload_str[1] == 'X')) {
            payload_str = payload_str[2..];
        }
        var i: i64 = 0;
        while i + 1 < payload_str.len {
            if addr + injected >= 65536 { break; }
            var h0: u8 = 0;
            var h1: u8 = 0;
            let c0 = payload_str[i];
            let c1 = payload_str[i + 1];
            if c0 >= '0' && c0 <= '9' { h0 = c0 - '0'; }
            else if c0 >= 'a' && c0 <= 'f' { h0 = c0 - 'a' + 10; }
            else if c0 >= 'A' && c0 <= 'F' { h0 = c0 - 'A' + 10; }
            else { break; }

            if c1 >= '0' && c1 <= '9' { h1 = c1 - '0'; }
            else if c1 >= 'a' && c1 <= 'f' { h1 = c1 - 'a' + 10; }
            else if c1 >= 'A' && c1 <= 'F' { h1 = c1 - 'A' + 10; }
            else { break; }

            let byte_val = (h0 << 4) | h1;
            s.persistent_mem[(addr + injected) as! i64] = byte_val;
            injected += 1;
            i += 2;
        }
    }

    s.has_mem = true;
    append_msg(out, "Injected ");
    core::format_u64_dec(injected, out);
    append_msg(out, " bytes into memory at [0x");
    let hex_chars = "0123456789ABCDEF";
    out.push(hex_chars[((addr >> 12) & 0xF) as! i64]);
    out.push(hex_chars[((addr >> 8) & 0xF) as! i64]);
    out.push(hex_chars[((addr >> 4) & 0xF) as! i64]);
    out.push(hex_chars[(addr & 0xF) as! i64]);
    append_msg(out, "..+");
    core::format_u64_dec(injected, out);
    append_msg(out, "B]");
    return true;
}

fn format_simd_inspector(s: const ReplSession&, addr: u64, target_b: u8, out: u8[..4096]&) {
    if addr + 16 > 65536 {
        append_msg(out, "SIMD window exceeds memory limit (max 65520)");
        return;
    }
    let hex_chars = "0123456789ABCDEF";
    append_msg(out, "128-bit SIMD Window [0x");
    out.push(hex_chars[((addr >> 12) & 0xF) as! i64]);
    out.push(hex_chars[((addr >> 8) & 0xF) as! i64]);
    out.push(hex_chars[((addr >> 4) & 0xF) as! i64]);
    out.push(hex_chars[(addr & 0xF) as! i64]);
    append_msg(out, "..+16B] target=0x");
    out.push(hex_chars[((target_b >> 4) & 0xF) as! i64]);
    out.push(hex_chars[(target_b & 0xF) as! i64]);
    append_msg(out, " ('");
    if target_b >= 32 && target_b <= 126 { out.push(target_b); } else { out.push('?'); }
    append_msg(out, "'):\n");

    append_msg(out, "  Lanes: [ 0  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15]\n");
    append_msg(out, "  Hex:   [");
    for i: i64 in 0..16 {
        let b = s.persistent_mem[(addr + (i as! u64)) as! i64];
        out.push(hex_chars[((b >> 4) & 0xF) as! i64]);
        out.push(hex_chars[(b & 0xF) as! i64]);
        if i + 1 < 16 { out.push(' '); }
    }
    append_msg(out, "]\n");

    append_msg(out, "  ASCII: [ ");
    for i: i64 in 0..16 {
        let b = s.persistent_mem[(addr + (i as! u64)) as! i64];
        if b >= 32 && b <= 126 { out.push(b); } else { out.push('.'); }
        if i + 1 < 16 { append_msg(out, "  "); }
    }
    append_msg(out, "]\n");

    var bitmask: u32 = 0;
    var matches_count: u32 = 0;
    append_msg(out, "  Match: [ ");
    for i: i64 in 0..16 {
        let b = s.persistent_mem[(addr + (i as! u64)) as! i64];
        if b == target_b {
            out.push('*');
            bitmask |= (1 << (i as! u32));
            matches_count += 1;
        } else {
            out.push('.');
        }
        if i + 1 < 16 { append_msg(out, "  "); }
    }
    append_msg(out, "]\n");

    append_msg(out, "  SIMD bitmask: ");
    core::format_u64_dec(bitmask, out);
    append_msg(out, " (0x");
    out.push(hex_chars[((bitmask >> 12) & 0xF) as! i64]);
    out.push(hex_chars[((bitmask >> 8) & 0xF) as! i64]);
    out.push(hex_chars[((bitmask >> 4) & 0xF) as! i64]);
    out.push(hex_chars[(bitmask & 0xF) as! i64]);
    append_msg(out, ") -> ");
    core::format_u64_dec(matches_count, out);
    append_msg(out, " lane match(es)");
}

fn load_goose_file_to_session(s: ReplSession&, path: const u8[:], out: u8[..4096]&) -> bool {
    let clean_path = trim_spaces(path);
    if clean_path.len == 0 {
        append_msg(out, "Usage: :load <path_to_file.goose>");
        return false;
    }
    if !file_exists(clean_path) {
        append_msg(out, "File does not exist: '");
        append_msg(out, clean_path);
        append_msg(out, "'");
        return false;
    }

    var raw_src: u8[>..] = [];
    read_file(clean_path, raw_src);

    if raw_src.len == 0 {
        append_msg(out, "File is empty: '");
        append_msg(out, clean_path);
        append_msg(out, "'");
        return false;
    }

    var cleaned: u8[>..] = [];
    var i: i64 = 0;
    let n = raw_src.len;

    while i < n {
        if i == 0 && n >= 3 && raw_src[0] == 0xEF && raw_src[1] == 0xBB && raw_src[2] == 0xBF {
            i = 3;
            continue;
        }

        var line_end = i;
        while line_end < n && raw_src[line_end] != '\n' {
            line_end += 1;
        }

        let line = trim_spaces(raw_src[i..line_end]);
        if starts_with(line, "namespace ") || starts_with(line, "import ") {
            var has_semi = contains_str(line, ";");
            while !has_semi && line_end < n {
                line_end += 1;
                var next_line_end = line_end;
                while next_line_end < n && raw_src[next_line_end] != '\n' {
                    next_line_end += 1;
                }
                let extra = raw_src[line_end..next_line_end];
                if contains_str(extra, ";") {
                    has_semi = true;
                }
                line_end = next_line_end;
            }
        } else {
            for k in i..line_end {
                cleaned.push(raw_src[k]);
            }
            cleaned.push('\n');
        }

        i = line_end + 1;
    }

    if cleaned.len == 0 {
        append_msg(out, "No declarations found in '");
        append_msg(out, clean_path);
        append_msg(out, "'");
        return false;
    }

    var scan_idx: i64 = 0;
    var decl_count: i64 = 0;
    while scan_idx < cleaned.len {
        var next_nl = scan_idx;
        while next_nl < cleaned.len && cleaned[next_nl] != '\n' {
            next_nl += 1;
        }
        let cur_l = cleaned[scan_idx..next_nl];
        var dname: u8[..64] = [];
        if extract_decl_name(cur_l, dname) {
            let _ = remove_decl_from_source(s.decls_src, dname[..]);
            decl_count += 1;
        }
        scan_idx = next_nl + 1;
    }

    let saved_len = s.decls_src.len;

    for b in cleaned {
        if s.decls_src.len < s.decls_src.cap {
            s.decls_src.push(b);
        }
    }

    var test_src: u8[>..] = [];
    append_str_grow(test_src, s.decls_src[..]);
    build_session_globals_src(s, test_src);
    append_str_grow(test_src, "\nexport fn __repl_eval() -> i64 { return 0; }\n");

    let _, ok_comp = compile_goose_to_wasm(test_src[..]);

    append_msg(out, "Loaded '");
    append_msg(out, clean_path);
    append_msg(out, "' (");
    core::format_u64_dec(cleaned.len as! u64, out);
    append_msg(out, " bytes, ");
    core::format_u64_dec(decl_count as! u64, out);
    if ok_comp {
        append_msg(out, " decl(s) registered and typechecked)");
    } else {
        append_msg(out, " decl(s) registered for static analysis & crap audit)");
    }
    return true;
}

fn format_decls_list(s: const ReplSession&, out: u8[..4096]&) {
    append_msg(out, "Active session declarations:\n");
    var cursor: i64 = 0;
    var total_decls: i64 = 0;

    while cursor < s.decls_src.len {
        var next_nl = cursor;
        while next_nl < s.decls_src.len && s.decls_src[next_nl] != '\n' {
            next_nl += 1;
        }
        let line = trim_spaces(s.decls_src[cursor..next_nl]);
        var dname: u8[..64] = [];
        if extract_decl_name(line, dname) {
            var sig_end = line.len;
            for k in line.len {
                if line[k] == '{' || line[k] == ';' {
                    sig_end = k;
                    break;
                }
            }
            let sig = trim_spaces(line[0..sig_end]);
            append_msg(out, "  ");
            append_msg(out, sig);
            append_msg(out, "\n");
            total_decls += 1;
        }
        cursor = next_nl + 1;
    }

    if total_decls == 0 {
        out.clear();
        append_msg(out, "No user declarations defined in session.");
    }
}

fn undef_session_symbol(s: ReplSession&, name: const u8[:], out: u8[..4096]&) -> bool {
    let sym = trim_spaces(name);
    if sym.len == 0 {
        append_msg(out, "Usage: :undef <identifier>");
        return false;
    }

    var removed_var = false;
    let v_idx = find_repl_var(s, sym);
    if v_idx >= 0 {
        for i: i64 in v_idx..(s.vars.len - 1) {
            s.vars[i] = s.vars[i + 1];
        }
        if s.vars.len > 0 {
            let _ = s.vars.pop();
        }
        removed_var = true;
    }

    let removed_decl = remove_decl_from_source(s.decls_src, sym);

    if removed_var || removed_decl {
        append_msg(out, "Undefined '");
        append_msg(out, sym);
        append_msg(out, "' from session.");
        return true;
    }

    append_msg(out, "Symbol '");
    append_msg(out, sym);
    append_msg(out, "' not found in session.");
    return false;
}

fn analyze_session_crap(s: const ReplSession&, filter_fn: const u8[:], sim_cov: f64, out: u8[..4096]&) {
    let clean_filter = trim_spaces(filter_fn);

    append_msg(out, "G-CRAP Safety & Complexity Audit (simulated branch cov = ");
    let cov_pct = (sim_cov * 100.0) as! i64;
    core::format_u64_dec(cov_pct as! u64, out);
    append_msg(out, "%):\n");
    append_msg(out, "FUNCTION                                CC   EffCC   BCE   OVF   G-CRAP  ARCHETYPE\n");
    append_msg(out, "----------------------------------------------------------------------------------\n");

    var cursor: i64 = 0;
    var funcs_found: i64 = 0;

    while cursor < s.decls_src.len {
        var next_nl = cursor;
        while next_nl < s.decls_src.len && s.decls_src[next_nl] != '\n' {
            next_nl += 1;
        }
        let line = trim_spaces(s.decls_src[cursor..next_nl]);
        var dname: u8[..64] = [];
        let has_decl = extract_decl_name(line, dname);

        if has_decl && !starts_with(line, "extern ") && (contains_str(line, "fn ") || starts_with(line, "fn ")) {
            if clean_filter.len == 0 || dname[..] == clean_filter {
                var body_start = cursor;
                while body_start < s.decls_src.len && s.decls_src[body_start] != '{' {
                    body_start += 1;
                }
                var body_end = body_start;
                var brace_depth: i32 = 0;
                while body_end < s.decls_src.len {
                    if s.decls_src[body_end] == '{' { brace_depth += 1; }
                    else if s.decls_src[body_end] == '}' {
                        brace_depth -= 1;
                        if brace_depth == 0 {
                            body_end += 1;
                            break;
                        }
                    }
                    body_end += 1;
                }

                let body = s.decls_src[body_start..body_end];

                var cc: i64 = 1;
                var eff_cc: i64 = 1;
                var bce: i64 = 0;
                var ovf: i64 = 0;
                var guards: i64 = 0;
                var cur_depth: i64 = 0;

                var bi: i64 = 0;
                while bi < body.len {
                    let c = body[bi];
                    if c == '{' { cur_depth += 1; }
                    else if c == '}' && cur_depth > 0 { cur_depth -= 1; }
                    else if c == '[' {
                        let next_c = if bi + 1 < body.len { body[bi + 1] } else { 0 };
                        if next_c != ':' && next_c != '.' {
                            bce += 1;
                        }
                    } else if c == '+' || c == '-' || c == '*' {
                        let next_c = if bi + 1 < body.len { body[bi + 1] } else { 0 };
                        if next_c != '=' && next_c != '+' && next_c != '-' && next_c != '>' {
                            ovf += 1;
                        }
                    } else if c == '<' && bi + 1 < body.len && body[bi + 1] == '<' {
                        ovf += 1;
                        bi += 1;
                    }

                    let rest = body[bi..];
                    if starts_with(rest, "if ") { cc += 1; eff_cc += (cur_depth + 1); bi += 2; }
                    else if starts_with(rest, "while ") { cc += 1; eff_cc += (cur_depth + 1); bi += 5; }
                    else if starts_with(rest, "for ") { cc += 1; eff_cc += (cur_depth + 1); bi += 3; }
                    else if starts_with(rest, "loop ") { cc += 1; eff_cc += (cur_depth + 1); bi += 4; }
                    else if starts_with(rest, "match ") { cc += 1; eff_cc += (cur_depth + 1); bi += 5; }
                    else if starts_with(rest, "guard ") { cc += 1; eff_cc += 1; guards += 1; bi += 5; }
                    else if starts_with(rest, "&&") { cc += 1; eff_cc += 1; bi += 1; }
                    else if starts_with(rest, "||") { cc += 1; eff_cc += 1; bi += 1; }
                    else if starts_with(rest, "store_") || starts_with(rest, "load_") ||
                            starts_with(rest, "simd_v128_") {
                        bce += 1;
                    }

                    bi += 1;
                }

                let unproven_bce = if bce > guards { bce - guards } else { 0 };
                let uncov = if sim_cov <= 1.0 { 1.0 - sim_cov } else { 0.0 };
                let uncov_cubed = uncov * uncov * uncov;
                let r_struct = eff_cc * eff_cc * uncov_cubed;
                let r_safety = uncov * ((unproven_bce * 2.0) + (ovf * 0.5));
                let g_crap_val = (r_struct + r_safety) as! i64;

                append_msg(out, dname[..]);
                var pad_len = 36 - dname.len;
                if pad_len < 2 { pad_len = 2; }
                for _ in pad_len { out.push(' '); }

                var cc_buf: u8[..16] = [];
                core::format_u64_dec(cc as! u64, cc_buf);
                if cc_buf.len < 6 {
                    for _ in (6 - cc_buf.len) { out.push(' '); }
                }
                append_msg(out, cc_buf[..]);

                var eff_buf: u8[..16] = [];
                core::format_u64_dec(eff_cc as! u64, eff_buf);
                if eff_buf.len < 8 {
                    for _ in (8 - eff_buf.len) { out.push(' '); }
                }
                append_msg(out, eff_buf[..]);

                var bce_buf: u8[..16] = [];
                core::format_u64_dec(unproven_bce as! u64, bce_buf);
                if bce_buf.len < 6 {
                    for _ in (6 - bce_buf.len) { out.push(' '); }
                }
                append_msg(out, bce_buf[..]);

                var ovf_buf: u8[..16] = [];
                core::format_u64_dec(ovf as! u64, ovf_buf);
                if ovf_buf.len < 6 {
                    for _ in (6 - ovf_buf.len) { out.push(' '); }
                }
                append_msg(out, ovf_buf[..]);

                var gc_buf: u8[..16] = [];
                core::format_u64_dec(g_crap_val as! u64, gc_buf);
                if gc_buf.len < 9 {
                    for _ in (9 - gc_buf.len) { out.push(' '); }
                }
                append_msg(out, gc_buf[..]);
                append_msg(out, "  ");

                if unproven_bce > 0 && sim_cov < 0.8 {
                    append_msg(out, "PANIC_HAZARD\n");
                } else if g_crap_val >= 30 {
                    append_msg(out, "FUZZ_PRIORITY\n");
                } else if cc >= 15 {
                    append_msg(out, "VERIFIED_DISPATCH\n");
                } else if unproven_bce == 0 {
                    append_msg(out, "SAFE_PRIMITIVE\n");
                } else {
                    append_msg(out, "NORMAL_RISK\n");
                }

                funcs_found += 1;
            }
        }

        cursor = next_nl + 1;
    }

    if funcs_found == 0 {
        append_msg(out, "No matching functions found in session.");
    }
}

fn check_session_gate(s: const ReplSession&, max_gcrap: i64, max_eff_cc: i64, sim_cov: f64, out: u8[..4096]&) -> bool {
    var cursor: i64 = 0;
    var funcs_checked: i64 = 0;
    var violations: i64 = 0;

    append_msg(out, "CRAP & COMPLEXITY GATE EVALUATION:\n");
    append_msg(out, "  Max allowed G-CRAP: ");
    core::format_u64_dec(max_gcrap as! u64, out);
    append_msg(out, " | Max EffCC: ");
    core::format_u64_dec(max_eff_cc as! u64, out);
    append_msg(out, " | Simulated cov: ");
    let cov_pct = (sim_cov * 100.0) as! i64;
    core::format_u64_dec(cov_pct as! u64, out);
    append_msg(out, "%\n-----------------------------------------------------------------------\n");

    while cursor < s.decls_src.len {
        var next_nl = cursor;
        while next_nl < s.decls_src.len && s.decls_src[next_nl] != '\n' {
            next_nl += 1;
        }
        let line = trim_spaces(s.decls_src[cursor..next_nl]);
        var dname: u8[..64] = [];
        let has_decl = extract_decl_name(line, dname);

        if has_decl && !starts_with(line, "extern ") && (contains_str(line, "fn ") || starts_with(line, "fn ")) {
            var body_start = cursor;
            while body_start < s.decls_src.len && s.decls_src[body_start] != '{' {
                body_start += 1;
            }
            var body_end = body_start;
            var brace_depth: i32 = 0;
            while body_end < s.decls_src.len {
                if s.decls_src[body_end] == '{' { brace_depth += 1; }
                else if s.decls_src[body_end] == '}' {
                    brace_depth -= 1;
                    if brace_depth == 0 {
                        body_end += 1;
                        break;
                    }
                }
                body_end += 1;
            }

            let body = s.decls_src[body_start..body_end];

            var cc: i64 = 1;
            var eff_cc: i64 = 1;
            var bce: i64 = 0;
            var ovf: i64 = 0;
            var guards: i64 = 0;
            var cur_depth: i64 = 0;

            var bi: i64 = 0;
            while bi < body.len {
                let c = body[bi];
                if c == '{' { cur_depth += 1; }
                else if c == '}' && cur_depth > 0 { cur_depth -= 1; }
                else if c == '[' {
                    let next_c = if bi + 1 < body.len { body[bi + 1] } else { 0 };
                    if next_c != ':' && next_c != '.' {
                        bce += 1;
                    }
                } else if c == '+' || c == '-' || c == '*' {
                    let next_c = if bi + 1 < body.len { body[bi + 1] } else { 0 };
                    if next_c != '=' && next_c != '+' && next_c != '-' && next_c != '>' {
                        ovf += 1;
                    }
                } else if c == '<' && bi + 1 < body.len && body[bi + 1] == '<' {
                    ovf += 1;
                    bi += 1;
                }

                let rest = body[bi..];
                if starts_with(rest, "if ") { cc += 1; eff_cc += (cur_depth + 1); bi += 2; }
                else if starts_with(rest, "while ") { cc += 1; eff_cc += (cur_depth + 1); bi += 5; }
                else if starts_with(rest, "for ") { cc += 1; eff_cc += (cur_depth + 1); bi += 3; }
                else if starts_with(rest, "loop ") { cc += 1; eff_cc += (cur_depth + 1); bi += 4; }
                else if starts_with(rest, "match ") { cc += 1; eff_cc += (cur_depth + 1); bi += 5; }
                else if starts_with(rest, "guard ") { cc += 1; eff_cc += 1; guards += 1; bi += 5; }
                else if starts_with(rest, "&&") { cc += 1; eff_cc += 1; bi += 1; }
                else if starts_with(rest, "||") { cc += 1; eff_cc += 1; bi += 1; }
                else if starts_with(rest, "store_") || starts_with(rest, "load_") ||
                        starts_with(rest, "simd_v128_") {
                    bce += 1;
                }

                bi += 1;
            }

            let unproven_bce = if bce > guards { bce - guards } else { 0 };
            let uncov = if sim_cov <= 1.0 { 1.0 - sim_cov } else { 0.0 };
            let uncov_cubed = uncov * uncov * uncov;
            let r_struct = eff_cc * eff_cc * uncov_cubed;
            let r_safety = uncov * ((unproven_bce * 2.0) + (ovf * 0.5));
            let g_crap_val = (r_struct + r_safety) as! i64;

            var passed = true;
            if g_crap_val > max_gcrap || eff_cc > max_eff_cc {
                passed = false;
            }
            if unproven_bce > 0 && sim_cov < 0.8 {
                passed = false;
            }

            if passed {
                append_msg(out, "  [PASS] ");
            } else {
                append_msg(out, "  [FAIL] ");
                violations += 1;
            }
            append_msg(out, dname[..]);
            append_msg(out, " (G-CRAP: ");
            core::format_u64_dec(g_crap_val as! u64, out);
            append_msg(out, ", EffCC: ");
            core::format_u64_dec(eff_cc as! u64, out);
            append_msg(out, ", BCE: ");
            core::format_u64_dec(unproven_bce as! u64, out);
            append_msg(out, ")\n");

            funcs_checked += 1;
        }

        cursor = next_nl + 1;
    }

    if funcs_checked == 0 {
        append_msg(out, "No user functions found to gate.\n");
        return false;
    }

    if violations > 0 {
        append_msg(out, "GATE REJECTED: ");
        core::format_u64_dec(violations as! u64, out);
        append_msg(out, " function(s) violated complexity or safety thresholds.");
        return false;
    }

    append_msg(out, "GATE PASSED: all ");
    core::format_u64_dec(funcs_checked as! u64, out);
    append_msg(out, " function(s) satisfy G-CRAP <= ");
    core::format_u64_dec(max_gcrap as! u64, out);
    append_msg(out, " and EffCC <= ");
    core::format_u64_dec(max_eff_cc as! u64, out);
    append_msg(out, ".");
    return true;
}

fn run_bench_eval(s: ReplSession&, args: const u8[:], out: u8[..4096]&) -> bool {
    let t = trim_spaces(args);
    if t.len == 0 {
        append_msg(out, "Usage: :bench <fn(args...)|expr> [iterations]");
        return false;
    }

    var iters: i64 = 10000;
    var target = t;

    var last_space: i64 = -1;
    for i in t.len {
        if t[i] == ' ' || t[i] == '\t' {
            last_space = i;
        }
    }
    if last_space > 0 {
        let possible_iters_str = trim_spaces(t[(last_space + 1)..]);
        let parsed_i, ok_i = parse_u64_str(possible_iters_str);
        if ok_i && parsed_i > 0 {
            iters = parsed_i as! i64;
            target = trim_spaces(t[0..last_space]);
        }
    }

    var open_p: i64 = -1;
    for i in target.len {
        if target[i] == '(' {
            open_p = i;
            break;
        }
    }

    var executed_direct = false;
    var vm_val: i64 = 0;
    var jit_val: i64 = 0;
    var vm_dur_ns: u64 = 0;
    var jit_dur_ns: u64 = 0;

    if open_p > 0 && target.len > open_p + 1 && target[target.len - 1] == ')' {
        let fn_name = trim_spaces(target[0..open_p]);
        let args_str = trim_spaces(target[(open_p + 1)..(target.len - 1)]);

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

        var dummy_src: u8[>..] = [];
        append_str_grow(dummy_src, s.decls_src[..]);
        build_session_globals_src(s, dummy_src);
        append_str_grow(dummy_src, "export fn __repl_eval() -> i64 { return 0; }\n");

        let wasm_bytes, ok_comp = compile_goose_to_wasm(dummy_src[..]);
        if ok_comp {
            let mod, ok_m = parse_module(wasm_bytes[..]);
            if ok_m == WasmError.Ok {
                let exp, found = find_export(mod, fn_name);
                if found && exp.kind == ExternalKind.Function && exp.index >= mod.import_func_count {
                    let internal_idx = (exp.index - mod.import_func_count) as! i64;
                    let fbody = mod.funcs[internal_idx];
                    let type_idx = fbody.type_idx;
                    let p_count = mod.types[type_idx].params.len as! u32;
                    let x64_buf, ok_jit = compile_wasm_to_x64(fbody.code, p_count, 0, true);
                    if ok_jit {
                        executed_direct = true;

                        var vm = new_vm(mod);
                        if s.has_mem {
                            for i: i64 in 2048..65536 { vm.mem.bytes[i] = s.persistent_mem[i]; }
                        }
                        for i in s.vars.len {
                            if i < vm.globals_count { vm.globals[i] = val_i64(s.vars[i].val); }
                        }

                        let t_vm0 = core::monotonic_now().nanos;
                        for _ in iters {
                            while vm.vs.top > 0 { let _ = pop(vm.vs); }
                            if p_count >= 1 { let _ = push(vm.vs, val_i64(arg0)); }
                            if p_count >= 2 { let _ = push(vm.vs, val_i64(arg1)); }
                            let _ = execute_function(vm, exp.index);
                            if vm.vs.top > 0 {
                                let v, _ = pop(vm.vs);
                                vm_val = as_i64(v);
                            }
                        }
                        let t_vm1 = core::monotonic_now().nanos;
                        vm_dur_ns = t_vm1 - t_vm0;

                        let t_jit0 = core::monotonic_now().nanos;
                        for _ in iters {
                            jit_val = native_jit_exec(x64_buf.bytes[..], arg0, arg1);
                        }
                        let t_jit1 = core::monotonic_now().nanos;
                        jit_dur_ns = t_jit1 - t_jit0;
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
        append_str_grow(src, target);
        append_str_grow(src, "); }\n");

        let wasm_bytes, ok_comp = compile_goose_to_wasm(src[..]);
        if !ok_comp {
            append_msg(out, "Compilation failed for benchmark target");
            return false;
        }

        let mod, ok_m = parse_module(wasm_bytes[..]);
        if ok_m != WasmError.Ok {
            append_msg(out, "Module validation failed");
            return false;
        }

        let exp, found = find_export(mod, "__repl_eval");
        if !found {
            append_msg(out, "Benchmark entrypoint not found");
            return false;
        }

        var vm = new_vm(mod);
        if s.has_mem {
            for i: i64 in 2048..65536 { vm.mem.bytes[i] = s.persistent_mem[i]; }
        }
        for i in s.vars.len {
            if i < vm.globals_count { vm.globals[i] = val_i64(s.vars[i].val); }
        }

        let t_vm0 = core::monotonic_now().nanos;
        for _ in iters {
            while vm.vs.top > 0 { let _ = pop(vm.vs); }
            let _ = execute_function(vm, exp.index);
            if vm.vs.top > 0 {
                let v, _ = pop(vm.vs);
                vm_val = as_i64(v);
            }
        }
        let t_vm1 = core::monotonic_now().nanos;
        vm_dur_ns = t_vm1 - t_vm0;

        let internal_idx = (exp.index - mod.import_func_count) as! i64;
        let code = mod.funcs[internal_idx].code;
        let x64_buf, ok_jit = compile_wasm_to_x64(code, 0, 0, true);
        if !ok_jit {
            append_msg(out, "x86_64 JIT compilation failed");
            return false;
        }

        let t_jit0 = core::monotonic_now().nanos;
        for _ in iters {
            jit_val = native_jit_exec(x64_buf.bytes[..], 0, 0);
        }
        let t_jit1 = core::monotonic_now().nanos;
        jit_dur_ns = t_jit1 - t_jit0;
    }

    let vm_ns_per_op = if iters > 0 { vm_dur_ns / (iters as! u64) } else { 0 };
    let jit_ns_per_op = if iters > 0 { jit_dur_ns / (iters as! u64) } else { 0 };
    let speedup = if jit_dur_ns > 0 { vm_dur_ns / (jit_dur_ns as f64) } else { 1.0 };

    append_msg(out, "Microbenchmark: '");
    append_msg(out, target);
    append_msg(out, "' (");
    core::format_u64_dec(iters as! u64, out);
    append_msg(out, " iterations):\n");

    append_msg(out, "  Wasm VM:    ");
    core::format_u64_dec(vm_dur_ns / 1000, out);
    append_msg(out, " us (");
    core::format_u64_dec(vm_ns_per_op, out);
    append_msg(out, " ns/op) -> result: ");
    if vm_val < 0 {
        append_msg(out, "-");
        core::format_u64_dec((0 - vm_val) as! u64, out);
    } else {
        core::format_u64_dec(vm_val as! u64, out);
    }
    append_msg(out, "\n");

    append_msg(out, "  x86_64 JIT: ");
    core::format_u64_dec(jit_dur_ns / 1000, out);
    append_msg(out, " us (");
    core::format_u64_dec(jit_ns_per_op, out);
    append_msg(out, " ns/op) -> result: ");
    if jit_val < 0 {
        append_msg(out, "-");
        core::format_u64_dec((0 - jit_val) as! u64, out);
    } else {
        core::format_u64_dec(jit_val as! u64, out);
    }
    append_msg(out, "\n");

    append_msg(out, "  Speedup:    ");
    let speedup_int = speedup as! i64;
    let speedup_frac = ((speedup * 10.0) as! i64) % 10;
    core::format_u64_dec(speedup_int as! u64, out);
    out.push('.');
    core::format_u64_dec(speedup_frac as! u64, out);
    append_msg(out, "x faster on CPU\n");

    append_msg(out, "  Parity:     ");
    if vm_val == jit_val {
        append_msg(out, "BIT-EXACT MATCH (0 deviation)");
    } else {
        append_msg(out, "MISMATCH");
    }

    return true;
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

fn is_session_decl(s: const ReplSession&, name: const u8[:]) -> bool {
    var cursor: i64 = 0;
    while cursor < s.decls_src.len {
        var next_nl = cursor;
        while next_nl < s.decls_src.len && s.decls_src[next_nl] != '\n' {
            next_nl += 1;
        }
        let line = trim_spaces(s.decls_src[cursor..next_nl]);
        var dname: u8[..64] = [];
        if extract_decl_name(line, dname) {
            if dname[..] == name {
                return true;
            }
        }
        cursor = next_nl + 1;
    }
    return false;
}

fn is_known_callee(s: const ReplSession&, name: const u8[:]) -> bool {
    if is_session_decl(s, name) { return true; }
    if name == "i8" || name == "i16" || name == "i32" || name == "i64" ||
       name == "u8" || name == "u16" || name == "u32" || name == "u64" ||
       name == "f32" || name == "f64" || name == "bool" {
        return true;
    }
    if name == "if" || name == "while" || name == "for" || name == "match" ||
       name == "guard" || name == "loop" {
        return true;
    }
    if name == "print" || name == "assert" || name == "panic" ||
       name == "load_u8" || name == "load_u16" || name == "load_u32" || name == "load_u64" ||
       name == "store_u8" || name == "store_u16" || name == "store_u32" || name == "store_u64" ||
       name == "memory_copy" || name == "memory_fill" ||
       name == "rotl32" || name == "rotr32" || name == "clz32" || name == "ctz32" || name == "popcnt32" {
        return true;
    }
    if starts_with(name, "simd_") { return true; }
    return false;
}

fn check_unresolved_callee(s: const ReplSession&, line: const u8[:], err_callee: u8[..64]&) -> bool {
    var i: i64 = 0;
    while i < line.len {
        if line[i] == '(' {
            var id_end = i;
            while id_end > 0 && (line[id_end - 1] == ' ' || line[id_end - 1] == '\t') {
                id_end -= 1;
            }
            var id_start = id_end;
            while id_start > 0 {
                let c = line[id_start - 1];
                let is_ident_char = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
                if !is_ident_char { break; }
                id_start -= 1;
            }
            if id_end > id_start {
                let callee = line[id_start..id_end];
                if !is_known_callee(s, callee) {
                    err_callee.clear();
                    for b in callee { if err_callee.len < err_callee.cap { err_callee.push(b); } }
                    return true;
                }
            }
        }
        i += 1;
    }
    return false;
}

// Evaluates a single line or command in the REPL session
recursive fn repl_eval_line(s: ReplSession&, raw_line: const u8[:]) -> ReplResult {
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
            append_msg(res.msg, "Gosling Systems & Security Analysis REPL commands:\n");
            append_msg(res.msg, "  :load <file.goose>       Load & hot-reload .goose declarations\n");
            append_msg(res.msg, "  :decls                   List active session functions & types\n");
            append_msg(res.msg, "  :undef <name>            Remove variable or declaration from session\n");
            append_msg(res.msg, "  :crap [fn] [cov]         G-CRAP & CC safety analysis (goose-crap)\n");
            append_msg(res.msg, "  :gate [max_gcrap] [cov]  Hard reject if any function exceeds thresholds\n");
            append_msg(res.msg, "  :assert <expr> == <exp>  Evaluate & assert result, fail on trap/mismatch\n");
            append_msg(res.msg, "  :pkt <addr> <hex|str>    Inject raw packet / HTTP wire to memory\n");
            append_msg(res.msg, "  :simd <addr> [byte]      128-bit SIMD lane inspection (goose-wing)\n");
            append_msg(res.msg, "  :bench <expr> [iters]    Benchmark Wasm VM vs native x86_64 JIT\n");
            append_msg(res.msg, "  :vars                    List active session variables\n");
            append_msg(res.msg, "  :sockets                 List active virtual L4 sockets\n");
            append_msg(res.msg, "  :mem [addr] [len]        Hex & ASCII dump of linear memory\n");
            append_msg(res.msg, "  :wasm <fn|expr>          Disassemble W3C Wasm bytecode (0xFD SIMD)\n");
            append_msg(res.msg, "  :jit <fn|expr>           Disassemble x86_64 JIT machine code\n");
            append_msg(res.msg, "  :reset                   Reset session declarations & memory\n");
            append_msg(res.msg, "  :quit                    Exit the REPL");
            return res;
        }
        if line == ":decls" {
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            format_decls_list(s, res.msg);
            return res;
        }
        if starts_with(line, ":undef ") {
            let sym = trim_spaces(line[7..]);
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            let ok = undef_session_symbol(s, sym, res.msg);
            if !ok { res.outcome = ReplOutcome.CompileError; }
            return res;
        }
        if starts_with(line, ":load ") {
            let path = trim_spaces(line[6..]);
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            let ok = load_goose_file_to_session(s, path, res.msg);
            if !ok { res.outcome = ReplOutcome.CompileError; }
            return res;
        }
        if line == ":gate" || starts_with(line, ":gate ") {
            var max_gcrap: i64 = 25;
            var max_eff_cc: i64 = 15;
            var sim_cov: f64 = 0.85;

            if starts_with(line, ":gate ") {
                let rest = trim_spaces(line[6..]);
                var space_pos: i64 = -1;
                for i in rest.len {
                    if rest[i] == ' ' || rest[i] == '\t' {
                        space_pos = i;
                        break;
                    }
                }
                if space_pos > 0 {
                    let gc_str = trim_spaces(rest[0..space_pos]);
                    let cov_str = trim_spaces(rest[(space_pos + 1)..]);
                    let p_gc, ok_gc = parse_u64_str(gc_str);
                    if ok_gc { max_gcrap = p_gc as! i64; }
                    let p_cv, ok_cv = parse_f64_simple(cov_str);
                    if ok_cv { sim_cov = p_cv; }
                } else if rest.len > 0 {
                    let p_gc, ok_gc = parse_u64_str(rest);
                    if ok_gc { max_gcrap = p_gc as! i64; }
                }
            }

            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            let ok = check_session_gate(s, max_gcrap, max_eff_cc, sim_cov, res.msg);
            if !ok { res.outcome = ReplOutcome.CompileError; }
            return res;
        }
        if starts_with(line, ":assert ") {
            let expr_arg = trim_spaces(line[8..]);
            var eq_idx: i64 = -1;
            if expr_arg.len >= 2 {
                for i in expr_arg.len - 1 {
                    if expr_arg[i] == '=' && expr_arg[i + 1] == '=' {
                        eq_idx = i;
                        break;
                    }
                }
            }

            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            if eq_idx > 0 {
                let lhs = trim_spaces(expr_arg[0..eq_idx]);
                let rhs = trim_spaces(expr_arg[(eq_idx + 2)..]);
                let r_lhs = repl_eval_line(s, lhs);
                let r_rhs = repl_eval_line(s, rhs);
                if r_lhs.outcome != ReplOutcome.Value || r_rhs.outcome != ReplOutcome.Value {
                    res.outcome = ReplOutcome.CompileError;
                    append_msg(res.msg, "ASSERTION FAILED: expression evaluation error");
                    return res;
                }
                if r_lhs.int_val != r_rhs.int_val {
                    res.outcome = ReplOutcome.CompileError;
                    append_msg(res.msg, "ASSERTION FAILED: ");
                    append_msg(res.msg, lhs);
                    append_msg(res.msg, " evaluated to ");
                    if r_lhs.int_val < 0 {
                        append_msg(res.msg, "-");
                        core::format_u64_dec((0 - r_lhs.int_val) as! u64, res.msg);
                    } else {
                        core::format_u64_dec(r_lhs.int_val as! u64, res.msg);
                    }
                    append_msg(res.msg, ", expected ");
                    if r_rhs.int_val < 0 {
                        append_msg(res.msg, "-");
                        core::format_u64_dec((0 - r_rhs.int_val) as! u64, res.msg);
                    } else {
                        core::format_u64_dec(r_rhs.int_val as! u64, res.msg);
                    }
                    return res;
                }
                res.int_val = 1;
                append_msg(res.msg, "ASSERTION PASSED: ");
                append_msg(res.msg, expr_arg);
                return res;
            } else {
                let r_eval = repl_eval_line(s, expr_arg);
                if r_eval.outcome != ReplOutcome.Value || r_eval.int_val == 0 {
                    res.outcome = ReplOutcome.CompileError;
                    append_msg(res.msg, "ASSERTION FAILED: ");
                    append_msg(res.msg, expr_arg);
                    append_msg(res.msg, " evaluated to falsy");
                    return res;
                }
                res.int_val = 1;
                append_msg(res.msg, "ASSERTION PASSED: ");
                append_msg(res.msg, expr_arg);
                return res;
            }
        }
        if line == ":crap" || starts_with(line, ":crap ") {
            var sim_cov: f64 = 0.0;
            var filter_fn: u8[..64] = [];
            if starts_with(line, ":crap ") {
                let rest = trim_spaces(line[6..]);
                var space_pos: i64 = -1;
                for i in rest.len {
                    if rest[i] == ' ' || rest[i] == '\t' {
                        space_pos = i;
                        break;
                    }
                }
                if space_pos > 0 {
                    let fname_part = trim_spaces(rest[0..space_pos]);
                    for b in fname_part { if filter_fn.len < filter_fn.cap { filter_fn.push(b); } }
                    let cov_str = trim_spaces(rest[(space_pos + 1)..]);
                    let parsed_cov, ok_c = parse_f64_simple(cov_str);
                    if ok_c { sim_cov = parsed_cov; }
                } else if rest.len > 0 {
                    for b in rest { if filter_fn.len < filter_fn.cap { filter_fn.push(b); } }
                }
            }
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            analyze_session_crap(s, filter_fn[..], sim_cov, res.msg);
            return res;
        }
        if starts_with(line, ":pkt ") {
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            let ok = parse_pkt_command(s, line[5..], res.msg);
            if !ok { res.outcome = ReplOutcome.CompileError; }
            return res;
        }
        if line == ":simd" || starts_with(line, ":simd ") {
            var addr: u64 = 2048;
            var target_b: u8 = 47; // default ASCII '/'
            if starts_with(line, ":simd ") {
                let args_part = trim_spaces(line[6..]);
                var space_pos: i64 = -1;
                for i in args_part.len {
                    if args_part[i] == ' ' || args_part[i] == '\t' {
                        space_pos = i;
                        break;
                    }
                }
                if space_pos > 0 {
                    let addr_str = trim_spaces(args_part[0..space_pos]);
                    let byte_str = trim_spaces(args_part[(space_pos + 1)..]);
                    let parsed_a, ok_a = parse_u64_str(addr_str);
                    if ok_a { addr = parsed_a; }
                    let parsed_b, ok_b = parse_u64_str(byte_str);
                    if ok_b { target_b = (parsed_b & 0xFF) as u8; }
                } else if args_part.len > 0 {
                    let parsed_a, ok_a = parse_u64_str(args_part);
                    if ok_a { addr = parsed_a; }
                }
            }
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            format_simd_inspector(s, addr, target_b, res.msg);
            return res;
        }
        if starts_with(line, ":bench ") {
            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
            let ok = run_bench_eval(s, line[7..], res.msg);
            if !ok { res.outcome = ReplOutcome.CompileError; }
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
            let input = trim_spaces(line[6..]);

            var dummy_src: u8[>..] = [];
            append_str_grow(dummy_src, s.decls_src[..]);
            build_session_globals_src(s, dummy_src);
            append_str_grow(dummy_src, "export fn __repl_eval() -> i64 { return 0; }\n");

            let wasm_bytes, ok_comp = compile_goose_to_wasm(dummy_src[..]);
            if ok_comp {
                let mod, ok_m = parse_module(wasm_bytes[..]);
                if ok_m == WasmError.Ok {
                    let exp, found = find_export(mod, input);
                    if found && exp.kind == ExternalKind.Function && exp.index >= mod.import_func_count {
                        let internal_idx = (exp.index - mod.import_func_count) as! i64;
                        let fn_code = mod.funcs[internal_idx].code;
                        var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
                        append_msg(res.msg, "Wasm Bytecode for '");
                        append_msg(res.msg, input);
                        append_msg(res.msg, "' (");
                        core::format_u64_dec(fn_code.len as! u64, res.msg);
                        append_msg(res.msg, " bytes):\n");
                        disassemble_wasm_to_msg(fn_code, res.msg);
                        return res;
                    }
                }
            }

            var src: u8[>..] = [];
            append_str_grow(src, s.decls_src[..]);
            build_session_globals_src(s, src);
            append_str_grow(src, "export fn __repl_eval() -> i64 { return (");
            append_str_grow(src, input);
            append_str_grow(src, "); }\n");

            let wasm_eval, ok_eval = compile_goose_to_wasm(src[..]);
            if !ok_eval {
                var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                append_msg(res.msg, "Wasm compilation failed for expression");
                return res;
            }
            let mod_eval, ok_m2 = parse_module(wasm_eval[..]);
            if ok_m2 != WasmError.Ok {
                var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
                append_msg(res.msg, "Module parsing failed");
                return res;
            }
            let exp, found = find_export(mod_eval, "__repl_eval");
            if found && exp.index >= mod_eval.import_func_count {
                let internal_idx = (exp.index - mod_eval.import_func_count) as! i64;
                let fn_code = mod_eval.funcs[internal_idx].code;
                var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: 0, msg: [] };
                append_msg(res.msg, "Wasm Bytecode for '");
                append_msg(res.msg, input);
                append_msg(res.msg, "' (");
                core::format_u64_dec(fn_code.len as! u64, res.msg);
                append_msg(res.msg, " bytes):\n");
                disassemble_wasm_to_msg(fn_code, res.msg);
                return res;
            }

            var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
            append_msg(res.msg, "Failed to extract bytecode for '");
            append_msg(res.msg, input);
            append_msg(res.msg, "'");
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
            var vm_res: i64 = 0;
            var code_size: i64 = 0;
            var hex_prefix: u8[..64] = [];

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

                var dummy_src: u8[>..] = [];
                append_str_grow(dummy_src, s.decls_src[..]);
                build_session_globals_src(s, dummy_src);
                append_str_grow(dummy_src, "export fn __repl_eval() -> i64 { return 0; }\n");

                let wasm_bytes, ok_comp = compile_goose_to_wasm(dummy_src[..]);
                if ok_comp {
                    let mod, ok_m = parse_module(wasm_bytes[..]);
                    if ok_m == WasmError.Ok {
                        let exp, found = find_export(mod, fn_name);
                        if found && exp.kind == ExternalKind.Function && exp.index >= mod.import_func_count {
                            let internal_idx = (exp.index - mod.import_func_count) as! i64;
                            let fbody = mod.funcs[internal_idx];
                            let type_idx = fbody.type_idx;
                            let p_count = mod.types[type_idx].params.len as! u32;
                            let x64_buf, ok_jit = compile_wasm_to_x64(fbody.code, p_count, 0, true);
                            if ok_jit {
                                cpu_res = native_jit_exec(x64_buf.bytes[..], arg0, arg1);
                                code_size = x64_buf.bytes.len;

                                let hex_chars = "0123456789ABCDEF";
                                let limit = if x64_buf.bytes.len < 16 { x64_buf.bytes.len } else { 16 };
                                for i in limit {
                                    let b = x64_buf.bytes[i];
                                    hex_prefix.push(hex_chars[((b >> 4) & 0x0F) as! i64]);
                                    hex_prefix.push(hex_chars[(b & 0x0F) as! i64]);
                                    hex_prefix.push(' ');
                                }

                                executed_direct = true;

                                var vm = new_vm(mod);
                                if s.has_mem {
                                    for i: i64 in 2048..65536 { vm.mem.bytes[i] = s.persistent_mem[i]; }
                                }
                                for i in s.vars.len {
                                    if i < vm.globals_count { vm.globals[i] = val_i64(s.vars[i].val); }
                                }
                                if p_count >= 1 { let _ = push(vm.vs, val_i64(arg0)); }
                                if p_count >= 2 { let _ = push(vm.vs, val_i64(arg1)); }
                                let _ = execute_function(vm, exp.index);
                                if vm.vs.top > 0 {
                                    let v, _ = pop(vm.vs);
                                    vm_res = as_i64(v);
                                }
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

                let hex_chars = "0123456789ABCDEF";
                let limit = if x64_buf.bytes.len < 16 { x64_buf.bytes.len } else { 16 };
                for i in limit {
                    let b = x64_buf.bytes[i];
                    hex_prefix.push(hex_chars[((b >> 4) & 0x0F) as! i64]);
                    hex_prefix.push(hex_chars[(b & 0x0F) as! i64]);
                    hex_prefix.push(' ');
                }

                var vm = new_vm(mod);
                if s.has_mem {
                    for i: i64 in 2048..65536 { vm.mem.bytes[i] = s.persistent_mem[i]; }
                }
                for i in s.vars.len {
                    if i < vm.globals_count { vm.globals[i] = val_i64(s.vars[i].val); }
                }
                let _ = execute_function(vm, exp.index);
                if vm.vs.top > 0 {
                    let v, _ = pop(vm.vs);
                    vm_res = as_i64(v);
                }
            }

            var res = ReplResult { outcome: ReplOutcome.CommandResult, int_val: cpu_res, msg: [] };
            append_msg(res.msg, "JIT x86_64 machine code (");
            core::format_u64_dec(code_size as! u64, res.msg);
            append_msg(res.msg, " bytes):\n  Hex: ");
            append_msg(res.msg, hex_prefix[..]);
            if code_size > 16 { append_msg(res.msg, "..."); }
            append_msg(res.msg, "\n  Native CPU Result: ");
            if cpu_res < 0 {
                append_msg(res.msg, "-");
                core::format_u64_dec((0 - cpu_res) as! u64, res.msg);
            } else {
                core::format_u64_dec(cpu_res as! u64, res.msg);
            }
            append_msg(res.msg, "\n  VM/JIT Parity:     ");
            if cpu_res == vm_res {
                append_msg(res.msg, "BIT-EXACT MATCH (0 divergence)");
            } else {
                append_msg(res.msg, "MISMATCH");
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
            let raw_var_name = trim_spaces(after_kw[0..eq_pos]);
            var var_name_len = raw_var_name.len;
            for i in raw_var_name.len {
                if raw_var_name[i] == ':' || raw_var_name[i] == ' ' || raw_var_name[i] == '\t' {
                    var_name_len = i;
                    break;
                }
            }
            let var_name = trim_spaces(raw_var_name[0..var_name_len]);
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

    var bad_callee: u8[..64] = [];
    if check_unresolved_callee(s, clean_line, bad_callee) {
        var res = ReplResult { outcome: ReplOutcome.CompileError, int_val: 0, msg: [] };
        append_msg(res.msg, "Undefined function or symbol: '");
        append_msg(res.msg, bad_callee[..]);
        append_msg(res.msg, "'");
        return res;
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

// Executes a batch .repl script or inline commands.
// Returns true if all lines succeed; false if any command produces an error or trap.
fn run_repl_script(s: ReplSession&, script_src: const u8[:], out_log: u8[>..]&) -> bool {
    var cursor: i64 = 0;
    var acc: u8[>..] = [];
    var open_braces: i32 = 0;
    let n = script_src.len;

    while cursor < n {
        var next_nl = cursor;
        while next_nl < n && script_src[next_nl] != '\n' {
            next_nl += 1;
        }
        let raw_line = trim_spaces(script_src[cursor..next_nl]);
        cursor = next_nl + 1;

        if open_braces == 0 && (raw_line.len == 0 || starts_with(raw_line, "#") || starts_with(raw_line, "//")) {
            continue;
        }

        for b in raw_line {
            if b == '{' { open_braces += 1; }
            else if b == '}' && open_braces > 0 { open_braces -= 1; }
        }

        append_str_grow(acc, raw_line);
        append_str_grow(acc, "\n");

        if open_braces > 0 {
            continue;
        }

        let cmd = trim_spaces(acc[..]);
        let res = repl_eval_line(s, cmd);

        if res.outcome == ReplOutcome.CompileError || res.outcome == ReplOutcome.RuntimeTrap {
            append_str_grow(out_log, "SCRIPT ERROR at: '");
            append_str_grow(out_log, cmd);
            append_str_grow(out_log, "' -> ");
            append_str_grow(out_log, res.msg[..]);
            append_str_grow(out_log, "\n");
            return false;
        }

        if res.msg.len > 0 {
            append_str_grow(out_log, res.msg[..]);
            append_str_grow(out_log, "\n");
        } else if res.outcome == ReplOutcome.Value {
            append_str_grow(out_log, "=> ");
            var num_buf: u8[..32] = [];
            core::format_u64_dec(res.int_val as! u64, num_buf);
            append_str_grow(out_log, num_buf[..]);
            append_str_grow(out_log, "\n");
        }
        acc.clear();
    }

    return true;
}

// Executes a batch .repl script from disk.
fn run_repl_script_file(s: ReplSession&, path: const u8[:], out_log: u8[>..]&) -> bool {
    let clean_path = trim_spaces(path);
    if !file_exists(clean_path) {
        append_str_grow(out_log, "Script file not found: '");
        append_str_grow(out_log, clean_path);
        append_str_grow(out_log, "'\n");
        return false;
    }
    var script_src: u8[>..] = [];
    read_file(clean_path, script_src);
    return run_repl_script(s, script_src[..], out_log);
}
