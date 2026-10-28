// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Verification suite for Goose-to-WebAssembly Compiler (compiler/*.goose).
// Validates end-to-end lexing, AST construction, code emission and execution in gosling VM.
import std;
import core from "..";
import gosling from "..";

fn test_lexer_and_tokens(t: core::T&) {
    t.run("Lexer tokenizes identifiers, keywords, literals, and comments") { sub =>
        let src = "fn add(a: i32, b: i32) -> i32 { // line comment\n /* nested /* comment */ */ return a + b; }";
        var lex = gosling::new_lexer(src);
        var count = 0;
        while true {
            let tok = gosling::next_token(lex);
            if tok.kind == gosling::TokenKind.Eof {
                break;
            }
            count += 1;
        }
        sub.assert_true(count > 10, "token count should be > 10");
    };

    t.run("Keyword and operator recognitions") { sub =>
        let kw_fn = gosling::lookup_keyword("fn");
        sub.assert_eq(kw_fn, gosling::TokenKind.KwFn, "'fn' recognized as KwFn");
        let kw_guard = gosling::lookup_keyword("guard");
        sub.assert_eq(kw_guard, gosling::TokenKind.KwGuard, "'guard' recognized as KwGuard");
        let kw_defer = gosling::lookup_keyword("defer");
        sub.assert_eq(kw_defer, gosling::TokenKind.KwDefer, "'defer' recognized as KwDefer");
    };
}

fn test_e2e_arithmetic(t: core::T&) {
    t.run("Binary addition of two i32 parameters") { sub =>
        let src = "fn add(a: i32, b: i32) -> i32 { return a + b; }";
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");
        sub.assert_true(wasm_bytes.len > 0, "non-empty bytecode generated");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");
        sub.assert_eq(mod.funcs.len, 1, "exactly 1 function emitted");

        var vm = gosling::new_vm(mod);
        let _t1 = gosling::push(vm.vs, gosling::val_i32(15));
        let _t2 = gosling::push(vm.vs, gosling::val_i32(27));
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "add(15, 27) executed without trap");
        sub.assert_eq(vm.vs.top, 1, "value stack contains 1 result");

        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 42, "15 + 27 == 42");
    };

    t.run("Arithmetic precedence: a + b * c - 5") { sub =>
        let src = "fn calc(a: i32, b: i32, c: i32) -> i32 { return a + b * c - 5; }";
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");

        var vm = gosling::new_vm(mod);
        let _t1 = gosling::push(vm.vs, gosling::val_i32(10));
        let _t2 = gosling::push(vm.vs, gosling::val_i32(3));
        let _t3 = gosling::push(vm.vs, gosling::val_i32(4));
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "calc executed");

        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 17, "10 + 3 * 4 - 5 == 17");
    };
}

fn test_e2e_control_flow(t: core::T&) {
    t.run("While loop accumulation: sum from 1 to N") { sub =>
        let src = "fn sum_to(n: i32) -> i32 {\n var s: i32 = 0;\n var i: i32 = 1;\n while i <= n {\n s += i;\n i += 1;\n }\n return s;\n}";
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");

        var vm = gosling::new_vm(mod);
        let _t = gosling::push(vm.vs, gosling::val_i32(10));
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "sum_to(10) executed");

        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 55, "sum from 1 to 10 is 55");
    };

    t.run("Guard statement early return (Spec §6.4)") { sub =>
        let src = "fn clamp_max(x: i32, max_val: i32) -> i32 {\n guard x <= max_val else {\n return max_val;\n }\n return x;\n}";
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");

        // Test 1: x <= max_val (50 <= 100) -> returns 50
        var vm1 = gosling::new_vm(mod);
        let _a1 = gosling::push(vm1.vs, gosling::val_i32(50));
        let _a2 = gosling::push(vm1.vs, gosling::val_i32(100));
        let tr1 = gosling::execute_function(vm1, 0);
        sub.assert_eq(tr1, gosling::TrapCode.None, "clamp_max(50, 100) executed");
        let r1, _ = gosling::pop(vm1.vs);
        sub.assert_eq(gosling::as_i32(r1), 50, "clamp_max(50, 100) == 50");

        // Test 2: x > max_val (150 > 100) -> returns 100
        var vm2 = gosling::new_vm(mod);
        let _b1 = gosling::push(vm2.vs, gosling::val_i32(150));
        let _b2 = gosling::push(vm2.vs, gosling::val_i32(100));
        let tr2 = gosling::execute_function(vm2, 0);
        sub.assert_eq(tr2, gosling::TrapCode.None, "clamp_max(150, 100) executed");
        let r2, _ = gosling::pop(vm2.vs);
        sub.assert_eq(gosling::as_i32(r2), 100, "clamp_max(150, 100) == 100");
    };
}

fn test_e2e_function_calls(t: core::T&) {
    t.run("Function call and composition: sum_of_squares") { sub =>
        let src = "fn square(x: i32) -> i32 { return x * x; }\n fn sum_of_squares(a: i32, b: i32) -> i32 { return square(a) + square(b); }";
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");
        sub.assert_eq(mod.funcs.len, 2, "2 functions emitted");

        var vm = gosling::new_vm(mod);
        let _t1 = gosling::push(vm.vs, gosling::val_i32(3));
        let _t2 = gosling::push(vm.vs, gosling::val_i32(4));
        // Call function index 1 (sum_of_squares)
        let trap = gosling::execute_function(vm, 1);
        sub.assert_eq(trap, gosling::TrapCode.None, "sum_of_squares(3, 4) executed");

        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 25, "3*3 + 4*4 == 25");
    };
}

fn test_e2e_defer_and_bitwise(t: core::T&) {
    t.run("Defer unwinding preserves built return value (Spec §6.6)") { sub =>
        let src = "fn defer_test(x: i32) -> i32 {\n var count: i32 = x;\n defer count += 10;\n return count + 1;\n}";
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");

        var vm = gosling::new_vm(mod);
        let _t = gosling::push(vm.vs, gosling::val_i32(10));
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "defer_test(10) executed");

        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 11, "returns built return value 11 (count + 1)");
    };

    t.run("64-bit integer operations and bitwise logic") { sub =>
        let src = "fn bitwise_i64(a: i64, b: i64) -> i64 { return (a << 4) | (b & 15); }";
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");

        var vm = gosling::new_vm(mod);
        let _t1 = gosling::push(vm.vs, gosling::val_i64(2));
        let _t2 = gosling::push(vm.vs, gosling::val_i64(5));
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "bitwise_i64 executed");

        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i64(res), 37, "(2 << 4) | (5 & 15) == 37");
    };

    t.run("HTTP protocol parser: Content-Length and Frame Type") { sub =>
        let src = "fn parse_frame_type(b: i32) -> i32 {\n guard b >= 0 && b <= 9 else { return -1; }\n return b;\n}\n fn parse_cl(d0: i32, d1: i32, d2: i32) -> i32 {\n return (d0 - 48) * 100 + (d1 - 48) * 10 + (d2 - 48);\n}";
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");

        var vm = gosling::new_vm(mod);
        // parse_frame_type(4) -> 4 (SETTINGS)
        let _t1 = gosling::push(vm.vs, gosling::val_i32(4));
        let tr1 = gosling::execute_function(vm, 0);
        sub.assert_eq(tr1, gosling::TrapCode.None, "parse_frame_type(4) executed");
        let r1, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(r1), 4, "frame type is 4 (SETTINGS)");

        // parse_frame_type(99) -> -1
        let _t2 = gosling::push(vm.vs, gosling::val_i32(99));
        let tr2 = gosling::execute_function(vm, 0);
        sub.assert_eq(tr2, gosling::TrapCode.None, "parse_frame_type(99) executed");
        let r2, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(r2), -1, "unknown frame type returns -1");

        // parse_cl('1', '2', '8') -> 128
        let _a0 = gosling::push(vm.vs, gosling::val_i32(49));
        let _a1 = gosling::push(vm.vs, gosling::val_i32(50));
        let _a2 = gosling::push(vm.vs, gosling::val_i32(56));
        let tr3 = gosling::execute_function(vm, 1);
        sub.assert_eq(tr3, gosling::TrapCode.None, "parse_cl('1', '2', '8') executed");
        let r3, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(r3), 128, "content-length 128 parsed correctly");
    };
}

fn test_e2e_memory_and_strings(t: core::T&) {
    t.run("Linear memory load/store and array indexing") { sub =>
        let src = """
            fn test_mem(base: i32) -> i32 {
                base[0] = 42;
                base[1] = 58;
                return base[0] + base[1];
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module parses cleanly");

        var vm = gosling::new_vm(mod);
        let _t = gosling::push(vm.vs, gosling::val_i32(200));
        let trap = gosling::execute_function(vm, 0);
        sub.assert_eq(trap, gosling::TrapCode.None, "test_mem executed");

        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 100, "42 + 58 == 100");
    };

    t.run("Static string literal emitted in Data Section and read via pointer") { sub =>
        let src = """
            fn get_char_at(idx: i32) -> i32 {
                let s = "Hello, WebAssembly!";
                return s[idx];
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "compilation with string data section succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "module with data section parses cleanly");
        sub.assert_true(mod.data_segments.len > 0, "data segment present");

        // get_char_at(0) -> 'H' (72)
        var vm1 = gosling::new_vm(mod);
        let _a1 = gosling::push(vm1.vs, gosling::val_i32(0));
        let tr1 = gosling::execute_function(vm1, 0);
        sub.assert_eq(tr1, gosling::TrapCode.None, "get_char_at(0) executed");
        let r1, _ = gosling::pop(vm1.vs);
        sub.assert_eq(gosling::as_i32(r1), 72, "first char is 'H'");

        // get_char_at(7) -> 'W' (87)
        var vm2 = gosling::new_vm(mod);
        let _a2 = gosling::push(vm2.vs, gosling::val_i32(7));
        let tr2 = gosling::execute_function(vm2, 0);
        sub.assert_eq(tr2, gosling::TrapCode.None, "get_char_at(7) executed");
        let r2, _ = gosling::pop(vm2.vs);
        sub.assert_eq(gosling::as_i32(r2), 87, "char at index 7 is 'W'");
    };
}

fn test_e2e_complex_wing_protocols(t: core::T&) {
    t.run("RFC 9113 HTTP/2 9-byte multiplex frame encoding and decoding") { sub =>
        let src = """
            fn encode_h2(buf: i32, length: i32, f_type: i32, flags: i32, stream_id: i32) {
                buf[0] = (length >> 16) & 255;
                buf[1] = (length >> 8) & 255;
                buf[2] = length & 255;
                buf[3] = f_type & 255;
                buf[4] = flags & 255;
                buf[5] = (stream_id >> 24) & 127;
                buf[6] = (stream_id >> 16) & 255;
                buf[7] = (stream_id >> 8) & 255;
                buf[8] = stream_id & 255;
            }
            fn decode_h2_length(buf: i32) -> i32 {
                return (buf[0] << 16) | (buf[1] << 8) | buf[2];
            }
            fn decode_h2_type(buf: i32) -> i32 {
                return buf[3];
            }
            fn decode_h2_stream(buf: i32) -> i32 {
                return ((buf[5] & 127) << 24) | (buf[6] << 16) | (buf[7] << 8) | buf[8];
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "H2 frame module compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "H2 module parses cleanly");

        var vm = gosling::new_vm(mod);
        let wire_addr: i32 = 500;
        // encode_h2(500, 24, 1, 5, 101)
        let _ = gosling::push(vm.vs, gosling::val_i32(wire_addr));
        let _ = gosling::push(vm.vs, gosling::val_i32(24));
        let _ = gosling::push(vm.vs, gosling::val_i32(1));
        let _ = gosling::push(vm.vs, gosling::val_i32(5));
        let _ = gosling::push(vm.vs, gosling::val_i32(101));
        let tr_enc = gosling::execute_function(vm, 0);
        sub.assert_eq(tr_enc, gosling::TrapCode.None, "encode_h2 executed");

        // decode_h2_length(500) -> 24
        let _ = gosling::push(vm.vs, gosling::val_i32(wire_addr));
        let _ = gosling::execute_function(vm, 1);
        let r_len, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(r_len), 24, "H2 length is 24");

        // decode_h2_type(500) -> 1 (HEADERS)
        let _ = gosling::push(vm.vs, gosling::val_i32(wire_addr));
        let _ = gosling::execute_function(vm, 2);
        let r_type, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(r_type), 1, "H2 type is 1 (HEADERS)");

        // decode_h2_stream(500) -> 101
        let _ = gosling::push(vm.vs, gosling::val_i32(wire_addr));
        let _ = gosling::execute_function(vm, 3);
        let r_stream, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(r_stream), 101, "H2 stream ID is 101");
    };

    t.run("RFC 9112 Chunked hex transfer length parser") { sub =>
        let src = """
            fn hex_val(c: i32) -> i32 {
                if c >= 48 && c <= 57 { return c - 48; }
                if c >= 97 && c <= 102 { return c - 87; }
                if c >= 65 && c <= 70 { return c - 55; }
                return -1;
            }
            fn parse_chunk_size(ptr: i32, len: i32) -> i64 {
                var total: i64 = 0;
                var i: i32 = 0;
                while i < len {
                    let c = ptr[i];
                    guard c != 13 && c != 59 else { break; }
                    let digit = hex_val(c);
                    guard digit >= 0 else { return -1; }
                    total = (total << 4) | (digit as i64);
                    i++;
                }
                return total;
            }
            fn test_chunk() -> i64 {
                let wire = "1a3f\r\n";
                return parse_chunk_size(wire, 6);
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "Chunked parser compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "Chunked parser module parses cleanly");

        var vm = gosling::new_vm(mod);
        let tr = gosling::execute_function(vm, 2); // test_chunk
        sub.assert_eq(tr, gosling::TrapCode.None, "test_chunk executed");
        let r_sz, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i64(r_sz), 6719, "0x1a3f parsed to 6719 decimal");
    };

    t.run("RFC 9218 Priority parser and HTTP redirect state machine") { sub =>
        let src = """
            fn parse_urgency(ptr: i32, len: i32) -> i32 {
                var i: i32 = 0;
                while i < len {
                    if ptr[i] == 117 && i + 1 < len && ptr[i + 1] == 61 {
                        let val_c = ptr[i + 2];
                        if val_c >= 48 && val_c <= 55 {
                            return val_c - 48;
                        }
                    }
                    i++;
                }
                return 3;
            }
            fn test_prio() -> i32 {
                let param = "u=1, i";
                return parse_urgency(param, 6);
            }
            fn redirect_mutates_to_get(status: i32) -> bool {
                if status == 301 || status == 302 || status == 303 {
                    return true;
                }
                return false;
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "Priority & Redirect compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "Priority & Redirect module parses cleanly");

        // Priority urgency
        var vm1 = gosling::new_vm(mod);
        let tr1 = gosling::execute_function(vm1, 1); // test_prio
        sub.assert_eq(tr1, gosling::TrapCode.None, "test_prio executed");
        let r_urg, _ = gosling::pop(vm1.vs);
        sub.assert_eq(gosling::as_i32(r_urg), 1, "urgency extracted as 1");

        // Redirect 301 mutates to GET
        var vm2 = gosling::new_vm(mod);
        let _ = gosling::push(vm2.vs, gosling::val_i32(301));
        let tr2 = gosling::execute_function(vm2, 2); // redirect_mutates_to_get
        sub.assert_eq(tr2, gosling::TrapCode.None, "redirect 301 executed");
        let r_301, _ = gosling::pop(vm2.vs);
        sub.assert_eq(gosling::as_i32(r_301), 1, "301 mutates method to GET (true)");

        // Redirect 307 preserves method (does NOT mutate)
        var vm3 = gosling::new_vm(mod);
        let _ = gosling::push(vm3.vs, gosling::val_i32(307));
        let tr3 = gosling::execute_function(vm3, 2); // redirect_mutates_to_get
        sub.assert_eq(tr3, gosling::TrapCode.None, "redirect 307 executed");
        let r_307, _ = gosling::pop(vm3.vs);
        sub.assert_eq(gosling::as_i32(r_307), 0, "307 preserves method (false)");
    };
}

// ----------------------------------------------------------------------------
// 8. Structs, Enums, Match, Globals & Extern Host Socket Imports
// ----------------------------------------------------------------------------

fn test_e2e_structs_enums_and_extern_sockets(t: core::T&) {
    t.run("Struct literals, field access, field mutation, and globals") { sub =>
        let src = """
            var g_seq: i64 = 100;

            struct FrameHeader {
                length: i32,
                frame_type: i32,
                flags: i32,
                stream_id: i64,
            }

            fn process_frame() -> i64 {
                var hdr = FrameHeader {
                    length: 64,
                    frame_type: 1,
                    flags: 4,
                    stream_id: g_seq,
                };
                hdr.length += 36;
                g_seq += 1;
                return (hdr.length as i64) + hdr.stream_id + g_seq;
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "Struct & global compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "Module with Section 6 Globals parses cleanly");

        var vm = gosling::new_vm(mod);
        let tr = gosling::execute_function(vm, 0);
        sub.assert_eq(tr, gosling::TrapCode.None, "process_frame executed cleanly");
        let res, _ = gosling::pop(vm.vs);
        // hdr.length (64+36=100) + hdr.stream_id (100) + g_seq (101) = 301
        sub.assert_eq(gosling::as_i64(res), 301, "Struct field mutation and global state updated to 301");
    };

    t.run("Enum declarations and match expression lowering") { sub =>
        let src = """
            enum HttpState {
                Idle,
                Headers,
                Body,
                Complete,
            }

            fn state_code(s: HttpState) -> i32 {
                return match s {
                    Idle => 10,
                    Headers => 20,
                    Body => 30,
                    _ => 99,
                };
            }

            fn test_enum_match() -> i32 {
                let s1 = HttpState.Headers;
                let s2 = HttpState.Complete;
                return state_code(s1) * 100 + state_code(s2);
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "Enum & match compilation succeeded");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "Enum module parses cleanly");

        var vm = gosling::new_vm(mod);
        let tr = gosling::execute_function(vm, 1); // test_enum_match
        sub.assert_eq(tr, gosling::TrapCode.None, "test_enum_match executed");
        let res, _ = gosling::pop(vm.vs);
        // 20 * 100 + 99 = 2099
        sub.assert_eq(gosling::as_i32(res), 2099, "Enum variants and wildcard match arm evaluated to 2099");
    };

    t.run("Extern fn Wasm Import Section & L4 Host Socket Roundtrip") { sub =>
        let src = """
            extern fn tcp_listen(port: i32) -> i64 = "wing_tcp_listen";
            extern fn tcp_connect(port: i32) -> i64 = "wing_tcp_connect";
            extern fn tcp_accept(lis: i64) -> i64 = "wing_tcp_accept";
            extern fn tcp_send(fd: i64, ptr: i32, len: i32) -> i32 = "wing_tcp_send";
            extern fn tcp_recv(fd: i64, ptr: i32, len: i32) -> i32 = "wing_tcp_recv";
            extern fn tcp_close(fd: i64) = "wing_tcp_close";

            export fn run_socket_exchange() -> i32 {
                let lis = tcp_listen(9090);
                let cli = tcp_connect(9090);
                let srv = tcp_accept(lis);

                let msg = "PING";
                let sent = tcp_send(cli, msg, 4);
                guard sent == 4 else { return -1; }

                let rbuf: i32 = 4096;
                let rcvd = tcp_recv(srv, rbuf, 16);
                guard rcvd == 4 else { return -2; }

                let ok_byte = rbuf[0] == 'P' && rbuf[3] == 'G';
                tcp_close(cli);
                tcp_close(srv);
                tcp_close(lis);
                if ok_byte { return 200; }
                return 500;
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "Extern socket program compiled directly to Wasm");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "Module with Section 2 Imports parses cleanly");
        sub.assert_eq(mod.import_func_count as i64, 6, "6 imported host socket functions registered");

        let exp, found = gosling::find_export(mod, "run_socket_exchange");
        sub.assert_true(found, "Exported run_socket_exchange found at index 6");
        sub.assert_eq(exp.index as i64, 6, "Function index shifted past 6 imports");

        var vm = gosling::new_vm(mod);
        let tr = gosling::execute_function(vm, exp.index);
        sub.assert_eq(tr, gosling::TrapCode.None, "run_socket_exchange executed across host socket bridge");
        let res, _ = gosling::pop(vm.vs);
        sub.assert_eq(gosling::as_i32(res), 200, "Socket PING payload transferred and verified (200 OK)");
    };
}

// ----------------------------------------------------------------------------
// 9. WebAssembly 128-bit Fixed-Width SIMD Code Generation
// ----------------------------------------------------------------------------

fn test_e2e_simd_vector_codegen(t: core::T&) {
    t.run("SIMD splat, eq, and bitmask vector execution") { sub =>
        let src = """
            fn test_simd_vector_scanner() -> i32 {
                let v1 = simd_i8x16_splat(65);
                let v2 = simd_i8x16_splat(65);
                let eq_vec = simd_i8x16_eq(v1, v2);
                let mask = simd_i8x16_bitmask(eq_vec);
                return mask;
            }

            fn test_simd_or_logic() -> i32 {
                let v1 = simd_i8x16_splat(170);
                let v2 = simd_i8x16_splat(85);
                let v_or = simd_v128_or(v1, v2);
                let mask = simd_i8x16_bitmask(v_or);
                return mask;
            }
        """;
        let wasm_bytes, ok = gosling::compile_goose_to_wasm(src);
        sub.assert_true(ok, "SIMD vector code compiled directly to Wasm");

        let mod, parse_err = gosling::parse_module(wasm_bytes[..]);
        sub.assert_eq(parse_err, gosling::WasmError.Ok, "SIMD Wasm binary parsed cleanly");

        var vm1 = gosling::new_vm(mod);
        let tr1 = gosling::execute_function(vm1, 0);
        sub.assert_eq(tr1, gosling::TrapCode.None, "test_simd_vector_scanner executed");
        let res1, _ = gosling::pop(vm1.vs);
        sub.assert_eq(gosling::as_i32(res1), 0xFFFF, "Equal splat vectors yield 0xFFFF bitmask");

        var vm2 = gosling::new_vm(mod);
        let tr2 = gosling::execute_function(vm2, 1);
        sub.assert_eq(tr2, gosling::TrapCode.None, "test_simd_or_logic executed");
        let res2, _ = gosling::pop(vm2.vs);
        sub.assert_eq(gosling::as_i32(res2), 0xFFFF, "0xAA | 0x55 yields 0xFFFF bitmask");
    };
}

fn main() {
    var runner = core::new_runner("Gosling Goose-to-Wasm Compiler Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. Lexer & Keyword Scanner Invariants", test_lexer_and_tokens);
    core::run_case(runner, "2. End-to-End Arithmetic & Precedence", test_e2e_arithmetic);
    core::run_case(runner, "3. Control Flow, Loops & Guard Invariants", test_e2e_control_flow);
    core::run_case(runner, "4. Inter-Function Calls & Trampoline", test_e2e_function_calls);
    core::run_case(runner, "5. Defer Unwinding & 64-bit Bitwise Invariants", test_e2e_defer_and_bitwise);
    core::run_case(runner, "6. Linear Memory & Data Section Invariants", test_e2e_memory_and_strings);
    core::run_case(runner, "7. Complex Wing Protocol Code Generated Directly to Wasm", test_e2e_complex_wing_protocols);
    core::run_case(runner, "8. Structs, Enums, Match, Globals & Extern Host Socket Imports", test_e2e_structs_enums_and_extern_sockets);
    core::run_case(runner, "9. WebAssembly 128-bit SIMD Code Generation", test_e2e_simd_vector_codegen);
    let ok = core::finish(runner);
    assert(ok);
}
