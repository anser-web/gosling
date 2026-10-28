// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly binary module assembler and section emitter.
// Strictly adheres to W3C WebAssembly Core Specification Section 5.
namespace gosling;

import std;
import core from "..";
import wasm.types;
import wasm.opcodes;
import wasm.leb128;
import compiler.tokens;
import compiler.ast;
import compiler.sema;
import compiler.codegen;

struct LocalGroup {
    count: u32 = 0,
    val_type: ValType = ValType.I32,
}

// Compiles an entire parsed Goose program into a binary WebAssembly module.
fn emit_wasm_module(p: Parser&) -> u8[>..], bool {
    var out: u8[>..] = [];

    // 1. Binary Header: Magic (\0asm) and Version (1)
    out.push(0x00); out.push(0x61); out.push(0x73); out.push(0x6D);
    out.push(0x01); out.push(0x00); out.push(0x00); out.push(0x00);

    // 2. Type Section (Section 1)
    let total_types = (p.extern_funcs.len + p.funcs.len) as! u32;
    var type_sec: u8[>..] = [];
    encode_u32_leb(total_types, type_sec); // vector count
    for i in p.extern_funcs.len {
        let ef = p.extern_funcs[i];
        type_sec.push(0x60); // func type constructor
        encode_u32_leb(ef.params.len as! u32, type_sec);
        for pi in ef.params.len {
            type_sec.push(val_type_to_byte(type_to_wasm_val_type(ef.params[pi].param_type)));
        }
        if ef.ret_type == GooseType.Void {
            type_sec.push(0x00); // 0 results
        } else {
            type_sec.push(0x01); // 1 result
            type_sec.push(val_type_to_byte(type_to_wasm_val_type(ef.ret_type)));
        }
    }
    for i in p.funcs.len {
        let f = p.funcs[i];
        type_sec.push(0x60); // func type constructor
        encode_u32_leb(f.params.len as! u32, type_sec);
        for pi in f.params.len {
            type_sec.push(val_type_to_byte(type_to_wasm_val_type(f.params[pi].param_type)));
        }
        if f.ret_type == GooseType.Void {
            type_sec.push(0x00); // 0 results
        } else {
            type_sec.push(0x01); // 1 result
            type_sec.push(val_type_to_byte(type_to_wasm_val_type(f.ret_type)));
        }
    }
    out.push(1); // Section ID: Type
    encode_u32_leb(type_sec.len as! u32, out);
    out.append(type_sec);

    // 2b. Import Section (Section 2)
    if p.extern_funcs.len > 0 {
        var imp_sec: u8[>..] = [];
        encode_u32_leb(p.extern_funcs.len as! u32, imp_sec);
        for i in p.extern_funcs.len {
            let ef = p.extern_funcs[i];
            encode_u32_leb(ef.module_name.len as! u32, imp_sec);
            for b in ef.module_name { imp_sec.push(b); }
            encode_u32_leb(ef.field_name.len as! u32, imp_sec);
            for b in ef.field_name { imp_sec.push(b); }
            imp_sec.push(0x00); // kind: Function
            encode_u32_leb(i as! u32, imp_sec); // type index
        }
        out.push(2); // Section ID: Import
        encode_u32_leb(imp_sec.len as! u32, out);
        out.append(imp_sec);
    }

    // 3. Function Section (Section 3)
    var func_sec: u8[>..] = [];
    encode_u32_leb(p.funcs.len as! u32, func_sec);
    for i in p.funcs.len {
        encode_u32_leb((p.extern_funcs.len + i) as! u32, func_sec);
    }
    out.push(3); // Section ID: Function
    encode_u32_leb(func_sec.len as! u32, out);
    out.append(func_sec);

    // 4. Memory Section (Section 5)
    var mem_sec: u8[>..] = [];
    encode_u32_leb(1, mem_sec); // 1 memory defined
    mem_sec.push(0x01); // limits flag has_max = true
    encode_u32_leb(1, mem_sec); // min 1 page (64KB)
    encode_u32_leb(16, mem_sec); // max 16 pages (1MB)
    out.push(5); // Section ID: Memory
    encode_u32_leb(mem_sec.len as! u32, out);
    out.append(mem_sec);

    // 4b. Global Section (Section 6)
    if p.globals.len > 0 {
        var glob_sec: u8[>..] = [];
        encode_u32_leb(p.globals.len as! u32, glob_sec);
        for i in p.globals.len {
            let g = p.globals[i];
            let vt = type_to_wasm_val_type(g.decl_type);
            glob_sec.push(val_type_to_byte(vt));
            glob_sec.push(if g.is_mut { 0x01 } else { 0x00 });
            if vt == ValType.I64 {
                glob_sec.push(OP_I64_CONST);
                encode_i64_leb(g.const_val, glob_sec);
            } else {
                glob_sec.push(OP_I32_CONST);
                encode_i32_leb(g.const_val as! i32, glob_sec);
            }
            glob_sec.push(OP_END);
        }
        out.push(6); // Section ID: Global
        encode_u32_leb(glob_sec.len as! u32, out);
        out.append(glob_sec);
    }

    // 5. Export Section (Section 7)
    var exp_sec: u8[>..] = [];
    var total_exports: u32 = 1 + (p.funcs.len as! u32); // "memory" + all compiled functions
    encode_u32_leb(total_exports, exp_sec);

    // Export "memory"
    let mem_name: u8[6] = ['m', 'e', 'm', 'o', 'r', 'y'];
    encode_u32_leb(6, exp_sec);
    exp_sec.append(mem_name[..]);
    exp_sec.push(0x02); // kind: Memory
    encode_u32_leb(0, exp_sec); // memory index 0

    // Export functions
    for i in p.funcs.len {
        let f = p.funcs[i];
        let exp_name = if f.export_name.len > 0 { f.export_name[..] } else { f.name[..] };
        encode_u32_leb(exp_name.len as! u32, exp_sec);
        for b in exp_name { exp_sec.push(b); }
        exp_sec.push(0x00); // kind: Function
        encode_u32_leb((p.extern_funcs.len + i) as! u32, exp_sec);
    }
    out.push(7); // Section ID: Export
    encode_u32_leb(exp_sec.len as! u32, out);
    out.append(exp_sec);

    // 6. Code Section (Section 10)
    var code_sec: u8[>..] = [];
    encode_u32_leb(p.funcs.len as! u32, code_sec);

    for i in p.funcs.len {
        let f = p.funcs[i];
        var cg = new_codegen(p.pool, p.funcs);
        init_codegen_env(cg, p.extern_funcs, p.funcs, p.globals, p.structs, p.enums);
        cg.curr_ret_type = f.ret_type;

        // Register parameters in symbol table
        for pi in f.params.len {
            add_param(cg.st, f.params[pi].name[..], f.params[pi].param_type);
        }

        // Dedicated slot for return value if non-void
        if f.ret_type != GooseType.Void {
            cg.ret_slot_idx = add_local(cg.st, "__ret_val", f.ret_type, true);
        }

        // Emit body
        if f.body_node >= 0 {
            emit_stmt(cg, f.body_node);
        }

        // Final function exit op_end
        emit_byte(cg, OP_END);

        // Group non-param locals
        var groups: LocalGroup[..32] = [];
        for li in cg.st.local_types.len {
            let vt = type_to_wasm_val_type(cg.st.local_types[li]);
            if groups.len > 0 && groups[groups.len - 1].val_type == vt {
                groups[groups.len - 1].count += 1;
            } else if groups.len < groups.cap {
                groups.push(LocalGroup { count: 1, val_type: vt });
            }
        }

        var func_body: u8[>..] = [];
        encode_u32_leb(groups.len as! u32, func_body);
        for gi in groups.len {
            encode_u32_leb(groups[gi].count, func_body);
            func_body.push(val_type_to_byte(groups[gi].val_type));
        }

        func_body.append(cg.code);

        // Emit size of this function body followed by its bytes
        encode_u32_leb(func_body.len as! u32, code_sec);
        code_sec.append(func_body);
    }
    out.push(10); // Section ID: Code
    encode_u32_leb(code_sec.len as! u32, out);
    out.append(code_sec);

    // 7. Data Section (Section 11)
    if p.string_data.len > 0 {
        var data_sec: u8[>..] = [];
        encode_u32_leb(1, data_sec); // 1 data segment
        data_sec.push(0x00); // active data segment in memory 0
        data_sec.push(OP_I32_CONST);
        encode_i32_leb(1024, data_sec); // base offset 1024
        data_sec.push(OP_END);
        encode_u32_leb(p.string_data.len as! u32, data_sec);
        data_sec.append(p.string_data);

        out.push(11); // Section ID: Data
        encode_u32_leb(data_sec.len as! u32, out);
        out.append(data_sec);
    }

    return out, true;
}

// Compiles Goose source code into a binary WebAssembly module.
fn compile_goose_to_wasm(source: const u8[:]) -> u8[>..], bool {
    var p = new_parser(source);
    parse_program(p);
    guard !p.has_error else {
        var empty: u8[>..] = [];
        return empty, false;
    }
    return emit_wasm_module(p);
}
