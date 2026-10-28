// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Baseline single-pass JIT / AOT code generator from WebAssembly bytecode to native x86_64 machine code.
// Directly targets standard AMD64 ABI (Microsoft x64 and System V AMD64).
namespace gosling;

import std;
import core from "..";
import wasm.types;
import wasm.opcodes;
import wasm.leb128;

extern fn native_jit_exec(code: const u8[:], arg1: i64, arg2: i64) -> i64 = "gosling_jit_exec";

struct X64Buffer {
    bytes: u8[..4096] = [],
}

inline fn x64_emit_byte(buf: X64Buffer&, b: u8) {
    if buf.bytes.len < buf.bytes.cap {
        buf.bytes.push(b);
    }
}

inline fn x64_emit_u32(buf: X64Buffer&, v: u32) {
    x64_emit_byte(buf, (v & 0xFF) as u8);
    x64_emit_byte(buf, ((v >> 8) & 0xFF) as u8);
    x64_emit_byte(buf, ((v >> 16) & 0xFF) as u8);
    x64_emit_byte(buf, ((v >> 24) & 0xFF) as u8);
}

inline fn x64_emit_u64(buf: X64Buffer&, v: u64) {
    for i in 8 {
        x64_emit_byte(buf, ((v >> ((i as u64) * 8)) & 0xFF) as u8);
    }
}

inline fn x64_emit_cmp_setcc(buf: X64Buffer&, setcc_byte: u8) {
    // pop rbx (5B), pop rax (58)
    x64_emit_byte(buf, 0x5B);
    x64_emit_byte(buf, 0x58);
    // cmp rax, rbx (48 39 D8)
    x64_emit_byte(buf, 0x48);
    x64_emit_byte(buf, 0x39);
    x64_emit_byte(buf, 0xD8);
    // setcc al (0F <setcc_byte> C0)
    x64_emit_byte(buf, 0x0F);
    x64_emit_byte(buf, setcc_byte);
    x64_emit_byte(buf, 0xC0);
    // movzx eax, al (0F B6 C0)
    x64_emit_byte(buf, 0x0F);
    x64_emit_byte(buf, 0xB6);
    x64_emit_byte(buf, 0xC0);
    // push rax (50)
    x64_emit_byte(buf, 0x50);
}

// Translates WebAssembly function bytecode into native x86_64 machine instructions.
fn compile_wasm_to_x64(code: const u8[:], params_count: u32, locals_count: u32, is_windows: bool = true) -> X64Buffer, bool {
    var buf = X64Buffer { bytes: [] };

    // 1. Function Prologue
    // push rbp
    x64_emit_byte(buf, 0x55);
    // mov rbp, rsp (48 89 E5)
    x64_emit_byte(buf, 0x48);
    x64_emit_byte(buf, 0x89);
    x64_emit_byte(buf, 0xE5);

    // sub rsp, 128 (stack frame for locals and expression stack)
    // 48 83 EC 80
    x64_emit_byte(buf, 0x48);
    x64_emit_byte(buf, 0x83);
    x64_emit_byte(buf, 0xEC);
    x64_emit_byte(buf, 0x80);

    // Save incoming arguments into local slots [rbp - 8], [rbp - 16], ...
    if is_windows {
        // Windows x64 ABI: RCX (arg0), RDX (arg1), R8 (arg2), R9 (arg3)
        if params_count >= 1 {
            // mov [rbp - 8], rcx (48 89 4D F8)
            x64_emit_byte(buf, 0x48); x64_emit_byte(buf, 0x89); x64_emit_byte(buf, 0x4D); x64_emit_byte(buf, 0xF8);
        }
        if params_count >= 2 {
            // mov [rbp - 16], rdx (48 89 55 F0)
            x64_emit_byte(buf, 0x48); x64_emit_byte(buf, 0x89); x64_emit_byte(buf, 0x55); x64_emit_byte(buf, 0xF0);
        }
        if params_count >= 3 {
            // mov [rbp - 24], r8 (4C 89 45 E8)
            x64_emit_byte(buf, 0x4C); x64_emit_byte(buf, 0x89); x64_emit_byte(buf, 0x45); x64_emit_byte(buf, 0xE8);
        }
        if params_count >= 4 {
            // mov [rbp - 32], r9 (4C 89 4D E0)
            x64_emit_byte(buf, 0x4C); x64_emit_byte(buf, 0x89); x64_emit_byte(buf, 0x4D); x64_emit_byte(buf, 0xE0);
        }
    } else {
        // System V AMD64 ABI: RDI (arg0), RSI (arg1), RDX (arg2), RCX (arg3)
        if params_count >= 1 {
            // mov [rbp - 8], rdi (48 89 7D F8)
            x64_emit_byte(buf, 0x48); x64_emit_byte(buf, 0x89); x64_emit_byte(buf, 0x7D); x64_emit_byte(buf, 0xF8);
        }
        if params_count >= 2 {
            // mov [rbp - 16], rsi (48 89 75 F0)
            x64_emit_byte(buf, 0x48); x64_emit_byte(buf, 0x89); x64_emit_byte(buf, 0x75); x64_emit_byte(buf, 0xF0);
        }
        if params_count >= 3 {
            // mov [rbp - 24], rdx (48 89 55 E8)
            x64_emit_byte(buf, 0x48); x64_emit_byte(buf, 0x89); x64_emit_byte(buf, 0x55); x64_emit_byte(buf, 0xE8);
        }
        if params_count >= 4 {
            // mov [rbp - 32], rcx (48 89 4D E0)
            x64_emit_byte(buf, 0x48); x64_emit_byte(buf, 0x89); x64_emit_byte(buf, 0x4D); x64_emit_byte(buf, 0xE0);
        }
    }

    var ip: i64 = 0;
    while ip < code.len {
        let op = code[ip];
        ip += 1;

        if op == OP_NOP {
            x64_emit_byte(buf, 0x90);
        } else if op == OP_LOCAL_GET {
            let l_idx, ok_l = decode_u32_leb(code, ip); guard ok_l else { return buf, false; };
            let disp: u8 = (0x100 - (((l_idx as i64) + 1) * 8)) as u8;
            // mov rax, [rbp - offset] (48 8B 45 disp)
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x8B);
            x64_emit_byte(buf, 0x45);
            x64_emit_byte(buf, disp);
            // push rax (50)
            x64_emit_byte(buf, 0x50);
        } else if op == OP_LOCAL_SET {
            let l_idx, ok_l = decode_u32_leb(code, ip); guard ok_l else { return buf, false; };
            let disp: u8 = (0x100 - (((l_idx as i64) + 1) * 8)) as u8;
            // pop rax (58)
            x64_emit_byte(buf, 0x58);
            // mov [rbp - offset], rax (48 89 45 disp)
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x89);
            x64_emit_byte(buf, 0x45);
            x64_emit_byte(buf, disp);
        } else if op == OP_LOCAL_TEE {
            let l_idx, ok_l = decode_u32_leb(code, ip); guard ok_l else { return buf, false; };
            let disp: u8 = (0x100 - (((l_idx as i64) + 1) * 8)) as u8;
            // mov rax, [rsp] (48 8B 04 24)
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x8B);
            x64_emit_byte(buf, 0x04);
            x64_emit_byte(buf, 0x24);
            // mov [rbp - offset], rax (48 89 45 disp)
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x89);
            x64_emit_byte(buf, 0x45);
            x64_emit_byte(buf, disp);
        } else if op == OP_I32_CONST {
            let val, ok_c = decode_i32_leb(code, ip); guard ok_c else { return buf, false; };
            // mov eax, imm32 (B8 <4 bytes>)
            x64_emit_byte(buf, 0xB8);
            x64_emit_u32(buf, val as! u32);
            // push rax (50)
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_CONST {
            let val, ok_c = decode_i64_leb(code, ip); guard ok_c else { return buf, false; };
            // mov rax, imm64 (48 B8 <8 bytes>)
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0xB8);
            x64_emit_u64(buf, val as! u64);
            // push rax (50)
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_ADD || op == OP_I32_ADD {
            // pop rbx (5B), pop rax (58), add rax, rbx (48 01 D8), push rax (50)
            x64_emit_byte(buf, 0x5B);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x01);
            x64_emit_byte(buf, 0xD8);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_SUB || op == OP_I32_SUB {
            // pop rbx (5B), pop rax (58), sub rax, rbx (48 29 D8), push rax (50)
            x64_emit_byte(buf, 0x5B);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x29);
            x64_emit_byte(buf, 0xD8);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_MUL || op == OP_I32_MUL {
            // pop rbx (5B), pop rax (58), imul rax, rbx (48 0F AF C3), push rax (50)
            x64_emit_byte(buf, 0x5B);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x0F);
            x64_emit_byte(buf, 0xAF);
            x64_emit_byte(buf, 0xC3);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_DIV_S || op == OP_I32_DIV_S {
            // pop rbx (5B), pop rax (58), cqo (48 99), idiv rbx (48 F7 FB), push rax (50)
            x64_emit_byte(buf, 0x5B);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x99);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0xF7);
            x64_emit_byte(buf, 0xFB);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_REM_S || op == OP_I32_REM_S {
            // pop rbx (5B), pop rax (58), cqo (48 99), idiv rbx (48 F7 FB), push rdx (52)
            x64_emit_byte(buf, 0x5B);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x99);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0xF7);
            x64_emit_byte(buf, 0xFB);
            x64_emit_byte(buf, 0x52);
        } else if op == OP_I64_AND || op == OP_I32_AND {
            // pop rbx, pop rax, and rax, rbx (48 21 D8), push rax
            x64_emit_byte(buf, 0x5B);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x21);
            x64_emit_byte(buf, 0xD8);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_OR || op == OP_I32_OR {
            // pop rbx, pop rax, or rax, rbx (48 09 D8), push rax
            x64_emit_byte(buf, 0x5B);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x09);
            x64_emit_byte(buf, 0xD8);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_XOR || op == OP_I32_XOR {
            // pop rbx, pop rax, xor rax, rbx (48 31 D8), push rax
            x64_emit_byte(buf, 0x5B);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x31);
            x64_emit_byte(buf, 0xD8);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_SHL || op == OP_I32_SHL {
            // pop rcx (59), pop rax (58), shl rax, cl (48 D3 E0), push rax (50)
            x64_emit_byte(buf, 0x59);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0xD3);
            x64_emit_byte(buf, 0xE0);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_SHR_U || op == OP_I32_SHR_U {
            // pop rcx (59), pop rax (58), shr rax, cl (48 D3 E8), push rax (50)
            x64_emit_byte(buf, 0x59);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0xD3);
            x64_emit_byte(buf, 0xE8);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_SHR_S || op == OP_I32_SHR_S {
            // pop rcx (59), pop rax (58), sar rax, cl (48 D3 F8), push rax (50)
            x64_emit_byte(buf, 0x59);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0xD3);
            x64_emit_byte(buf, 0xF8);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_ROTL || op == OP_I32_ROTL {
            // pop rcx (59), pop rax (58), rol rax, cl (48 D3 C0), push rax (50)
            x64_emit_byte(buf, 0x59);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0xD3);
            x64_emit_byte(buf, 0xC0);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_ROTR || op == OP_I32_ROTR {
            // pop rcx (59), pop rax (58), ror rax, cl (48 D3 C8), push rax (50)
            x64_emit_byte(buf, 0x59);
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0xD3);
            x64_emit_byte(buf, 0xC8);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_EQZ || op == OP_I32_EQZ {
            // pop rax (58), test rax, rax (48 85 C0), sete al (0F 94 C0), movzx eax, al (0F B6 C0), push rax (50)
            x64_emit_byte(buf, 0x58);
            x64_emit_byte(buf, 0x48);
            x64_emit_byte(buf, 0x85);
            x64_emit_byte(buf, 0xC0);
            x64_emit_byte(buf, 0x0F);
            x64_emit_byte(buf, 0x94);
            x64_emit_byte(buf, 0xC0);
            x64_emit_byte(buf, 0x0F);
            x64_emit_byte(buf, 0xB6);
            x64_emit_byte(buf, 0xC0);
            x64_emit_byte(buf, 0x50);
        } else if op == OP_I64_EQ || op == OP_I32_EQ {
            x64_emit_cmp_setcc(buf, 0x94); // sete
        } else if op == OP_I64_NE || op == OP_I32_NE {
            x64_emit_cmp_setcc(buf, 0x95); // setne
        } else if op == OP_I64_LT_S || op == OP_I32_LT_S {
            x64_emit_cmp_setcc(buf, 0x9C); // setl
        } else if op == OP_I64_LT_U || op == OP_I32_LT_U {
            x64_emit_cmp_setcc(buf, 0x92); // setb
        } else if op == OP_I64_GT_S || op == OP_I32_GT_S {
            x64_emit_cmp_setcc(buf, 0x9F); // setg
        } else if op == OP_I64_GT_U || op == OP_I32_GT_U {
            x64_emit_cmp_setcc(buf, 0x97); // seta
        } else if op == OP_I64_LE_S || op == OP_I32_LE_S {
            x64_emit_cmp_setcc(buf, 0x9E); // setle
        } else if op == OP_I64_LE_U || op == OP_I32_LE_U {
            x64_emit_cmp_setcc(buf, 0x96); // setbe
        } else if op == OP_I64_GE_S || op == OP_I32_GE_S {
            x64_emit_cmp_setcc(buf, 0x9D); // setge
        } else if op == OP_I64_GE_U || op == OP_I32_GE_U {
            x64_emit_cmp_setcc(buf, 0x93); // setae
        } else if op == OP_DROP {
            // pop rax (58)
            x64_emit_byte(buf, 0x58);
        } else if op == OP_RETURN || op == OP_END {
            if ip >= code.len || op == OP_RETURN {
                // Return result from top of stack into RAX
                // pop rax (58)
                x64_emit_byte(buf, 0x58);
                // mov rsp, rbp (48 89 EC)
                x64_emit_byte(buf, 0x48);
                x64_emit_byte(buf, 0x89);
                x64_emit_byte(buf, 0xEC);
                // pop rbp (5D)
                x64_emit_byte(buf, 0x5D);
                // ret (C3)
                x64_emit_byte(buf, 0xC3);
            }
        }
    }

    return buf, true;
}
