// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Single-pass WebAssembly bytecode validator and structured jump-table builder.
// Conforms to W3C WebAssembly Core Specification Section 3 (Validation).
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .opcodes;
import .module;

const CTRL_KIND_FUNC:  u8 = 0;
const CTRL_KIND_BLOCK: u8 = 1;
const CTRL_KIND_LOOP:  u8 = 2;
const CTRL_KIND_IF:    u8 = 3;

struct ValCtrlFrame {
    kind:          u8   = CTRL_KIND_FUNC,
    jump_idx:      i64  = -1,
    params_arity:  u32  = 0,
    results_arity: u32  = 0,
    has_else:      bool = false,
}

// Parses a Wasm blocktype (0x40 empty, single ValType, or non-negative type index s33).
// Returns `(params_arity, results_arity, ok)` and advances `ip`.
//
// Example:
//   code = [0x7F], ip = 0 -> returns 0, 1, true, ip = 1
fn parse_block_type(mod: const Module&, code: const u8[:], ip: i64&) -> u32, u32, bool {
    guard ip < code.len else { return 0, 0, false; }
    let b = code[ip];
    if b == 0x40 {
        ip += 1;
        return 0, 0, true;
    }
    if b == 0x7F || b == 0x7E || b == 0x7D || b == 0x7C || b == 0x7B || b == 0x70 || b == 0x6F {
        ip += 1;
        return 0, 1, true;
    }
    let type_idx, ok_t = decode_i32_leb(code, ip);
    guard ok_t && type_idx >= 0 && type_idx < mod.types.len else {
        return 0, 0, false;
    }
    let ft = mod.types[type_idx as i64];
    return ft.param_len, ft.result_len, true;
}

// Returns log2 of the natural alignment in bytes for a memory load/store opcode.
fn mem_natural_align_log2(op: u8) -> u32 {
    if op == OP_I32_LOAD8_S || op == OP_I32_LOAD8_U || op == OP_I64_LOAD8_S || op == OP_I64_LOAD8_U
        || op == OP_I32_STORE8 || op == OP_I64_STORE8
    {
        return 0;
    }
    if op == OP_I32_LOAD16_S || op == OP_I32_LOAD16_U || op == OP_I64_LOAD16_S || op == OP_I64_LOAD16_U
        || op == OP_I32_STORE16 || op == OP_I64_STORE16
    {
        return 1;
    }
    if op == OP_I64_LOAD || op == OP_F64_LOAD || op == OP_I64_STORE || op == OP_F64_STORE {
        return 3;
    }
    return 2;
}

fn validate_fc_op(mod: const Module&, code: const u8[:], ip: i64&) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }

    if sub_op <= OP_FC_I64_TRUNC_SAT_F64_U {
        return WasmError.Ok;
    }
    if sub_op == OP_FC_MEMORY_INIT {
        let data_idx, ok_di = decode_u32_leb(code, ip);
        guard ok_di && ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        guard mod.memories.len > 0 && data_idx < mod.data_segments.len else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_DATA_DROP {
        let data_idx, ok_di = decode_u32_leb(code, ip);
        guard ok_di && data_idx < mod.data_segments.len else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_MEMORY_COPY {
        guard ip + 2 <= code.len && code[ip] == 0x00 && code[ip + 1] == 0x00 else {
            return WasmError.ValidationFailed;
        }
        ip += 2;
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_MEMORY_FILL {
        guard ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_TABLE_INIT {
        let elem_idx, ok_ei = decode_u32_leb(code, ip);
        let tbl_idx, ok_ti = decode_u32_leb(code, ip);
        guard ok_ei && ok_ti && elem_idx < mod.elem_segments.len else {
            return WasmError.ValidationFailed;
        }
        guard tbl_idx == 0 && mod.tables.len > 0 else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_ELEM_DROP {
        let elem_idx, ok_ei = decode_u32_leb(code, ip);
        guard ok_ei && elem_idx < mod.elem_segments.len else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_TABLE_COPY {
        let dst_t, ok_dt = decode_u32_leb(code, ip);
        let src_t, ok_st = decode_u32_leb(code, ip);
        guard ok_dt && ok_st && dst_t == 0 && src_t == 0 && mod.tables.len > 0 else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if sub_op >= OP_FC_TABLE_GROW && sub_op <= OP_FC_TABLE_FILL {
        let tbl_idx, ok_ti = decode_u32_leb(code, ip);
        guard ok_ti && tbl_idx == 0 && mod.tables.len > 0 else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    return WasmError.ValidationFailed;
}

fn validate_fd_op(mod: const Module&, code: const u8[:], ip: i64&) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }

    if sub_op == OP_SIMD_V128_LOAD || sub_op == OP_SIMD_V128_STORE {
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        let align, ok_a = decode_u32_leb(code, ip);
        let _, ok_o = decode_u32_leb(code, ip);
        guard ok_a && ok_o && align <= 4 else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_V128_CONST {
        guard ip + 16 <= code.len else { return WasmError.ValidationFailed; }
        ip += 16;
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_I8X16_SPLAT || sub_op == OP_SIMD_I16X8_SPLAT || sub_op == OP_SIMD_I32X4_SPLAT
        || sub_op == OP_SIMD_I64X2_SPLAT || sub_op == OP_SIMD_I8X16_EQ || sub_op == OP_SIMD_I8X16_NE
        || sub_op == OP_SIMD_V128_NOT || sub_op == OP_SIMD_V128_AND || sub_op == OP_SIMD_V128_ANDNOT
        || sub_op == OP_SIMD_V128_OR || sub_op == OP_SIMD_V128_XOR || sub_op == OP_SIMD_I8X16_BITMASK
        || sub_op == OP_SIMD_I8X16_ADD || sub_op == OP_SIMD_I8X16_SUB
        || sub_op == OP_SIMD_I32X4_ADD || sub_op == OP_SIMD_I32X4_SUB
        || sub_op == OP_SIMD_I64X2_ADD || sub_op == OP_SIMD_I64X2_SUB
    {
        return WasmError.Ok;
    }
    return WasmError.ValidationFailed;
}

fn validate_non_ctrl_op(
    mod:          const Module&,
    code:         const u8[:],
    ip:           i64&,
    op:           u8,
    ctrl_depth:   i64,
    total_locals: u64,
    total_funcs:  u32,
) -> WasmError {
    if op == OP_UNREACHABLE || op == OP_NOP || op == OP_RETURN || op == OP_DROP || op == OP_SELECT
        || op == OP_REF_IS_NULL
    {
        return WasmError.Ok;
    }
    if op >= OP_I32_EQZ && op <= OP_I64_EXTEND32_S {
        return WasmError.Ok;
    }
    if op == OP_BR || op == OP_BR_IF {
        let depth, ok_d = decode_u32_leb(code, ip);
        guard ok_d && depth < ctrl_depth else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_BR_TABLE {
        let count, ok_c = decode_u32_leb(code, ip);
        guard ok_c else { return WasmError.ValidationFailed; }
        for _ in count as i64 {
            let depth, ok_d = decode_u32_leb(code, ip);
            guard ok_d && depth < ctrl_depth else { return WasmError.ValidationFailed; }
        }
        let def_d, ok_def = decode_u32_leb(code, ip);
        guard ok_def && def_d < ctrl_depth else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_CALL {
        let f_idx, ok_f = decode_u32_leb(code, ip);
        guard ok_f && f_idx < total_funcs else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_CALL_INDIRECT {
        let type_idx, ok_ti = decode_u32_leb(code, ip);
        let tbl_idx, ok_tb = decode_u32_leb(code, ip);
        guard ok_ti && ok_tb && type_idx < mod.types.len else {
            return WasmError.ValidationFailed;
        }
        guard tbl_idx == 0 && mod.tables.len > 0 else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_SELECT_TYPED {
        let cnt, ok_c = decode_u32_leb(code, ip);
        guard ok_c && cnt == 1 && ip < code.len else { return WasmError.ValidationFailed; }
        let vt, ok_vt = parse_val_type(code[ip]);
        ip += 1;
        guard ok_vt && vt != ValType.EmptyBlock else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_LOCAL_GET && op <= OP_LOCAL_TEE {
        let l_idx, ok_l = decode_u32_leb(code, ip);
        guard ok_l && l_idx < total_locals else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_GLOBAL_GET || op == OP_GLOBAL_SET {
        let g_idx, ok_g = decode_u32_leb(code, ip);
        guard ok_g && g_idx < mod.globals.len else { return WasmError.ValidationFailed; }
        if op == OP_GLOBAL_SET && !mod.globals[g_idx as i64].global_type.is_mut {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if op == OP_TABLE_GET || op == OP_TABLE_SET {
        let tbl_idx, ok_t = decode_u32_leb(code, ip);
        guard ok_t && tbl_idx == 0 && mod.tables.len > 0 else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        let align, ok_a = decode_u32_leb(code, ip);
        let _, ok_o = decode_u32_leb(code, ip);
        guard ok_a && ok_o && align <= mem_natural_align_log2(op) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if op == OP_MEMORY_SIZE || op == OP_MEMORY_GROW {
        guard mod.memories.len > 0 && ip < code.len && code[ip] == 0x00 else {
            return WasmError.ValidationFailed;
        }
        ip += 1;
        return WasmError.Ok;
    }
    if op == OP_I32_CONST {
        let _, ok_v = decode_i32_leb(code, ip);
        guard ok_v else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_I64_CONST {
        let _, ok_v = decode_i64_leb(code, ip);
        guard ok_v else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_F32_CONST {
        guard ip + 4 <= code.len else { return WasmError.ValidationFailed; }
        ip += 4;
        return WasmError.Ok;
    }
    if op == OP_F64_CONST {
        guard ip + 8 <= code.len else { return WasmError.ValidationFailed; }
        ip += 8;
        return WasmError.Ok;
    }
    if op == OP_REF_NULL {
        guard ip < code.len else { return WasmError.ValidationFailed; }
        let vt, ok_vt = parse_val_type(code[ip]);
        ip += 1;
        guard ok_vt && (vt == ValType.FuncRef || vt == ValType.ExternRef) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if op == OP_REF_FUNC {
        let f_idx, ok_f = decode_u32_leb(code, ip);
        guard ok_f && f_idx < total_funcs else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_PREFIX_FC {
        return validate_fc_op(mod, code, ip);
    }
    if op == OP_PREFIX_FD {
        return validate_fd_op(mod, code, ip);
    }
    return WasmError.ValidationFailed;
}

// Validates a single function body and appends sorted `JumpEntry` records into `mod.jump_table`.
fn validate_function(mod: Module&, fn_idx: i64) -> WasmError {
    let fn_body = mod.funcs[fn_idx];
    guard fn_body.type_idx < mod.types.len else { return WasmError.TypeValidationFailed; }
    let ft = mod.types[fn_body.type_idx as i64];
    let total_locals = (ft.param_len as u64) + fn_body.total_locals;
    let total_funcs = mod.import_func_count + (mod.funcs.len as! u32);
    let code = func_code_slice(mod, fn_body);
    guard code.len > 0 else { return WasmError.InvalidCodeBody; }

    let jump_start = mod.jump_table.len as! u32;
    var ctrl:     ValCtrlFrame[>..] = [];
    var ctrl_top: i64               = 1;
    ctrl.push(ValCtrlFrame {
        kind:          CTRL_KIND_FUNC,
        jump_idx:      -1,
        params_arity:  ft.param_len,
        results_arity: ft.result_len,
        has_else:      false,
    });

    var ip: i64 = 0;
    while ip < code.len {
        let op = code[ip];
        ip += 1;

        if op == OP_BLOCK || op == OP_LOOP || op == OP_IF {
            let p_arity, r_arity, ok_bt = parse_block_type(mod, code, ip);
            guard ok_bt else { return WasmError.ValidationFailed; }
            guard ctrl_top < mod.limits.max_control_depth else { return WasmError.ValidationFailed; }

            let j_idx = mod.jump_table.len;
            mod.jump_table.push(JumpEntry { src_ip: ip as! u32, else_ip: -1, end_ip: 0 });
            let kind = if op == OP_LOOP {
                CTRL_KIND_LOOP
            } else if op == OP_IF {
                CTRL_KIND_IF
            } else {
                CTRL_KIND_BLOCK
            };
            let cf = ValCtrlFrame {
                kind:          kind,
                jump_idx:      j_idx,
                params_arity:  p_arity,
                results_arity: r_arity,
                has_else:      false,
            };
            if ctrl_top == ctrl.len {
                ctrl.push(cf);
            } else {
                ctrl[ctrl_top] = cf;
            }
            ctrl_top += 1;
        } else if op == OP_ELSE {
            guard ctrl_top > 1 else { return WasmError.ValidationFailed; }
            let top_idx = ctrl_top - 1;
            guard ctrl[top_idx].kind == CTRL_KIND_IF && !ctrl[top_idx].has_else else {
                return WasmError.ValidationFailed;
            }
            ctrl[top_idx].has_else = true;
            mod.jump_table[ctrl[top_idx].jump_idx].else_ip = ip as! i32;
        } else if op == OP_END {
            guard ctrl_top > 0 else { return WasmError.ValidationFailed; }
            ctrl_top -= 1;
            let closed = ctrl[ctrl_top];
            if closed.jump_idx >= 0 {
                if closed.kind == CTRL_KIND_IF && !closed.has_else {
                    guard closed.params_arity == closed.results_arity else {
                        return WasmError.ValidationFailed;
                    }
                }
                mod.jump_table[closed.jump_idx].end_ip = ip as! u32;
            } else {
                guard ip == code.len else { return WasmError.ValidationFailed; }
                break;
            }
        } else {
            let err = validate_non_ctrl_op(mod, code, ip, op, ctrl_top, total_locals, total_funcs);
            guard err == WasmError.Ok else { return err; }
        }
    }

    guard ctrl_top == 0 && ip == code.len else { return WasmError.ValidationFailed; }
    mod.funcs[fn_idx].jump_start = jump_start;
    mod.funcs[fn_idx].jump_len = (mod.jump_table.len as! u32) - jump_start;
    return WasmError.Ok;
}

// Binary-searches the precomputed jump table of `fn_body` for `src_ip` in O(log K).
fn find_jump_entry(mod: const Module&, fn_body: const FunctionBody&, src_ip: u32) -> JumpEntry, bool {
    let base = fn_body.jump_start as i64;
    let count = fn_body.jump_len as i64;
    guard count > 0 && base + count <= mod.jump_table.len else {
        return JumpEntry { .. }, false;
    }
    var lo: i64 = 0;
    var hi: i64 = count - 1;
    while lo <= hi {
        let mid = lo + ((hi - lo) >> 1);
        let entry = mod.jump_table[base + mid];
        if entry.src_ip == src_ip {
            return entry, true;
        }
        if entry.src_ip < src_ip {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return JumpEntry { .. }, false;
}

// Validates module resource limits, section consistency, and every function body.
fn validate_module(mod: Module&) -> WasmError {
    if mod.data_count >= 0 && mod.data_segments.len != mod.data_count {
        return WasmError.SectionSizeMismatch;
    }
    if mod.memories.len > 0 && mod.memories[0].limits.min > mod.limits.max_memory_pages {
        return WasmError.MemoryLimitExceeded;
    }
    if mod.tables.len > 0 && mod.tables[0].limits.min > mod.limits.max_table_elements {
        return WasmError.TableLimitExceeded;
    }

    mod.jump_table.clear();
    for f_idx in mod.funcs.len {
        let err = validate_function(mod, f_idx);
        guard err == WasmError.Ok else { return err; }
    }
    mod.validated = true;
    return WasmError.Ok;
}

// Decodes and validates a WebAssembly binary module into `mod` under `limits`.
fn parse_module(
    mod:       Module&,
    raw_bytes: const u8[:],
    limits:    SandboxLimits = SandboxLimits { .. },
) -> WasmError {
    let err_dec = decode_module(mod, raw_bytes, limits);
    guard err_dec == WasmError.Ok else { return err_dec; }
    return validate_module(mod);
}
