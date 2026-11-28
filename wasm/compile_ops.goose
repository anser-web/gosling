// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly 1.0/2.0 strictly-typed numeric, memory, bulk (0xFC), and SIMD (0xFD) lowering to IR.
// Preserves all constant-folding and peephole fusion rules while enforcing W3C Section 3 typing.
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .module;
import .ir_builder;

fn compile_fc_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }

    if sub_op <= OP_FC_I64_TRUNC_SAT_F64_U {
        let in_vt = if sub_op == OP_FC_I32_TRUNC_SAT_F32_S || sub_op == OP_FC_I32_TRUNC_SAT_F32_U
            || sub_op == OP_FC_I64_TRUNC_SAT_F32_S || sub_op == OP_FC_I64_TRUNC_SAT_F32_U
        {
            ValType.F32
        } else {
            ValType.F64
        };
        let out_vt = if sub_op <= OP_FC_I32_TRUNC_SAT_F64_U { ValType.I32 } else { ValType.I64 };
        return emit_unary_op(mod, st, IrOp.ConvCold, in_vt, out_vt, 200 + sub_op);
    }
    if sub_op == OP_FC_MEMORY_INIT {
        let data_idx, ok_di = decode_u32_leb(code, ip);
        guard ok_di && ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        guard mod.memories.len > 0 && data_idx < mod.data_segments.len && data_idx <= 0x00FFFFFF else {
            return WasmError.ValidationFailed;
        }
        return emit_bulk3(mod, st, (sub_op << 24) | data_idx);
    }
    if sub_op == OP_FC_DATA_DROP {
        let data_idx, ok_di = decode_u32_leb(code, ip);
        guard ok_di && data_idx < mod.data_segments.len && data_idx <= 0x00FFFFFF else {
            return WasmError.ValidationFailed;
        }
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, imm: (sub_op << 24) | data_idx, .. });
        return WasmError.Ok;
    }
    if sub_op == OP_FC_MEMORY_COPY {
        guard ip <= code.len - 2 && code[ip] == 0x00 && code[ip + 1] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 2;
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        return emit_bulk3(mod, st, sub_op << 24);
    }
    if sub_op == OP_FC_MEMORY_FILL {
        guard ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        return emit_bulk3(mod, st, sub_op << 24);
    }
    if sub_op == OP_FC_TABLE_INIT {
        let elem_idx, ok_ei = decode_u32_leb(code, ip);
        let tbl_idx, ok_ti = decode_u32_leb(code, ip);
        guard ok_ei && ok_ti && elem_idx < mod.elem_segments.len && elem_idx <= 0x000FFFFF
            && tbl_idx < mod.tables.len
        else {
            return WasmError.ValidationFailed;
        }
        return emit_bulk3(mod, st, (sub_op << 24) | ((tbl_idx & 0xF) << 20) | elem_idx);
    }
    if sub_op == OP_FC_ELEM_DROP {
        let elem_idx, ok_ei = decode_u32_leb(code, ip);
        guard ok_ei && elem_idx < mod.elem_segments.len && elem_idx <= 0x00FFFFFF else {
            return WasmError.ValidationFailed;
        }
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, imm: (sub_op << 24) | elem_idx, .. });
        return WasmError.Ok;
    }
    if sub_op == OP_FC_TABLE_COPY {
        let dst_t, ok_dt = decode_u32_leb(code, ip);
        let src_t, ok_st = decode_u32_leb(code, ip);
        guard ok_dt && ok_st && dst_t < mod.tables.len && src_t < mod.tables.len else {
            return WasmError.ValidationFailed;
        }
        guard mod.tables[dst_t as i64].elem_type == mod.tables[src_t as i64].elem_type else {
            return WasmError.TypeValidationFailed;
        }
        return emit_bulk3(mod, st, (sub_op << 24) | (dst_t << 4) | src_t);
    }
    if sub_op >= OP_FC_TABLE_GROW && sub_op <= OP_FC_TABLE_FILL {
        let tbl_idx, ok_ti = decode_u32_leb(code, ip);
        guard ok_ti && tbl_idx < mod.tables.len else { return WasmError.ValidationFailed; }
        let elem_vt = mod.tables[tbl_idx as i64].elem_type;
        if sub_op == OP_FC_TABLE_SIZE {
            let dst = if cur_unreach(st) { 0 } else { home_slot(st, st.vstack_len) };
            return emit_push(mod, st, IrInstr { op: IrOp.BulkOp, r0: dst, imm: (sub_op << 24) | tbl_idx, .. }, ValType.I32);
        }
        if sub_op == OP_FC_TABLE_GROW {
            return emit_binary_op(mod, st, IrOp.BulkOp, elem_vt, ValType.I32, ValType.I32, (sub_op << 24) | tbl_idx);
        }
        return emit_bulk3(mod, st, (sub_op << 24) | tbl_idx, ValType.I32, elem_vt);
    }
    return WasmError.ValidationFailed;
}

fn compile_fd_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }
    mod.uses_v128 = true;

    if sub_op == OP_SIMD_V128_LOAD || sub_op == OP_SIMD_V128_STORE {
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        let align, ok_a = decode_u32_leb(code, ip);
        let offset, ok_o = decode_u32_leb(code, ip);
        guard ok_a && ok_o && align <= 4 else { return WasmError.ValidationFailed; }
        if sub_op == OP_SIMD_V128_LOAD {
            return emit_unary_op(mod, st, IrOp.V128Load, ValType.I32, ValType.V128, offset);
        }
        let base_v, val_v, ok = pop2_typed(st, ValType.I32, ValType.V128);
        guard ok else { return WasmError.TypeValidationFailed; }
        if !cur_unreach(st) {
            let base_d = st.vstack_len;
            let r_base = ensure_in_reg(mod, st, base_v, base_d);
            let r_val = ensure_in_reg(mod, st, val_v, base_d + 1);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.V128Store, r1: r_base, r2: r_val, imm: offset, .. });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_V128_CONST {
        guard ip <= code.len - 16 else { return WasmError.ValidationFailed; }
        let lo = core::read_le_u64(code, ip);
        let hi = core::read_le_u64(code, ip + 8);
        ip += 16;
        guard push_vslot(st, VSlot { kind: VK_CONST128, vt: ValType.V128, bits: lo, bits_hi: hi, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_I8X16_SPLAT || sub_op == OP_SIMD_I16X8_SPLAT || sub_op == OP_SIMD_I32X4_SPLAT {
        return emit_unary_op(mod, st, IrOp.SimdOp, ValType.I32, ValType.V128, sub_op);
    }
    if sub_op == OP_SIMD_I64X2_SPLAT {
        return emit_unary_op(mod, st, IrOp.SimdOp, ValType.I64, ValType.V128, sub_op);
    }
    if sub_op == OP_SIMD_V128_NOT {
        return emit_unary_op(mod, st, IrOp.SimdOp, ValType.V128, ValType.V128, sub_op);
    }
    if sub_op == OP_SIMD_I8X16_BITMASK {
        return emit_unary_op(mod, st, IrOp.SimdOp, ValType.V128, ValType.I32, sub_op);
    }
    if sub_op == OP_SIMD_I8X16_EQ || sub_op == OP_SIMD_I8X16_NE || sub_op == OP_SIMD_V128_AND
        || sub_op == OP_SIMD_V128_ANDNOT || sub_op == OP_SIMD_V128_OR || sub_op == OP_SIMD_V128_XOR
        || sub_op == OP_SIMD_I8X16_ADD || sub_op == OP_SIMD_I8X16_SUB || sub_op == OP_SIMD_I32X4_ADD
        || sub_op == OP_SIMD_I32X4_SUB || sub_op == OP_SIMD_I64X2_ADD || sub_op == OP_SIMD_I64X2_SUB
    {
        return emit_binary_op(mod, st, IrOp.SimdOp, ValType.V128, ValType.V128, ValType.V128, sub_op);
    }
    return WasmError.ValidationFailed;
}

fn compile_i32_binop(mod: Module&, st: CompState&, op: u8) -> WasmError {
    let a, b, ok = pop2_typed(st, ValType.I32, ValType.I32);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_unreach(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I32, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack_len;
    let dst = home_slot(st, base_d);
    let non_trapping = op != OP_I32_DIV_S && op != OP_I32_DIV_U && op != OP_I32_REM_S && op != OP_I32_REM_U;

    if a.kind == VK_CONST32 && b.kind == VK_CONST32 && non_trapping {
        let ua = a.bits as! u32;
        let ub = b.bits as! u32;
        let out_u = match op {
            OP_I32_ADD => ua + ub,
            OP_I32_SUB => ua - ub,
            OP_I32_MUL => ua * ub,
            OP_I32_AND => ua & ub,
            OP_I32_OR => ua | ub,
            OP_I32_XOR => ua ^ ub,
            OP_I32_SHL => ua << (ub & 31),
            OP_I32_SHR_S => ((ua as! i32) >> (ub & 31)) as! u32,
            OP_I32_SHR_U => ua >> (ub & 31),
            OP_I32_ROTL => core::rotl32(ua, ub),
            _ => core::rotr32(ua, ub),
        };
        guard push_vslot(st, VSlot { kind: VK_CONST32, vt: ValType.I32, bits: out_u, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }

    var lhs = a;
    var rhs = b;
    let commutative = op == OP_I32_ADD || op == OP_I32_MUL || op == OP_I32_AND || op == OP_I32_OR || op == OP_I32_XOR;
    if commutative && lhs.kind == VK_CONST32 && rhs.kind != VK_CONST32 {
        let tmp = lhs;
        lhs = rhs;
        rhs = tmp;
    }

    if rhs.kind == VK_CONST32 && non_trapping {
        if op == OP_I32_ROTL && lhs.kind == VK_TEMP && is_last_ir(st.last_dst_ir, mod.ir.len)
            && mod.ir[st.last_dst_ir].r0 == lhs.reg
        {
            let prev = mod.ir[st.last_dst_ir];
            if prev.op == IrOp.I32Xor || prev.op == IrOp.I32Add {
                let fused = if prev.op == IrOp.I32Xor { IrOp.I32XorRotlImm } else { IrOp.I32AddRotlImm };
                return finish_fused(mod, st, IrInstr {
                    op: fused, r0: dst, r1: prev.r1, r2: prev.r2, imm: rhs.bits as! u32,
                }, ValType.I32);
            }
        }
        let r_a = ensure_in_reg(mod, st, lhs, base_d);
        let imm_op = match op {
            OP_I32_ADD => IrOp.I32AddImm,
            OP_I32_SUB => IrOp.I32SubImm,
            OP_I32_MUL => IrOp.I32MulImm,
            OP_I32_AND => IrOp.I32AndImm,
            OP_I32_OR => IrOp.I32OrImm,
            OP_I32_XOR => IrOp.I32XorImm,
            OP_I32_SHL => IrOp.I32ShlImm,
            OP_I32_SHR_S => IrOp.I32ShrSImm,
            OP_I32_SHR_U => IrOp.I32ShrUImm,
            OP_I32_ROTL => IrOp.I32RotlImm,
            _ => IrOp.I32RotrImm,
        };
        return emit_push(mod, st, IrInstr { op: imm_op, r0: dst, r1: r_a, imm: rhs.bits as! u32, .. }, ValType.I32);
    }

    if op == OP_I32_XOR && is_last_ir(st.last_dst_ir, mod.ir.len) && mod.ir[st.last_dst_ir].op == IrOp.I32ShrUImm {
        let prev = mod.ir[st.last_dst_ir];
        let a_is_prev = lhs.kind == VK_TEMP && lhs.reg == prev.r0
            && (rhs.kind == VK_LOCAL || rhs.kind == VK_TEMP) && rhs.reg != prev.r0;
        let b_is_prev = rhs.kind == VK_TEMP && rhs.reg == prev.r0
            && (lhs.kind == VK_LOCAL || lhs.kind == VK_TEMP) && lhs.reg != prev.r0;
        if a_is_prev || b_is_prev {
            let other_r = if a_is_prev { rhs.reg } else { lhs.reg };
            return finish_fused(mod, st, IrInstr {
                op: IrOp.I32XorShrUImm, r0: dst, r1: other_r, r2: prev.r1, imm: prev.imm,
            }, ValType.I32);
        }
    }

    let r_a = ensure_in_reg(mod, st, lhs, base_d);
    let r_b = ensure_in_reg(mod, st, rhs, base_d + 1);
    let reg_op = match op {
        OP_I32_ADD => IrOp.I32Add,
        OP_I32_SUB => IrOp.I32Sub,
        OP_I32_MUL => IrOp.I32Mul,
        OP_I32_DIV_S => IrOp.I32DivS,
        OP_I32_DIV_U => IrOp.I32DivU,
        OP_I32_REM_S => IrOp.I32RemS,
        OP_I32_REM_U => IrOp.I32RemU,
        OP_I32_AND => IrOp.I32And,
        OP_I32_OR => IrOp.I32Or,
        OP_I32_XOR => IrOp.I32Xor,
        OP_I32_SHL => IrOp.I32Shl,
        OP_I32_SHR_S => IrOp.I32ShrS,
        OP_I32_SHR_U => IrOp.I32ShrU,
        OP_I32_ROTL => IrOp.I32Rotl,
        _ => IrOp.I32Rotr,
    };
    return emit_push(mod, st, IrInstr { op: reg_op, r0: dst, r1: r_a, r2: r_b, .. }, ValType.I32);
}

fn compile_i32_cmp(mod: Module&, st: CompState&, op: u8) -> WasmError {
    let a, b, ok = pop2_typed(st, ValType.I32, ValType.I32);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_unreach(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I32, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack_len;
    let dst = home_slot(st, base_d);

    var lhs = a;
    var rhs = b;
    var cmp_op = op;
    if lhs.kind == VK_CONST32 && rhs.kind != VK_CONST32 {
        let tmp = lhs;
        lhs = rhs;
        rhs = tmp;
        cmp_op = match op {
            OP_I32_LT_S => OP_I32_GT_S,
            OP_I32_GT_S => OP_I32_LT_S,
            OP_I32_LE_S => OP_I32_GE_S,
            OP_I32_GE_S => OP_I32_LE_S,
            OP_I32_LT_U => OP_I32_GT_U,
            OP_I32_GT_U => OP_I32_LT_U,
            OP_I32_LE_U => OP_I32_GE_U,
            OP_I32_GE_U => OP_I32_LE_U,
            _ => op,
        };
    }

    if rhs.kind == VK_CONST32 {
        let r_a = ensure_in_reg(mod, st, lhs, base_d);
        let ir_op = match cmp_op {
            OP_I32_EQ => IrOp.I32EqImm,
            OP_I32_NE => IrOp.I32NeImm,
            OP_I32_LT_S => IrOp.I32LtSImm,
            OP_I32_LT_U => IrOp.I32LtUImm,
            OP_I32_GT_S => IrOp.I32GtSImm,
            OP_I32_GT_U => IrOp.I32GtUImm,
            OP_I32_LE_S => IrOp.I32LeSImm,
            OP_I32_LE_U => IrOp.I32LeUImm,
            OP_I32_GE_S => IrOp.I32GeSImm,
            _ => IrOp.I32GeUImm,
        };
        return emit_push(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, imm: rhs.bits as! u32, .. }, ValType.I32, true);
    }

    let r_a = ensure_in_reg(mod, st, lhs, base_d);
    let r_b = ensure_in_reg(mod, st, rhs, base_d + 1);
    let ir_op = match cmp_op {
        OP_I32_EQ => IrOp.I32Eq,
        OP_I32_NE => IrOp.I32Ne,
        OP_I32_LT_S => IrOp.I32LtS,
        OP_I32_LT_U => IrOp.I32LtU,
        OP_I32_GT_S => IrOp.I32GtS,
        OP_I32_GT_U => IrOp.I32GtU,
        OP_I32_LE_S => IrOp.I32LeS,
        OP_I32_LE_U => IrOp.I32LeU,
        OP_I32_GE_S => IrOp.I32GeS,
        _ => IrOp.I32GeU,
    };
    return emit_push(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. }, ValType.I32, true);
}

fn compile_numeric_op(mod: Module&, st: CompState&, op: u8) -> WasmError {
    if op >= OP_I32_EQ && op <= OP_I32_GE_U { return compile_i32_cmp(mod, st, op); }
    if op >= OP_I32_ADD && op <= OP_I32_ROTR { return compile_i32_binop(mod, st, op); }
    if op == OP_I32_EQZ || (op >= OP_I32_CLZ && op <= OP_I32_POPCNT) {
        let ir_op = match op {
            OP_I32_EQZ => IrOp.I32Eqz,
            OP_I32_CLZ => IrOp.I32Clz,
            OP_I32_CTZ => IrOp.I32Ctz,
            _ => IrOp.I32Popcnt,
        };
        return emit_unary_op(mod, st, ir_op, ValType.I32, ValType.I32, 0, op == OP_I32_EQZ);
    }
    if op == OP_I64_EQZ || (op >= OP_I64_CLZ && op <= OP_I64_POPCNT) {
        let ir_op = match op {
            OP_I64_EQZ => IrOp.I64Eqz,
            OP_I64_CLZ => IrOp.I64Clz,
            OP_I64_CTZ => IrOp.I64Ctz,
            _ => IrOp.I64Popcnt,
        };
        let out_vt = if op == OP_I64_EQZ { ValType.I32 } else { ValType.I64 };
        return emit_unary_op(mod, st, ir_op, ValType.I64, out_vt);
    }
    if op >= OP_I64_EQ && op <= OP_I64_GE_U {
        let ir_op = match op {
            OP_I64_EQ => IrOp.I64Eq,
            OP_I64_NE => IrOp.I64Ne,
            OP_I64_LT_S => IrOp.I64LtS,
            OP_I64_LT_U => IrOp.I64LtU,
            OP_I64_GT_S => IrOp.I64GtS,
            OP_I64_GT_U => IrOp.I64GtU,
            OP_I64_LE_S => IrOp.I64LeS,
            OP_I64_LE_U => IrOp.I64LeU,
            OP_I64_GE_S => IrOp.I64GeS,
            _ => IrOp.I64GeU,
        };
        return emit_binary_op(mod, st, ir_op, ValType.I64, ValType.I64, ValType.I32);
    }
    if op >= OP_I64_ADD && op <= OP_I64_ROTR {
        let a, b, ok = pop2_typed(st, ValType.I64, ValType.I64);
        guard ok else { return WasmError.TypeValidationFailed; }
        if cur_unreach(st) {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
        let base_d = st.vstack_len;
        let dst = home_slot(st, base_d);
        if op == OP_I64_MUL && (b.kind == VK_CONST64 || a.kind == VK_CONST64) {
            let lhs = if b.kind == VK_CONST64 { a } else { b };
            let cval = if b.kind == VK_CONST64 { b.bits } else { a.bits };
            if lhs.kind == VK_TEMP && is_last_ir(st.last_dst_ir, mod.ir.len)
                && mod.ir[st.last_dst_ir].op == IrOp.I64Xor && mod.ir[st.last_dst_ir].r0 == lhs.reg
            {
                let cidx = add_const64(mod, cval);
                if cidx < 256 {
                    let prev = mod.ir[st.last_dst_ir];
                    return finish_fused(mod, st, IrInstr {
                        op: IrOp.I64XorMulConst, r0: dst, r1: prev.r1, r2: prev.r2, imm: cidx,
                    }, ValType.I64);
                }
            }
            let r_a = ensure_in_reg(mod, st, lhs, base_d);
            let cidx = add_const64(mod, cval);
            return emit_push(mod, st, IrInstr { op: IrOp.I64MulConst, r0: dst, r1: r_a, imm: cidx, .. }, ValType.I64);
        }
        if op == OP_I64_SHR_U && b.kind == VK_CONST64 {
            let r_a = ensure_in_reg(mod, st, a, base_d);
            return emit_push(mod, st, IrInstr {
                op: IrOp.I64ShrUImm, r0: dst, r1: r_a, imm: (b.bits & 63) as! u32, ..
            }, ValType.I64);
        }
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let r_b = ensure_in_reg(mod, st, b, base_d + 1);
        let ir_op = match op {
            OP_I64_ADD => IrOp.I64Add,
            OP_I64_SUB => IrOp.I64Sub,
            OP_I64_MUL => IrOp.I64Mul,
            OP_I64_DIV_S => IrOp.I64DivS,
            OP_I64_DIV_U => IrOp.I64DivU,
            OP_I64_REM_S => IrOp.I64RemS,
            OP_I64_REM_U => IrOp.I64RemU,
            OP_I64_AND => IrOp.I64And,
            OP_I64_OR => IrOp.I64Or,
            OP_I64_XOR => IrOp.I64Xor,
            OP_I64_SHL => IrOp.I64Shl,
            OP_I64_SHR_S => IrOp.I64ShrS,
            OP_I64_SHR_U => IrOp.I64ShrU,
            OP_I64_ROTL => IrOp.I64Rotl,
            _ => IrOp.I64Rotr,
        };
        return emit_push(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. }, ValType.I64);
    }
    if op >= OP_F32_EQ && op <= OP_F32_GE {
        return emit_binary_op(mod, st, IrOp.F32Cmp, ValType.F32, ValType.F32, ValType.I32, op - OP_F32_EQ);
    }
    if op >= OP_F64_EQ && op <= OP_F64_GE {
        let a, b, ok = pop2_typed(st, ValType.F64, ValType.F64);
        guard ok else { return WasmError.TypeValidationFailed; }
        if cur_unreach(st) {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I32, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
        let base_d = st.vstack_len;
        let dst = home_slot(st, base_d);
        var lhs = a;
        var rhs = b;
        var cmp_sub: u32 = op - OP_F64_EQ;
        if lhs.kind == VK_CONST64 && rhs.kind != VK_CONST64 {
            let tmp = lhs;
            lhs = rhs;
            rhs = tmp;
            cmp_sub = match cmp_sub {
                FCMP_LT => FCMP_GT,
                FCMP_GT => FCMP_LT,
                FCMP_LE => FCMP_GE,
                FCMP_GE => FCMP_LE,
                _ => cmp_sub,
            };
        }
        if rhs.kind == VK_CONST64 {
            let r_a = ensure_in_reg(mod, st, lhs, base_d);
            let cidx = add_const64(mod, rhs.bits);
            return emit_push(mod, st, IrInstr {
                op: IrOp.F64CmpConst, r0: dst, r1: r_a, r2: cmp_sub as! u8, imm: cidx,
            }, ValType.I32, true);
        }
        let r_a = ensure_in_reg(mod, st, lhs, base_d);
        let r_b = ensure_in_reg(mod, st, rhs, base_d + 1);
        return emit_push(mod, st, IrInstr { op: IrOp.F64Cmp, r0: dst, r1: r_a, r2: r_b, imm: cmp_sub }, ValType.I32, true);
    }
    if op >= OP_F32_ABS && op <= OP_F32_SQRT {
        return emit_unary_op(mod, st, IrOp.F32Unary, ValType.F32, ValType.F32, op - OP_F32_ABS);
    }
    if op >= OP_F32_ADD && op <= OP_F32_COPYSIGN {
        if op <= OP_F32_DIV {
            let ir_op = match op {
                OP_F32_ADD => IrOp.F32Add,
                OP_F32_SUB => IrOp.F32Sub,
                OP_F32_MUL => IrOp.F32Mul,
                _ => IrOp.F32Div,
            };
            return emit_binary_op(mod, st, ir_op, ValType.F32, ValType.F32, ValType.F32);
        }
        return emit_binary_op(mod, st, IrOp.F32MinMax, ValType.F32, ValType.F32, ValType.F32, op - OP_F32_MIN);
    }
    if op >= OP_F64_ABS && op <= OP_F64_SQRT {
        return emit_unary_op(mod, st, IrOp.F64Unary, ValType.F64, ValType.F64, op - OP_F64_ABS);
    }
    if op >= OP_F64_ADD && op <= OP_F64_COPYSIGN {
        let a, b, ok = pop2_typed(st, ValType.F64, ValType.F64);
        guard ok else { return WasmError.TypeValidationFailed; }
        if cur_unreach(st) {
            guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.F64, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
        let base_d = st.vstack_len;
        let dst = home_slot(st, base_d);
        if (op == OP_F64_ADD || op == OP_F64_MUL) && (b.kind == VK_CONST64 || a.kind == VK_CONST64) {
            let lhs = if b.kind == VK_CONST64 { a } else { b };
            let cval = if b.kind == VK_CONST64 { b.bits } else { a.bits };
            let r_a = ensure_in_reg(mod, st, lhs, base_d);
            let cidx = add_const64(mod, cval);
            let ir_op = if op == OP_F64_ADD { IrOp.F64AddConst } else { IrOp.F64MulConst };
            return emit_push(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, imm: cidx, .. }, ValType.F64);
        }
        if op == OP_F64_SUB && b.kind == VK_CONST64 {
            let r_a = ensure_in_reg(mod, st, a, base_d);
            let cidx = add_const64(mod, b.bits);
            return emit_push(mod, st, IrInstr { op: IrOp.F64SubConst, r0: dst, r1: r_a, imm: cidx, .. }, ValType.F64);
        }
        if op == OP_F64_ADD && is_last_ir(st.last_dst_ir, mod.ir.len) {
            let prev = mod.ir[st.last_dst_ir];
            if prev.op == IrOp.F64Mul || prev.op == IrOp.F64Sub {
                let a_is_prev = a.kind == VK_TEMP && a.reg == prev.r0 && (b.kind == VK_LOCAL || b.kind == VK_TEMP) && b.reg != prev.r0;
                let b_is_prev = b.kind == VK_TEMP && b.reg == prev.r0 && (a.kind == VK_LOCAL || a.kind == VK_TEMP) && a.reg != prev.r0;
                if a_is_prev || b_is_prev {
                    let other_r = if a_is_prev { b.reg } else { a.reg };
                    let fused = if prev.op == IrOp.F64Mul { IrOp.F64MulAdd } else { IrOp.F64SubAdd };
                    return finish_fused(mod, st, IrInstr {
                        op: fused, r0: dst, r1: prev.r1, r2: prev.r2, imm: other_r,
                    }, ValType.F64);
                }
            }
        }
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let r_b = ensure_in_reg(mod, st, b, base_d + 1);
        if op <= OP_F64_DIV {
            let ir_op = match op {
                OP_F64_ADD => IrOp.F64Add,
                OP_F64_SUB => IrOp.F64Sub,
                OP_F64_MUL => IrOp.F64Mul,
                _ => IrOp.F64Div,
            };
            return emit_push(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. }, ValType.F64);
        }
        return emit_push(mod, st, IrInstr { op: IrOp.F64MinMax, r0: dst, r1: r_a, r2: r_b, imm: op - OP_F64_MIN }, ValType.F64);
    }

    // Conversion & sign-extension opcodes (0xA7..0xC4)
    let in_vt = match op {
        OP_I32_WRAP_I64 => ValType.I64,
        OP_I32_TRUNC_F32_S => ValType.F32,
        OP_I32_TRUNC_F32_U => ValType.F32,
        OP_I32_TRUNC_F64_S => ValType.F64,
        OP_I32_TRUNC_F64_U => ValType.F64,
        OP_I64_EXTEND_I32_S => ValType.I32,
        OP_I64_EXTEND_I32_U => ValType.I32,
        OP_I64_TRUNC_F32_S => ValType.F32,
        OP_I64_TRUNC_F32_U => ValType.F32,
        OP_I64_TRUNC_F64_S => ValType.F64,
        OP_I64_TRUNC_F64_U => ValType.F64,
        OP_F32_CONVERT_I32_S => ValType.I32,
        OP_F32_CONVERT_I32_U => ValType.I32,
        OP_F32_CONVERT_I64_S => ValType.I64,
        OP_F32_CONVERT_I64_U => ValType.I64,
        OP_F32_DEMOTE_F64 => ValType.F64,
        OP_F64_CONVERT_I32_S => ValType.I32,
        OP_F64_CONVERT_I32_U => ValType.I32,
        OP_F64_CONVERT_I64_S => ValType.I64,
        OP_F64_CONVERT_I64_U => ValType.I64,
        OP_F64_PROMOTE_F32 => ValType.F32,
        OP_I32_REINTERPRET_F32 => ValType.F32,
        OP_I64_REINTERPRET_F64 => ValType.F64,
        OP_F32_REINTERPRET_I32 => ValType.I32,
        OP_F64_REINTERPRET_I64 => ValType.I64,
        OP_I32_EXTEND8_S => ValType.I32,
        OP_I32_EXTEND16_S => ValType.I32,
        _ => ValType.I64,
    };
    let out_vt = match op {
        OP_I32_WRAP_I64 => ValType.I32,
        OP_I32_TRUNC_F32_S => ValType.I32,
        OP_I32_TRUNC_F32_U => ValType.I32,
        OP_I32_TRUNC_F64_S => ValType.I32,
        OP_I32_TRUNC_F64_U => ValType.I32,
        OP_I64_EXTEND_I32_S => ValType.I64,
        OP_I64_EXTEND_I32_U => ValType.I64,
        OP_I64_TRUNC_F32_S => ValType.I64,
        OP_I64_TRUNC_F32_U => ValType.I64,
        OP_I64_TRUNC_F64_S => ValType.I64,
        OP_I64_TRUNC_F64_U => ValType.I64,
        OP_F32_CONVERT_I32_S => ValType.F32,
        OP_F32_CONVERT_I32_U => ValType.F32,
        OP_F32_CONVERT_I64_S => ValType.F32,
        OP_F32_CONVERT_I64_U => ValType.F32,
        OP_F32_DEMOTE_F64 => ValType.F32,
        OP_F64_CONVERT_I32_S => ValType.F64,
        OP_F64_CONVERT_I32_U => ValType.F64,
        OP_F64_CONVERT_I64_S => ValType.F64,
        OP_F64_CONVERT_I64_U => ValType.F64,
        OP_F64_PROMOTE_F32 => ValType.F64,
        OP_I32_REINTERPRET_F32 => ValType.I32,
        OP_I64_REINTERPRET_F64 => ValType.I64,
        OP_F32_REINTERPRET_I32 => ValType.F32,
        OP_F64_REINTERPRET_I64 => ValType.F64,
        OP_I32_EXTEND8_S => ValType.I32,
        OP_I32_EXTEND16_S => ValType.I32,
        _ => ValType.I64,
    };
    let a, ok = pop_typed(st, in_vt);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_unreach(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: out_vt, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_I64_EXTEND_I32_U {
        if a.kind == VK_CONST32 {
            guard push_vslot(st, VSlot { kind: VK_CONST64, vt: ValType.I64, bits: a.bits & 0xFFFFFFFF, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
        if a.kind == VK_LOCAL || a.kind == VK_TEMP {
            guard push_vslot(st, VSlot { kind: a.kind, vt: ValType.I64, reg: a.reg, bits: a.bits, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
    }
    if op == OP_I32_REINTERPRET_F32 || op == OP_I64_REINTERPRET_F64
        || op == OP_F32_REINTERPRET_I32 || op == OP_F64_REINTERPRET_I64
    {
        guard push_vslot(st, VSlot { kind: a.kind, vt: out_vt, reg: a.reg, bits: a.bits, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    let base_d = st.vstack_len;
    let r_a = ensure_in_reg(mod, st, a, base_d);
    let dst = home_slot(st, base_d);
    let fast_conv = match op {
        OP_I32_WRAP_I64 => IrOp.I32WrapI64,
        OP_I64_EXTEND_I32_S => IrOp.I64ExtendI32S,
        OP_I64_EXTEND_I32_U => IrOp.I64ExtendI32U,
        OP_F64_CONVERT_I32_S => IrOp.F64ConvertI32S,
        OP_F64_CONVERT_I32_U => IrOp.F64ConvertI32U,
        OP_F32_CONVERT_I32_S => IrOp.F32ConvertI32S,
        OP_F32_CONVERT_I32_U => IrOp.F32ConvertI32U,
        OP_F64_PROMOTE_F32 => IrOp.F64PromoteF32,
        OP_F32_DEMOTE_F64 => IrOp.F32DemoteF64,
        OP_I32_EXTEND8_S => IrOp.I32Extend8S,
        OP_I32_EXTEND16_S => IrOp.I32Extend16S,
        OP_I64_EXTEND8_S => IrOp.I64Extend8S,
        OP_I64_EXTEND16_S => IrOp.I64Extend16S,
        OP_I64_EXTEND32_S => IrOp.I64Extend32S,
        _ => IrOp.ConvCold,
    };
    return emit_push(mod, st, IrInstr { op: fast_conv, r0: dst, r1: r_a, imm: op, .. }, out_vt);
}

fn compile_memory_op(mod: Module&, st: CompState&, op: u8, code: const u8[:], ip: i64&) -> WasmError {
    guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
    let align, ok_a = decode_u32_leb(code, ip);
    let offset, ok_o = decode_u32_leb(code, ip);
    guard ok_a && ok_o && align <= mem_natural_align_log2(op) else { return WasmError.ValidationFailed; }

    if op >= OP_I32_STORE && op <= OP_I64_STORE32 {
        let val_vt = match op {
            OP_I64_STORE => ValType.I64,
            OP_I64_STORE8 => ValType.I64,
            OP_I64_STORE16 => ValType.I64,
            OP_I64_STORE32 => ValType.I64,
            OP_F32_STORE => ValType.F32,
            OP_F64_STORE => ValType.F64,
            _ => ValType.I32,
        };
        let base_v, val_v, ok = pop2_typed(st, ValType.I32, val_vt);
        guard ok else { return WasmError.TypeValidationFailed; }
        guard !cur_unreach(st) else { return WasmError.Ok; }
        let base_d = st.vstack_len;
        let can_fuse_add = offset == 0 && base_v.kind == VK_TEMP && is_last_ir(st.last_dst_ir, mod.ir.len)
            && mod.ir[st.last_dst_ir].op == IrOp.I32AddImm && mod.ir[st.last_dst_ir].r0 == base_v.reg;
        if op == OP_I32_STORE8 && val_v.kind == VK_CONST32 {
            if can_fuse_add {
                let prev = mod.ir[st.last_dst_ir];
                mod.ir[st.last_dst_ir] = IrInstr {
                    op: IrOp.I32Store8ImmAdd, r0: (val_v.bits & 0xFF) as! u8, r1: prev.r1, imm: prev.imm, ..
                };
                clear_peephole(st);
                return WasmError.Ok;
            }
            let r_base = ensure_in_reg(mod, st, base_v, base_d);
            let _ = emit_ir(mod, st, IrInstr {
                op: IrOp.I32Store8Imm, r0: (val_v.bits & 0xFF) as! u8, r1: r_base, imm: offset, ..
            });
            return WasmError.Ok;
        }
        if (op == OP_I32_STORE || op == OP_F32_STORE) && can_fuse_add
            && (val_v.kind == VK_LOCAL || val_v.kind == VK_TEMP) && val_v.reg != base_v.reg
        {
            let prev = mod.ir[st.last_dst_ir];
            mod.ir[st.last_dst_ir] = IrInstr {
                op: IrOp.I32StoreAdd, r1: prev.r1, r2: val_v.reg, imm: prev.imm, ..
            };
            clear_peephole(st);
            return WasmError.Ok;
        }
        let r_base = ensure_in_reg(mod, st, base_v, base_d);
        let r_val = ensure_in_reg(mod, st, val_v, base_d + 1);
        let ir_op = match op {
            OP_I32_STORE => IrOp.I32Store,
            OP_I64_STORE => IrOp.I64Store,
            OP_F32_STORE => IrOp.I32Store,
            OP_F64_STORE => IrOp.I64Store,
            OP_I32_STORE8 => IrOp.I32Store8,
            OP_I32_STORE16 => IrOp.I32Store16,
            OP_I64_STORE8 => IrOp.I64Store8,
            OP_I64_STORE16 => IrOp.I64Store16,
            _ => IrOp.I64Store32,
        };
        let _ = emit_ir(mod, st, IrInstr { op: ir_op, r1: r_base, r2: r_val, imm: offset, .. });
        return WasmError.Ok;
    }

    let load_vt = match op {
        OP_I64_LOAD => ValType.I64,
        OP_I64_LOAD8_S => ValType.I64,
        OP_I64_LOAD8_U => ValType.I64,
        OP_I64_LOAD16_S => ValType.I64,
        OP_I64_LOAD16_U => ValType.I64,
        OP_I64_LOAD32_S => ValType.I64,
        OP_I64_LOAD32_U => ValType.I64,
        OP_F32_LOAD => ValType.F32,
        OP_F64_LOAD => ValType.F64,
        _ => ValType.I32,
    };
    let base_v, ok = pop_typed(st, ValType.I32);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_unreach(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: load_vt, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack_len;
    let dst = home_slot(st, base_d);
    if (op == OP_I32_LOAD8_U || op == OP_I32_LOAD || op == OP_F32_LOAD) && offset == 0
        && base_v.kind == VK_TEMP && is_last_ir(st.last_dst_ir, mod.ir.len)
        && mod.ir[st.last_dst_ir].op == IrOp.I32AddImm && mod.ir[st.last_dst_ir].r0 == base_v.reg
    {
        let prev = mod.ir[st.last_dst_ir];
        let fused = if op == OP_I32_LOAD8_U { IrOp.I32Load8UAdd } else { IrOp.I32LoadAdd };
        return finish_fused(mod, st, IrInstr { op: fused, r0: dst, r1: prev.r1, imm: prev.imm, .. }, load_vt);
    }
    let r_base = ensure_in_reg(mod, st, base_v, base_d);
    let ir_op = match op {
        OP_I32_LOAD => IrOp.I32Load,
        OP_I64_LOAD => IrOp.I64Load,
        OP_F32_LOAD => IrOp.F32Load,
        OP_F64_LOAD => IrOp.F64Load,
        OP_I32_LOAD8_S => IrOp.I32Load8S,
        OP_I32_LOAD8_U => IrOp.I32Load8U,
        OP_I32_LOAD16_S => IrOp.I32Load16S,
        OP_I32_LOAD16_U => IrOp.I32Load16U,
        OP_I64_LOAD8_S => IrOp.I64Load8S,
        OP_I64_LOAD8_U => IrOp.I64Load8U,
        OP_I64_LOAD16_S => IrOp.I64Load16S,
        OP_I64_LOAD16_U => IrOp.I64Load16U,
        OP_I64_LOAD32_S => IrOp.I64Load32S,
        _ => IrOp.I64Load32U,
    };
    return emit_push(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_base, imm: offset, .. }, load_vt);
}
