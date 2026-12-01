// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Strictly-typed WebAssembly scalar numeric, comparison, and conversion lowering to register IR.
// Preserves constant folding, immediate specialization, and ARX/FMA peephole fusion.
namespace gosling;

import std;
import core.math;
import .types;
import .opcodes;
import .ir;
import .module;
import .ir_builder;

fn compile_i32_binop(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, op: u8) -> WasmError {
    let a, b, ok = pop2_typed(st, ValType.I32, ValType.I32);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I32, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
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
            OP_I32_ROTL => rotl32(ua, ub),
            _ => rotr32(ua, ub),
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

    let lidx = st.last_dst_ir;
    if rhs.kind == VK_CONST32 && non_trapping {
        if op == OP_I32_ROTL && lhs.kind == VK_TEMP && lidx >= 0 && lidx < ir.len && lidx == ir.len - 1 {
            let prev = ir[lidx];
            if prev.r0 == lhs.reg && (prev.op == IrOp.I32Xor || prev.op == IrOp.I32Add) {
                let fused = if prev.op == IrOp.I32Xor { IrOp.I32XorRotlImm } else { IrOp.I32AddRotlImm };
                return finish_fused(ir, st, IrInstr {
                    op: fused, r0: dst, r1: prev.r1, r2: prev.r2, imm: rhs.bits as! u32,
                }, ValType.I32);
            }
        }
        let r_a = ensure_in_reg(ir, const64, st, lhs, base_d);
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
        return emit_push(ir, st, IrInstr { op: imm_op, r0: dst, r1: r_a, imm: rhs.bits as! u32, .. }, ValType.I32);
    }

    if op == OP_I32_XOR && lidx >= 0 && lidx < ir.len && lidx == ir.len - 1 {
        let prev = ir[lidx];
        if prev.op == IrOp.I32ShrUImm {
            let a_is_prev = lhs.kind == VK_TEMP && lhs.reg == prev.r0
                && (rhs.kind == VK_LOCAL || rhs.kind == VK_TEMP) && rhs.reg != prev.r0;
            let b_is_prev = rhs.kind == VK_TEMP && rhs.reg == prev.r0
                && (lhs.kind == VK_LOCAL || lhs.kind == VK_TEMP) && lhs.reg != prev.r0;
            if a_is_prev || b_is_prev {
                let other_r = if a_is_prev { rhs.reg } else { lhs.reg };
                return finish_fused(ir, st, IrInstr {
                    op: IrOp.I32XorShrUImm, r0: dst, r1: other_r, r2: prev.r1, imm: prev.imm,
                }, ValType.I32);
            }
        }
    }

    let r_a = ensure_in_reg(ir, const64, st, lhs, base_d);
    let r_b = ensure_in_reg(ir, const64, st, rhs, base_d + 1);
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
    return emit_push(ir, st, IrInstr { op: reg_op, r0: dst, r1: r_a, r2: r_b, .. }, ValType.I32);
}

fn compile_i32_cmp(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, op: u8) -> WasmError {
    let a, b, ok = pop2_typed(st, ValType.I32, ValType.I32);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I32, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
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
        let r_a = ensure_in_reg(ir, const64, st, lhs, base_d);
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
        return emit_push(ir, st, IrInstr { op: ir_op, r0: dst, r1: r_a, imm: rhs.bits as! u32, .. }, ValType.I32, true);
    }

    let r_a = ensure_in_reg(ir, const64, st, lhs, base_d);
    let r_b = ensure_in_reg(ir, const64, st, rhs, base_d + 1);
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
    return emit_push(ir, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. }, ValType.I32, true);
}

fn compile_i64_binop(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, op: u8) -> WasmError {
    let a, b, ok = pop2_typed(st, ValType.I64, ValType.I64);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I64, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let dst = home_slot(st, base_d);
    let lidx = st.last_dst_ir;
    if op == OP_I64_MUL && (b.kind == VK_CONST64 || a.kind == VK_CONST64) {
        let lhs = if b.kind == VK_CONST64 { a } else { b };
        let cval = if b.kind == VK_CONST64 { b.bits } else { a.bits };
        if !st.for_linking && lhs.kind == VK_TEMP && lidx >= 0 && lidx < ir.len && lidx == ir.len - 1 {
            let prev = ir[lidx];
            if prev.op == IrOp.I64Xor && prev.r0 == lhs.reg {
                let cidx = add_const64(const64, cval);
                if cidx < 256 && lidx < ir.len {
                    return finish_fused(ir, st, IrInstr {
                        op: IrOp.I64XorMulConst, r0: dst, r1: prev.r1, r2: prev.r2, imm: cidx,
                    }, ValType.I64);
                }
            }
        }
        let r_a = ensure_in_reg(ir, const64, st, lhs, base_d);
        let cidx = add_const64(const64, cval);
        return emit_push(ir, st, IrInstr { op: IrOp.I64MulConst, r0: dst, r1: r_a, imm: cidx, .. }, ValType.I64);
    }
    if op == OP_I64_SHR_U && b.kind == VK_CONST64 {
        let r_a = ensure_in_reg(ir, const64, st, a, base_d);
        return emit_push(ir, st, IrInstr {
            op: IrOp.I64ShrUImm, r0: dst, r1: r_a, imm: (b.bits & 63) as! u32, ..
        }, ValType.I64);
    }
    let r_a = ensure_in_reg(ir, const64, st, a, base_d);
    let r_b = ensure_in_reg(ir, const64, st, b, base_d + 1);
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
    return emit_push(ir, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. }, ValType.I64);
}

fn compile_f64_cmp(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, op: u8) -> WasmError {
    let a, b, ok = pop2_typed(st, ValType.F64, ValType.F64);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.I32, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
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
        let r_a = ensure_in_reg(ir, const64, st, lhs, base_d);
        let cidx = add_const64(const64, rhs.bits);
        return emit_push(ir, st, IrInstr {
            op: IrOp.F64CmpConst, r0: dst, r1: r_a, r2: cmp_sub as! u8, imm: cidx,
        }, ValType.I32, true);
    }
    let r_a = ensure_in_reg(ir, const64, st, lhs, base_d);
    let r_b = ensure_in_reg(ir, const64, st, rhs, base_d + 1);
    return emit_push(ir, st, IrInstr { op: IrOp.F64Cmp, r0: dst, r1: r_a, r2: r_b, imm: cmp_sub }, ValType.I32, true);
}

fn compile_f64_binop(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, op: u8) -> WasmError {
    let a, b, ok = pop2_typed(st, ValType.F64, ValType.F64);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: ValType.F64, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let base_d = st.vstack.len;
    let dst = home_slot(st, base_d);
    if (op == OP_F64_ADD || op == OP_F64_MUL) && (b.kind == VK_CONST64 || a.kind == VK_CONST64) {
        let lhs = if b.kind == VK_CONST64 { a } else { b };
        let cval = if b.kind == VK_CONST64 { b.bits } else { a.bits };
        let r_a = ensure_in_reg(ir, const64, st, lhs, base_d);
        let cidx = add_const64(const64, cval);
        let ir_op = if op == OP_F64_ADD { IrOp.F64AddConst } else { IrOp.F64MulConst };
        return emit_push(ir, st, IrInstr { op: ir_op, r0: dst, r1: r_a, imm: cidx, .. }, ValType.F64);
    }
    if op == OP_F64_SUB && b.kind == VK_CONST64 {
        let r_a = ensure_in_reg(ir, const64, st, a, base_d);
        let cidx = add_const64(const64, b.bits);
        return emit_push(ir, st, IrInstr { op: IrOp.F64SubConst, r0: dst, r1: r_a, imm: cidx, .. }, ValType.F64);
    }
    let lidx = st.last_dst_ir;
    if op == OP_F64_ADD && lidx >= 0 && lidx < ir.len && lidx == ir.len - 1 {
        let prev = ir[lidx];
        if prev.op == IrOp.F64Mul || prev.op == IrOp.F64Sub {
            let a_is_prev = a.kind == VK_TEMP && a.reg == prev.r0 && (b.kind == VK_LOCAL || b.kind == VK_TEMP) && b.reg != prev.r0;
            let b_is_prev = b.kind == VK_TEMP && b.reg == prev.r0 && (a.kind == VK_LOCAL || a.kind == VK_TEMP) && a.reg != prev.r0;
            if a_is_prev || b_is_prev {
                let other_r = if a_is_prev { b.reg } else { a.reg };
                let fused = if prev.op == IrOp.F64Mul { IrOp.F64MulAdd } else { IrOp.F64SubAdd };
                return finish_fused(ir, st, IrInstr {
                    op: fused, r0: dst, r1: prev.r1, r2: prev.r2, imm: other_r,
                }, ValType.F64);
            }
        }
    }
    let r_a = ensure_in_reg(ir, const64, st, a, base_d);
    let r_b = ensure_in_reg(ir, const64, st, b, base_d + 1);
    if op <= OP_F64_DIV {
        let ir_op = match op {
            OP_F64_ADD => IrOp.F64Add,
            OP_F64_SUB => IrOp.F64Sub,
            OP_F64_MUL => IrOp.F64Mul,
            _ => IrOp.F64Div,
        };
        return emit_push(ir, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. }, ValType.F64);
    }
    return emit_push(ir, st, IrInstr { op: IrOp.F64MinMax, r0: dst, r1: r_a, r2: r_b, imm: op - OP_F64_MIN }, ValType.F64);
}

fn compile_conv_op(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, op: u8) -> WasmError {
    let in_vt = match op {
        OP_I32_WRAP_I64, OP_F32_CONVERT_I64_S, OP_F32_CONVERT_I64_U, OP_F64_CONVERT_I64_S, OP_F64_CONVERT_I64_U,
        OP_F64_REINTERPRET_I64 => ValType.I64,
        OP_I32_TRUNC_F32_S, OP_I32_TRUNC_F32_U, OP_I64_TRUNC_F32_S, OP_I64_TRUNC_F32_U, OP_F64_PROMOTE_F32,
        OP_I32_REINTERPRET_F32 => ValType.F32,
        OP_I32_TRUNC_F64_S, OP_I32_TRUNC_F64_U, OP_I64_TRUNC_F64_S, OP_I64_TRUNC_F64_U, OP_F32_DEMOTE_F64,
        OP_I64_REINTERPRET_F64 => ValType.F64,
        OP_I64_EXTEND_I32_S, OP_I64_EXTEND_I32_U, OP_F32_CONVERT_I32_S, OP_F32_CONVERT_I32_U, OP_F64_CONVERT_I32_S,
        OP_F64_CONVERT_I32_U, OP_F32_REINTERPRET_I32, OP_I32_EXTEND8_S, OP_I32_EXTEND16_S => ValType.I32,
        _ => ValType.I64,
    };
    let out_vt = match op {
        OP_I32_WRAP_I64, OP_I32_TRUNC_F32_S, OP_I32_TRUNC_F32_U, OP_I32_TRUNC_F64_S, OP_I32_TRUNC_F64_U,
        OP_I32_REINTERPRET_F32, OP_I32_EXTEND8_S, OP_I32_EXTEND16_S => ValType.I32,
        OP_F32_CONVERT_I32_S, OP_F32_CONVERT_I32_U, OP_F32_CONVERT_I64_S, OP_F32_CONVERT_I64_U, OP_F32_DEMOTE_F64,
        OP_F32_REINTERPRET_I32 => ValType.F32,
        OP_F64_CONVERT_I32_S, OP_F64_CONVERT_I32_U, OP_F64_CONVERT_I64_S, OP_F64_CONVERT_I64_U, OP_F64_PROMOTE_F32,
        OP_F64_REINTERPRET_I64 => ValType.F64,
        _ => ValType.I64,
    };
    let a, ok = pop_typed(st, in_vt);
    guard ok else { return WasmError.TypeValidationFailed; }
    if cur_dead(st) {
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
    let base_d = st.vstack.len;
    let r_a = ensure_in_reg(ir, const64, st, a, base_d);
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
    return emit_push(ir, st, IrInstr { op: fast_conv, r0: dst, r1: r_a, imm: op, .. }, out_vt);
}

fn compile_numeric_op(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, op: u8) -> WasmError {
    if op >= OP_I32_EQ && op <= OP_I32_GE_U { return compile_i32_cmp(ir, const64, st, op); }
    if op >= OP_I32_ADD && op <= OP_I32_ROTR { return compile_i32_binop(ir, const64, st, op); }
    if op == OP_I32_EQZ || (op >= OP_I32_CLZ && op <= OP_I32_POPCNT) {
        let ir_op = match op {
            OP_I32_EQZ => IrOp.I32Eqz,
            OP_I32_CLZ => IrOp.I32Clz,
            OP_I32_CTZ => IrOp.I32Ctz,
            _ => IrOp.I32Popcnt,
        };
        return emit_unary_op(ir, const64, st, ir_op, ValType.I32, ValType.I32, 0, op == OP_I32_EQZ);
    }
    if op == OP_I64_EQZ || (op >= OP_I64_CLZ && op <= OP_I64_POPCNT) {
        let ir_op = match op {
            OP_I64_EQZ => IrOp.I64Eqz,
            OP_I64_CLZ => IrOp.I64Clz,
            OP_I64_CTZ => IrOp.I64Ctz,
            _ => IrOp.I64Popcnt,
        };
        let out_vt = if op == OP_I64_EQZ { ValType.I32 } else { ValType.I64 };
        return emit_unary_op(ir, const64, st, ir_op, ValType.I64, out_vt);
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
        return emit_binary_op(ir, const64, st, ir_op, ValType.I64, ValType.I64, ValType.I32);
    }
    if op >= OP_I64_ADD && op <= OP_I64_ROTR { return compile_i64_binop(ir, const64, st, op); }
    if op >= OP_F32_EQ && op <= OP_F32_GE {
        return emit_binary_op(ir, const64, st, IrOp.F32Cmp, ValType.F32, ValType.F32, ValType.I32, op - OP_F32_EQ);
    }
    if op >= OP_F64_EQ && op <= OP_F64_GE { return compile_f64_cmp(ir, const64, st, op); }
    if op >= OP_F32_ABS && op <= OP_F32_SQRT {
        return emit_unary_op(ir, const64, st, IrOp.F32Unary, ValType.F32, ValType.F32, op - OP_F32_ABS);
    }
    if op >= OP_F32_ADD && op <= OP_F32_COPYSIGN {
        if op <= OP_F32_DIV {
            let ir_op = match op {
                OP_F32_ADD => IrOp.F32Add,
                OP_F32_SUB => IrOp.F32Sub,
                OP_F32_MUL => IrOp.F32Mul,
                _ => IrOp.F32Div,
            };
            return emit_binary_op(ir, const64, st, ir_op, ValType.F32, ValType.F32, ValType.F32);
        }
        return emit_binary_op(ir, const64, st, IrOp.F32MinMax, ValType.F32, ValType.F32, ValType.F32, op - OP_F32_MIN);
    }
    if op >= OP_F64_ABS && op <= OP_F64_SQRT {
        return emit_unary_op(ir, const64, st, IrOp.F64Unary, ValType.F64, ValType.F64, op - OP_F64_ABS);
    }
    if op >= OP_F64_ADD && op <= OP_F64_COPYSIGN { return compile_f64_binop(ir, const64, st, op); }
    return compile_conv_op(ir, const64, st, op);
}
