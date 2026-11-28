// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Single-pass WebAssembly 1.0/2.0 bytecode validator and Register-Machine IR compiler.
// Conforms to W3C WebAssembly Core Specification Section 3 (Validation).
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .module;

const CTRL_KIND_FUNC:  u8 = 0;
const CTRL_KIND_BLOCK: u8 = 1;
const CTRL_KIND_LOOP:  u8 = 2;
const CTRL_KIND_IF:    u8 = 3;

const VK_LOCAL:    u8 = 0;
const VK_TEMP:     u8 = 1;
const VK_CONST32:  u8 = 2;
const VK_CONST64:  u8 = 3;
const VK_CONST128: u8 = 4;

struct VSlot {
    kind:    u8   = VK_TEMP,
    is_v128: bool = false,
    reg:     u8   = 0,
    bits:    u64  = 0,
    bits_hi: u64  = 0,
}

struct CompCtrl {
    kind:          u8   = CTRL_KIND_FUNC,
    start_pc:      u32  = 0,
    if_br_idx:     i64  = -1,
    base_depth:    i64  = 0,
    params_arity:  u32  = 0,
    results_arity: u32  = 0,
    has_else:      bool = false,
    unreachable:   bool = false,
    has_fixups:    bool = false,
}

struct JumpFixup {
    ir_idx:   u32  = 0,
    ctrl_idx: u16  = 0,
    in_table: bool = false,
}

struct CompState {
    num_locals:    i64             = 0,
    max_reg:       i64             = 0,
    total_funcs:   u32             = 0,
    last_dst_ir:   i64             = -1,
    last_cmp_ir:   i64             = -1,
    last_tee_ir:   i64             = -1,
    last_fadd_ir:  i64             = -1,
    block_ops:     u32             = 0,
    slot_overflow: bool            = false,
    vstack_len:    i64             = 0,
    ctrl_len:      i64             = 0,
    fixups_len:    i64             = 0,
    vstack:        VSlot[256]      = default<VSlot[256]>(),
    ctrl:          CompCtrl[256]   = default<CompCtrl[256]>(),
    fixups:        JumpFixup[1024] = default<JumpFixup[1024]>(),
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

inline fn ir_fuel_byte(ops: u32) -> u8 {
    let clamped = min(max(ops, 1), 255);
    return clamped as! u8;
}

inline fn home_slot(st: CompState&, depth: i64) -> u8 {
    let s = st.num_locals + depth;
    if s < 0 || s >= MAX_FRAME_SLOTS {
        st.slot_overflow = true;
        return 0;
    }
    return s as! u8;
}

inline fn touch_reg(st: CompState&, reg: u8) {
    let r: i64 = reg;
    let end = r + 1;
    if end > st.max_reg {
        st.max_reg = end;
    }
}

fn add_const64(mod: Module&, val: u64) -> u32 {
    let n = mod.const64.len;
    let start = if n > 16 { n - 16 } else { 0 };
    for i in start..n {
        if mod.const64[i] == val {
            return i as! u32;
        }
    }
    mod.const64.push(val);
    return n as! u32;
}

inline fn emit_ir(mod: Module&, st: CompState&, ins: IrInstr) -> i64 {
    let idx = mod.ir.len;
    mod.ir.push(ins);
    st.last_dst_ir = -1;
    st.last_cmp_ir = -1;
    st.last_tee_ir = -1;
    st.last_fadd_ir = -1;
    return idx;
}

inline fn emit_dst_ir(mod: Module&, st: CompState&, ins: IrInstr, is_cmp: bool = false) -> i64 {
    let idx = mod.ir.len;
    mod.ir.push(ins);
    touch_reg(st, ins.r0);
    st.last_dst_ir = idx;
    st.last_cmp_ir = if is_cmp { idx } else { -1 };
    if !is_cmp {
        st.last_tee_ir = -1;
        st.last_fadd_ir = if ins.op == IrOp.F64Add { idx } else { -1 };
    }
    return idx;
}

fn push_vslot(st: CompState&, slot: VSlot) -> bool {
    guard st.vstack_len < 256 else { return false; }
    st.vstack[st.vstack_len] = slot;
    st.vstack_len += 1;
    return true;
}

fn pop_vslot(st: CompState&) -> VSlot, bool {
    guard st.vstack_len > 0 else { return VSlot { .. }, false; }
    let idx = st.vstack_len - 1;
    let v = st.vstack[idx];
    st.vstack_len = idx;
    return v, true;
}

fn emit_move_to(mod: Module&, st: CompState&, dst: u8, v: VSlot) {
    touch_reg(st, dst);
    if (v.kind == VK_TEMP || v.kind == VK_LOCAL) && v.reg == dst {
        return;
    }
    if v.kind == VK_TEMP || v.kind == VK_LOCAL {
        let mov_op = if v.is_v128 { IrOp.MovV128 } else { IrOp.Mov };
        let _ = emit_ir(mod, st, IrInstr { op: mov_op, r0: dst, r1: v.reg, .. });
        return;
    }
    if v.kind == VK_CONST32 {
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.ConstU32, r0: dst, imm: v.bits as! u32, .. });
        return;
    }
    if v.kind == VK_CONST64 {
        let cidx = add_const64(mod, v.bits);
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.Const64, r0: dst, imm: cidx, .. });
        return;
    }
    let cidx = mod.const64.len as! u32;
    mod.const64.push(v.bits);
    mod.const64.push(v.bits_hi);
    mod.uses_v128 = true;
    let _ = emit_ir(mod, st, IrInstr { op: IrOp.V128Const, r0: dst, imm: cidx, .. });
}

fn ensure_in_reg(mod: Module&, st: CompState&, v: VSlot, depth: i64) -> u8 {
    if v.kind == VK_LOCAL || v.kind == VK_TEMP {
        return v.reg;
    }
    let slot = home_slot(st, depth);
    emit_move_to(mod, st, slot, v);
    return slot;
}

// Materializes any deferred `VK_LOCAL(local_idx)` sitting in `vstack[0..limit]` so mutating
// `local_idx` cannot clobber pending stack operands. Returns true if any move was emitted.
fn preserve_local(mod: Module&, st: CompState&, local_idx: u8, limit: i64) -> bool {
    var moved = false;
    for i in limit {
        if st.vstack[i].kind == VK_LOCAL && st.vstack[i].reg == local_idx {
            let dst = home_slot(st, i);
            emit_move_to(mod, st, dst, st.vstack[i]);
            st.vstack[i] = VSlot { kind: VK_TEMP, is_v128: st.vstack[i].is_v128, reg: dst, .. };
            moved = true;
        }
    }
    return moved;
}

// Materializes all deferred locals in `vstack[0..limit]` before entering a structured block/loop/if.
fn preserve_all_locals(mod: Module&, st: CompState&, limit: i64) -> bool {
    var moved = false;
    for i in limit {
        if st.vstack[i].kind == VK_LOCAL {
            let dst = home_slot(st, i);
            emit_move_to(mod, st, dst, st.vstack[i]);
            st.vstack[i] = VSlot { kind: VK_TEMP, is_v128: st.vstack[i].is_v128, reg: dst, .. };
            moved = true;
        }
    }
    return moved;
}

// Materializes top `count` entries of `vstack` into `home_slot(target_base + 0..count-1)`.
fn materialize_range_to_base(mod: Module&, st: CompState&, target_base: i64, count: i64) -> bool {
    guard count >= 0 && st.vstack_len >= count else { return false; }
    let src_start = st.vstack_len - count;
    if src_start == target_base {
        for j in count {
            let dst = home_slot(st, target_base + j);
            let v = st.vstack[src_start + j];
            if !(v.kind == VK_TEMP && v.reg == dst) {
                emit_move_to(mod, st, dst, v);
                st.vstack[src_start + j] = VSlot { kind: VK_TEMP, is_v128: v.is_v128, reg: dst, .. };
            }
        }
        return true;
    }
    // Copy forward when shifting down (`target_base < src_start`) or backward when shifting up.
    if target_base < src_start {
        for j in count {
            let dst = home_slot(st, target_base + j);
            emit_move_to(mod, st, dst, st.vstack[src_start + j]);
        }
    } else {
        var j = count - 1;
        while j >= 0 {
            let dst = home_slot(st, target_base + j);
            emit_move_to(mod, st, dst, st.vstack[src_start + j]);
            j -= 1;
        }
    }
    return true;
}

fn add_fixup(st: CompState&, ir_idx: i64, ctrl_idx: i64, in_table: bool = false) -> bool {
    guard st.fixups_len < 1024 else { return false; }
    st.fixups[st.fixups_len] = JumpFixup { ir_idx: ir_idx as! u32, ctrl_idx: ctrl_idx as! u16, in_table: in_table };
    st.fixups_len += 1;
    st.ctrl[ctrl_idx].has_fixups = true;
    return true;
}

fn patch_fixups(mod: Module&, st: CompState&, ctrl_idx: i64, target_pc: u32) {
    var write_i: i64 = 0;
    for i in st.fixups_len {
        let f = st.fixups[i];
        if f.ctrl_idx == ctrl_idx {
            if f.in_table {
                mod.br_targets[f.ir_idx as i64] = target_pc;
            } else {
                mod.ir[f.ir_idx as i64].imm = target_pc;
            }
        } else {
            st.fixups[write_i] = f;
            write_i += 1;
        }
    }
    st.fixups_len = write_i;
}

fn emit_return_epilogue(mod: Module&, st: CompState&, res_count: i64, fuel: u8) -> bool {
    guard st.vstack_len >= res_count else { return false; }
    if res_count == 0 {
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret0, r2: fuel, .. });
        return true;
    }
    if res_count == 1 {
        let depth = st.vstack_len - 1;
        let v = st.vstack[depth];
        if v.kind == VK_TEMP && !v.is_v128 && st.last_dst_ir == mod.ir.len - 1
            && mod.ir[st.last_dst_ir].op == IrOp.I32Add && mod.ir[st.last_dst_ir].r0 == v.reg
        {
            let prev = mod.ir[st.last_dst_ir];
            mod.ir[st.last_dst_ir] = IrInstr { op: IrOp.RetI32Add, r0: prev.r1, r1: prev.r2, r2: fuel, .. };
            st.last_dst_ir = -1;
            st.last_cmp_ir = -1;
            st.last_tee_ir = -1;
            return true;
        }
        if v.kind == VK_LOCAL || v.kind == VK_TEMP {
            if v.is_v128 {
                emit_move_to(mod, st, 0, v);
                let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret0, r2: fuel, .. });
            } else {
                let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret1, r1: v.reg, r2: fuel, .. });
            }
        } else {
            emit_move_to(mod, st, 0, v);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret0, r2: fuel, .. });
        }
        return true;
    }
    guard res_count <= 255 else { return false; }
    let src_start = st.vstack_len - res_count;
    // Materialize to home slots first (all >= num_locals) so moving to 0..res_count-1 never clobbers locals.
    for j in res_count {
        let h = home_slot(st, src_start + j);
        emit_move_to(mod, st, h, st.vstack[src_start + j]);
    }
    let base_h = home_slot(st, src_start);
    let _ = emit_ir(mod, st, IrInstr { op: IrOp.RetN, r0: res_count as! u8, r1: base_h, r2: fuel, .. });
    return true;
}

// Attempts to fuse the immediately preceding comparison instruction with `br_if` (negate=false)
// or `if` (negate=true). Also fuses loop counter increment/add + compare + branch superinstructions.
// Returns the rewritten IR index, or -1 if fusion does not apply.
fn try_fuse_cmp_branch(
    mod:    Module&,
    st:     CompState&,
    cond:   VSlot,
    negate: bool,
    target: u32,
    fuel:   u8,
) -> i64 {
    guard cond.kind == VK_TEMP && st.last_cmp_ir == mod.ir.len - 1 else { return -1; }
    let idx = st.last_cmp_ir;
    let prev = mod.ir[idx];
    guard prev.r0 == cond.reg else { return -1; }

    var fused_op = IrOp.Nop;
    var use_imm = false;
    var r1 = prev.r1;
    var r2 = prev.r2;

    if prev.op == IrOp.I32Eqz {
        fused_op = if negate { IrOp.BrIf } else { IrOp.BrIfZero };
        mod.ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, imm: target, .. };
        st.last_dst_ir = -1;
        st.last_cmp_ir = -1;
        st.last_tee_ir = -1;
        return idx;
    }

    if prev.op == IrOp.I32Eq || prev.op == IrOp.I32Ne || prev.op == IrOp.I32LtS || prev.op == IrOp.I32LtU
        || prev.op == IrOp.I32GtS || prev.op == IrOp.I32GtU || prev.op == IrOp.I32LeS || prev.op == IrOp.I32LeU
        || prev.op == IrOp.I32GeS || prev.op == IrOp.I32GeU
    {
        fused_op = match prev.op {
            I32Eq => if negate { IrOp.BrIfI32Ne } else { IrOp.BrIfI32Eq },
            I32Ne => if negate { IrOp.BrIfI32Eq } else { IrOp.BrIfI32Ne },
            I32LtS => if negate { IrOp.BrIfI32GeS } else { IrOp.BrIfI32LtS },
            I32LtU => if negate { IrOp.BrIfI32GeU } else { IrOp.BrIfI32LtU },
            I32GtS => if negate { IrOp.BrIfI32LeS } else { IrOp.BrIfI32GtS },
            I32GtU => if negate { IrOp.BrIfI32LeU } else { IrOp.BrIfI32GtU },
            I32LeS => if negate { IrOp.BrIfI32GtS } else { IrOp.BrIfI32LeS },
            I32LeU => if negate { IrOp.BrIfI32GtU } else { IrOp.BrIfI32LeU },
            I32GeS => if negate { IrOp.BrIfI32LtS } else { IrOp.BrIfI32GeS },
            I32GeU => if negate { IrOp.BrIfI32LtU } else { IrOp.BrIfI32GeU },
            _ => IrOp.Nop,
        };
        if st.last_tee_ir == idx - 1 && idx >= 1 {
            let add_ins = mod.ir[idx - 1];
            let k = add_ins.r0;
            var bound_r: u8 = 0;
            var norm_op = IrOp.Nop;
            if r1 == k {
                bound_r = r2;
                norm_op = fused_op;
            } else if r2 == k {
                bound_r = r1;
                norm_op = match fused_op {
                    BrIfI32Ne => IrOp.BrIfI32Ne,
                    BrIfI32GtS => IrOp.BrIfI32LtS,
                    BrIfI32GeS => IrOp.BrIfI32LeS,
                    BrIfI32GtU => IrOp.BrIfI32LtU,
                    BrIfI32GeU => IrOp.BrIfI32LeU,
                    _ => IrOp.Nop,
                };
            }
            if norm_op == IrOp.BrIfI32LtS || norm_op == IrOp.BrIfI32LeS || norm_op == IrOp.BrIfI32LtU
                || norm_op == IrOp.BrIfI32LeU || norm_op == IrOp.BrIfI32Ne
            {
                if add_ins.op == IrOp.I32AddImm && add_ins.r0 == add_ins.r1 && add_ins.imm == 1 {
                    let super_op = match norm_op {
                        BrIfI32LtS => IrOp.I32IncBrIfLtS,
                        BrIfI32LeS => IrOp.I32IncBrIfLeS,
                        BrIfI32LtU => IrOp.I32IncBrIfLtU,
                        BrIfI32LeU => IrOp.I32IncBrIfLeU,
                        _ => IrOp.I32IncBrIfNe,
                    };
                    mod.ir[idx - 1] = IrInstr { op: super_op, r0: k, r1: bound_r, r2: fuel, imm: target };
                    mod.ir.resize(idx, IrInstr { .. });
                    st.last_dst_ir = -1;
                    st.last_cmp_ir = -1;
                    st.last_tee_ir = -1;
                    st.last_fadd_ir = -1;
                    return idx - 1;
                }
                if add_ins.op == IrOp.I32AddImm && add_ins.r0 == add_ins.r1
                    && add_ins.imm >= 2 && add_ins.imm <= 255 && norm_op == IrOp.BrIfI32Ne
                {
                    mod.ir[idx - 1] = IrInstr {
                        op: IrOp.I32AddImmBrIfNe, r0: k, r1: bound_r, r2: add_ins.imm as! u8, imm: target,
                    };
                    mod.ir.resize(idx, IrInstr { .. });
                    st.last_dst_ir = -1;
                    st.last_cmp_ir = -1;
                    st.last_tee_ir = -1;
                    st.last_fadd_ir = -1;
                    return idx - 1;
                }
                if add_ins.op == IrOp.I32Add && (add_ins.r1 == k || add_ins.r2 == k) {
                    let step_r = if add_ins.r1 == k { add_ins.r2 } else { add_ins.r1 };
                    let super_op = match norm_op {
                        BrIfI32LtS => IrOp.I32AddBrIfLtS,
                        BrIfI32LeS => IrOp.I32AddBrIfLeS,
                        BrIfI32LtU => IrOp.I32AddBrIfLtU,
                        BrIfI32LeU => IrOp.I32AddBrIfLeU,
                        _ => IrOp.I32AddBrIfNe,
                    };
                    mod.ir[idx - 1] = IrInstr { op: super_op, r0: k, r1: step_r, r2: bound_r, imm: target };
                    mod.ir.resize(idx, IrInstr { .. });
                    st.last_dst_ir = -1;
                    st.last_cmp_ir = -1;
                    st.last_tee_ir = -1;
                    st.last_fadd_ir = -1;
                    return idx - 1;
                }
            }
        }
        mod.ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, r2: r2, imm: target };
        st.last_dst_ir = -1;
        st.last_cmp_ir = -1;
        st.last_tee_ir = -1;
        st.last_fadd_ir = -1;
        return idx;
    }

    if prev.op == IrOp.I32EqImm || prev.op == IrOp.I32NeImm || prev.op == IrOp.I32LtSImm
        || prev.op == IrOp.I32GtSImm || prev.op == IrOp.I32LeSImm || prev.op == IrOp.I32GeSImm
    {
        let sval = prev.imm as! i32;
        guard sval >= -128 && sval <= 127 else { return -1; }
        r2 = (sval as! i8) as! u8;
        fused_op = match prev.op {
            I32EqImm => if negate { IrOp.BrIfI32NeImm } else { IrOp.BrIfI32EqImm },
            I32NeImm => if negate { IrOp.BrIfI32EqImm } else { IrOp.BrIfI32NeImm },
            I32LtSImm => if negate { IrOp.BrIfI32GeSImm } else { IrOp.BrIfI32LtSImm },
            I32GtSImm => if negate { IrOp.BrIfI32LeSImm } else { IrOp.BrIfI32GtSImm },
            I32LeSImm => if negate { IrOp.BrIfI32GtSImm } else { IrOp.BrIfI32LeSImm },
            I32GeSImm => if negate { IrOp.BrIfI32LtSImm } else { IrOp.BrIfI32GeSImm },
            _ => IrOp.Nop,
        };
        use_imm = true;
    } else if prev.op == IrOp.I32LtUImm || prev.op == IrOp.I32GtUImm
        || prev.op == IrOp.I32LeUImm || prev.op == IrOp.I32GeUImm
    {
        guard prev.imm <= 255 else { return -1; }
        r2 = prev.imm as! u8;
        fused_op = match prev.op {
            I32LtUImm => if negate { IrOp.BrIfI32GeUImm } else { IrOp.BrIfI32LtUImm },
            I32GtUImm => if negate { IrOp.BrIfI32LeUImm } else { IrOp.BrIfI32GtUImm },
            I32LeUImm => if negate { IrOp.BrIfI32GtUImm } else { IrOp.BrIfI32LeUImm },
            I32GeUImm => if negate { IrOp.BrIfI32LtUImm } else { IrOp.BrIfI32GeUImm },
            _ => IrOp.Nop,
        };
        use_imm = true;
    } else if prev.op == IrOp.F64Cmp {
        if prev.imm == FCMP_LT {
            fused_op = if negate { IrOp.BrIfNotF64Lt } else { IrOp.BrIfF64Lt };
            use_imm = true;
        } else if prev.imm == FCMP_GT {
            fused_op = if negate { IrOp.BrIfNotF64Gt } else { IrOp.BrIfF64Gt };
            use_imm = true;
        } else if prev.imm == FCMP_LE {
            fused_op = if negate { IrOp.BrIfNotF64Le } else { IrOp.BrIfF64Le };
            use_imm = true;
        } else if prev.imm == FCMP_GE {
            fused_op = if negate { IrOp.BrIfNotF64Ge } else { IrOp.BrIfF64Ge };
            use_imm = true;
        }
    } else if prev.op == IrOp.F64CmpConst && prev.imm <= 255 {
        let sub_c: u32 = prev.r2;
        r2 = prev.imm as! u8;
        if sub_c == FCMP_LT {
            fused_op = if negate { IrOp.BrIfNotF64LtConst } else { IrOp.BrIfF64LtConst };
            use_imm = true;
        } else if sub_c == FCMP_GT {
            fused_op = if negate { IrOp.BrIfNotF64GtConst } else { IrOp.BrIfF64GtConst };
            use_imm = true;
        } else if sub_c == FCMP_LE {
            fused_op = if negate { IrOp.BrIfNotF64LeConst } else { IrOp.BrIfF64LeConst };
            use_imm = true;
        } else if sub_c == FCMP_GE {
            fused_op = if negate { IrOp.BrIfNotF64GeConst } else { IrOp.BrIfF64GeConst };
            use_imm = true;
        }
        if fused_op == IrOp.BrIfF64GtConst && st.last_fadd_ir == idx - 1 && idx >= 1 {
            let fadd = mod.ir[idx - 1];
            if fadd.op == IrOp.F64Add && fadd.r0 == r1 {
                mod.ir[idx - 1] = IrInstr {
                    op: IrOp.F64AddBrIfGtConst, r0: fadd.r1, r1: fadd.r2, r2: r2, imm: target,
                };
                mod.ir.resize(idx, IrInstr { .. });
                st.last_dst_ir = -1;
                st.last_cmp_ir = -1;
                st.last_tee_ir = -1;
                st.last_fadd_ir = -1;
                st.last_fadd_ir = -1;
                return idx - 1;
            }
        }
    }

    guard use_imm && fused_op != IrOp.Nop else { return -1; }
    mod.ir[idx] = IrInstr { op: fused_op, r0: fuel, r1: r1, r2: r2, imm: target };
    st.last_dst_ir = -1;
    st.last_cmp_ir = -1;
    st.last_tee_ir = -1;
    st.last_fadd_ir = -1;
    return idx;
}

fn compile_fc_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, unreach: bool) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }

    if sub_op <= OP_FC_I64_TRUNC_SAT_F64_U {
        if !unreach {
            let v, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
            let depth = st.vstack_len;
            let src = ensure_in_reg(mod, st, v, depth);
            let dst = home_slot(st, depth);
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.ConvCold, r0: dst, r1: src, imm: 200 + sub_op, .. });
            guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_MEMORY_INIT {
        let data_idx, ok_di = decode_u32_leb(code, ip);
        guard ok_di && ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        guard mod.memories.len > 0 && data_idx < mod.data_segments.len && data_idx <= 0x00FFFFFF else {
            return WasmError.ValidationFailed;
        }
        if !unreach {
            let cnt_v, ok1 = pop_vslot(st); let src_v, ok2 = pop_vslot(st); let dst_v, ok3 = pop_vslot(st);
            guard ok1 && ok2 && ok3 else { return WasmError.ValidationFailed; }
            let base_d = st.vstack_len;
            let r_dst = ensure_in_reg(mod, st, dst_v, base_d);
            let r_src = ensure_in_reg(mod, st, src_v, base_d + 1);
            let r_cnt = ensure_in_reg(mod, st, cnt_v, base_d + 2);
            let _ = emit_ir(mod, st, IrInstr {
                op: IrOp.BulkOp, r0: r_dst, r1: r_src, r2: r_cnt, imm: (sub_op << 24) | data_idx,
            });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_DATA_DROP {
        let data_idx, ok_di = decode_u32_leb(code, ip);
        guard ok_di && data_idx < mod.data_segments.len && data_idx <= 0x00FFFFFF else {
            return WasmError.ValidationFailed;
        }
        if !unreach {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, imm: (sub_op << 24) | data_idx, .. });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_MEMORY_COPY {
        guard ip + 2 <= code.len && code[ip] == 0x00 && code[ip + 1] == 0x00 else {
            return WasmError.ValidationFailed;
        }
        ip += 2;
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        if !unreach {
            let cnt_v, ok1 = pop_vslot(st); let src_v, ok2 = pop_vslot(st); let dst_v, ok3 = pop_vslot(st);
            guard ok1 && ok2 && ok3 else { return WasmError.ValidationFailed; }
            let base_d = st.vstack_len;
            let r_dst = ensure_in_reg(mod, st, dst_v, base_d);
            let r_src = ensure_in_reg(mod, st, src_v, base_d + 1);
            let r_cnt = ensure_in_reg(mod, st, cnt_v, base_d + 2);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, r0: r_dst, r1: r_src, r2: r_cnt, imm: sub_op << 24 });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_MEMORY_FILL {
        guard ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        if !unreach {
            let cnt_v, ok1 = pop_vslot(st); let val_v, ok2 = pop_vslot(st); let dst_v, ok3 = pop_vslot(st);
            guard ok1 && ok2 && ok3 else { return WasmError.ValidationFailed; }
            let base_d = st.vstack_len;
            let r_dst = ensure_in_reg(mod, st, dst_v, base_d);
            let r_val = ensure_in_reg(mod, st, val_v, base_d + 1);
            let r_cnt = ensure_in_reg(mod, st, cnt_v, base_d + 2);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, r0: r_dst, r1: r_val, r2: r_cnt, imm: sub_op << 24 });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_TABLE_INIT {
        let elem_idx, ok_ei = decode_u32_leb(code, ip);
        let tbl_idx, ok_ti = decode_u32_leb(code, ip);
        guard ok_ei && ok_ti && elem_idx < mod.elem_segments.len && elem_idx <= 0x00FFFFFF
            && tbl_idx == 0 && mod.tables.len > 0
        else {
            return WasmError.ValidationFailed;
        }
        if !unreach {
            let cnt_v, ok1 = pop_vslot(st); let src_v, ok2 = pop_vslot(st); let dst_v, ok3 = pop_vslot(st);
            guard ok1 && ok2 && ok3 else { return WasmError.ValidationFailed; }
            let base_d = st.vstack_len;
            let r_dst = ensure_in_reg(mod, st, dst_v, base_d);
            let r_src = ensure_in_reg(mod, st, src_v, base_d + 1);
            let r_cnt = ensure_in_reg(mod, st, cnt_v, base_d + 2);
            let _ = emit_ir(mod, st, IrInstr {
                op: IrOp.BulkOp, r0: r_dst, r1: r_src, r2: r_cnt, imm: (sub_op << 24) | elem_idx,
            });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_ELEM_DROP {
        let elem_idx, ok_ei = decode_u32_leb(code, ip);
        guard ok_ei && elem_idx < mod.elem_segments.len && elem_idx <= 0x00FFFFFF else {
            return WasmError.ValidationFailed;
        }
        if !unreach {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, imm: (sub_op << 24) | elem_idx, .. });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_FC_TABLE_COPY {
        let dst_t, ok_dt = decode_u32_leb(code, ip);
        let src_t, ok_st = decode_u32_leb(code, ip);
        guard ok_dt && ok_st && dst_t == 0 && src_t == 0 && mod.tables.len > 0 else {
            return WasmError.ValidationFailed;
        }
        if !unreach {
            let cnt_v, ok1 = pop_vslot(st); let src_v, ok2 = pop_vslot(st); let dst_v, ok3 = pop_vslot(st);
            guard ok1 && ok2 && ok3 else { return WasmError.ValidationFailed; }
            let base_d = st.vstack_len;
            let r_dst = ensure_in_reg(mod, st, dst_v, base_d);
            let r_src = ensure_in_reg(mod, st, src_v, base_d + 1);
            let r_cnt = ensure_in_reg(mod, st, cnt_v, base_d + 2);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, r0: r_dst, r1: r_src, r2: r_cnt, imm: sub_op << 24 });
        }
        return WasmError.Ok;
    }
    if sub_op >= OP_FC_TABLE_GROW && sub_op <= OP_FC_TABLE_FILL {
        let tbl_idx, ok_ti = decode_u32_leb(code, ip);
        guard ok_ti && tbl_idx == 0 && mod.tables.len > 0 else { return WasmError.ValidationFailed; }
        if !unreach {
            if sub_op == OP_FC_TABLE_SIZE {
                let dst = home_slot(st, st.vstack_len);
                let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.BulkOp, r0: dst, imm: sub_op << 24, .. });
                guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
            } else if sub_op == OP_FC_TABLE_GROW {
                let delta_v, ok1 = pop_vslot(st); let init_v, ok2 = pop_vslot(st);
                guard ok1 && ok2 else { return WasmError.ValidationFailed; }
                let base_d = st.vstack_len;
                let r_init = ensure_in_reg(mod, st, init_v, base_d);
                let r_delta = ensure_in_reg(mod, st, delta_v, base_d + 1);
                let dst = home_slot(st, base_d);
                let _ = emit_dst_ir(mod, st, IrInstr {
                    op: IrOp.BulkOp, r0: dst, r1: r_init, r2: r_delta, imm: sub_op << 24,
                });
                guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
            } else {
                let cnt_v, ok1 = pop_vslot(st); let val_v, ok2 = pop_vslot(st); let dst_v, ok3 = pop_vslot(st);
                guard ok1 && ok2 && ok3 else { return WasmError.ValidationFailed; }
                let base_d = st.vstack_len;
                let r_dst = ensure_in_reg(mod, st, dst_v, base_d);
                let r_val = ensure_in_reg(mod, st, val_v, base_d + 1);
                let r_cnt = ensure_in_reg(mod, st, cnt_v, base_d + 2);
                let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, r0: r_dst, r1: r_val, r2: r_cnt, imm: sub_op << 24 });
            }
        }
        return WasmError.Ok;
    }
    return WasmError.ValidationFailed;
}

fn compile_fd_op(mod: Module&, st: CompState&, code: const u8[:], ip: i64&, unreach: bool) -> WasmError {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return WasmError.ValidationFailed; }
    mod.uses_v128 = true;

    if sub_op == OP_SIMD_V128_LOAD {
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        let align, ok_a = decode_u32_leb(code, ip);
        let offset, ok_o = decode_u32_leb(code, ip);
        guard ok_a && ok_o && align <= 4 else { return WasmError.ValidationFailed; }
        if !unreach {
            let base_v, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
            let depth = st.vstack_len;
            let r_base = ensure_in_reg(mod, st, base_v, depth);
            let dst = home_slot(st, depth);
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.V128Load, r0: dst, r1: r_base, imm: offset, .. });
            guard push_vslot(st, VSlot { kind: VK_TEMP, is_v128: true, reg: dst, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_V128_STORE {
        guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
        let align, ok_a = decode_u32_leb(code, ip);
        let offset, ok_o = decode_u32_leb(code, ip);
        guard ok_a && ok_o && align <= 4 else { return WasmError.ValidationFailed; }
        if !unreach {
            let val_v, ok1 = pop_vslot(st); let base_v, ok2 = pop_vslot(st);
            guard ok1 && ok2 else { return WasmError.ValidationFailed; }
            let base_d = st.vstack_len;
            let r_base = ensure_in_reg(mod, st, base_v, base_d);
            let r_val = ensure_in_reg(mod, st, val_v, base_d + 1);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.V128Store, r1: r_base, r2: r_val, imm: offset, .. });
        }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_V128_CONST {
        guard ip + 16 <= code.len else { return WasmError.ValidationFailed; }
        let lo = core::read_le_u64(code, ip);
        let hi = core::read_le_u64(code, ip + 8);
        ip += 16;
        if !unreach {
            guard push_vslot(st, VSlot { kind: VK_CONST128, is_v128: true, bits: lo, bits_hi: hi, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_I8X16_SPLAT || sub_op == OP_SIMD_I16X8_SPLAT || sub_op == OP_SIMD_I32X4_SPLAT
        || sub_op == OP_SIMD_I64X2_SPLAT || sub_op == OP_SIMD_V128_NOT || sub_op == OP_SIMD_I8X16_BITMASK
    {
        if !unreach {
            let a_v, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
            let depth = st.vstack_len;
            let r_a = ensure_in_reg(mod, st, a_v, depth);
            let dst = home_slot(st, depth);
            let out_v128 = sub_op != OP_SIMD_I8X16_BITMASK;
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.SimdOp, r0: dst, r1: r_a, imm: sub_op, .. });
            guard push_vslot(st, VSlot { kind: VK_TEMP, is_v128: out_v128, reg: dst, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if sub_op == OP_SIMD_I8X16_EQ || sub_op == OP_SIMD_I8X16_NE || sub_op == OP_SIMD_V128_AND
        || sub_op == OP_SIMD_V128_ANDNOT || sub_op == OP_SIMD_V128_OR || sub_op == OP_SIMD_V128_XOR
        || sub_op == OP_SIMD_I8X16_ADD || sub_op == OP_SIMD_I8X16_SUB || sub_op == OP_SIMD_I32X4_ADD
        || sub_op == OP_SIMD_I32X4_SUB || sub_op == OP_SIMD_I64X2_ADD || sub_op == OP_SIMD_I64X2_SUB
    {
        if !unreach {
            let b_v, ok2 = pop_vslot(st); let a_v, ok1 = pop_vslot(st);
            guard ok1 && ok2 else { return WasmError.ValidationFailed; }
            let base_d = st.vstack_len;
            let r_a = ensure_in_reg(mod, st, a_v, base_d);
            let r_b = ensure_in_reg(mod, st, b_v, base_d + 1);
            let dst = home_slot(st, base_d);
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.SimdOp, r0: dst, r1: r_a, r2: r_b, imm: sub_op });
            guard push_vslot(st, VSlot { kind: VK_TEMP, is_v128: true, reg: dst, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    return WasmError.ValidationFailed;
}

fn compile_i32_binop(mod: Module&, st: CompState&, op: u8) -> WasmError {
    let b, ok2 = pop_vslot(st);
    let a, ok1 = pop_vslot(st);
    guard ok1 && ok2 else { return WasmError.ValidationFailed; }
    let base_d = st.vstack_len;
    let dst = home_slot(st, base_d);

    // Compile-time constant folding for non-trapping pure i32 ops
    if a.kind == VK_CONST32 && b.kind == VK_CONST32
        && op != OP_I32_DIV_S && op != OP_I32_DIV_U && op != OP_I32_REM_S && op != OP_I32_REM_U
    {
        let ua = a.bits as! u32;
        let ub = b.bits as! u32;
        let sa = ua as! i32;
        let sb = ub as! i32;
        var out_u: u32 = 0;
        var folded = true;
        if op == OP_I32_ADD { out_u = ua + ub; }
        else if op == OP_I32_SUB { out_u = ua - ub; }
        else if op == OP_I32_MUL { out_u = ua * ub; }
        else if op == OP_I32_AND { out_u = ua & ub; }
        else if op == OP_I32_OR { out_u = ua | ub; }
        else if op == OP_I32_XOR { out_u = ua ^ ub; }
        else if op == OP_I32_SHL { out_u = ua << (ub & 31); }
        else if op == OP_I32_SHR_S { out_u = (sa >> (ub & 31)) as! u32; }
        else if op == OP_I32_SHR_U { out_u = ua >> (ub & 31); }
        else if op == OP_I32_ROTL { out_u = core::rotl32(ua, ub); }
        else if op == OP_I32_ROTR { out_u = core::rotr32(ua, ub); }
        else { folded = false; }
        if folded {
            guard push_vslot(st, VSlot { kind: VK_CONST32, bits: out_u, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
    }

    // Immediate fusion (including commutative LHS constant swap)
    var lhs = a;
    var rhs = b;
    let commutative = op == OP_I32_ADD || op == OP_I32_MUL || op == OP_I32_AND
        || op == OP_I32_OR || op == OP_I32_XOR;
    if commutative && lhs.kind == VK_CONST32 && rhs.kind != VK_CONST32 {
        let tmp = lhs; lhs = rhs; rhs = tmp;
    }

    if rhs.kind == VK_CONST32 && op != OP_I32_DIV_S && op != OP_I32_DIV_U
        && op != OP_I32_REM_S && op != OP_I32_REM_U
    {
        if op == OP_I32_ROTL && lhs.kind == VK_TEMP && st.last_dst_ir == mod.ir.len - 1
            && mod.ir[st.last_dst_ir].r0 == lhs.reg
        {
            let prev = mod.ir[st.last_dst_ir];
            if prev.op == IrOp.I32Xor || prev.op == IrOp.I32Add {
                let fused = if prev.op == IrOp.I32Xor { IrOp.I32XorRotlImm } else { IrOp.I32AddRotlImm };
                mod.ir[st.last_dst_ir] = IrInstr {
                    op: fused, r0: dst, r1: prev.r1, r2: prev.r2, imm: rhs.bits as! u32,
                };
                touch_reg(st, dst);
                st.last_cmp_ir = -1;
                st.last_tee_ir = -1;
                st.last_fadd_ir = -1;
                guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
                return WasmError.Ok;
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
            OP_I32_ROTR => IrOp.I32RotrImm,
            _ => IrOp.Nop,
        };
        let _ = emit_dst_ir(mod, st, IrInstr { op: imm_op, r0: dst, r1: r_a, imm: rhs.bits as! u32, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }

    if op == OP_I32_XOR && st.last_dst_ir == mod.ir.len - 1
        && mod.ir[st.last_dst_ir].op == IrOp.I32ShrUImm
    {
        let prev = mod.ir[st.last_dst_ir];
        let a_is_prev = lhs.kind == VK_TEMP && lhs.reg == prev.r0
            && (rhs.kind == VK_LOCAL || rhs.kind == VK_TEMP) && rhs.reg != prev.r0;
        let b_is_prev = rhs.kind == VK_TEMP && rhs.reg == prev.r0
            && (lhs.kind == VK_LOCAL || lhs.kind == VK_TEMP) && lhs.reg != prev.r0;
        if a_is_prev || b_is_prev {
            let other_r = if a_is_prev { rhs.reg } else { lhs.reg };
            mod.ir[st.last_dst_ir] = IrInstr {
                op: IrOp.I32XorShrUImm, r0: dst, r1: other_r, r2: prev.r1, imm: prev.imm,
            };
            touch_reg(st, dst);
            st.last_cmp_ir = -1;
            st.last_tee_ir = -1;
            st.last_fadd_ir = -1;
            guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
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
        OP_I32_ROTR => IrOp.I32Rotr,
        _ => IrOp.Nop,
    };
    let _ = emit_dst_ir(mod, st, IrInstr { op: reg_op, r0: dst, r1: r_a, r2: r_b, .. });
    guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn compile_i32_cmp(mod: Module&, st: CompState&, op: u8) -> WasmError {
    let b, ok2 = pop_vslot(st);
    let a, ok1 = pop_vslot(st);
    guard ok1 && ok2 else { return WasmError.ValidationFailed; }
    let base_d = st.vstack_len;
    let dst = home_slot(st, base_d);

    var lhs = a;
    var rhs = b;
    var cmp_op = op;
    if lhs.kind == VK_CONST32 && rhs.kind != VK_CONST32 {
        let tmp = lhs; lhs = rhs; rhs = tmp;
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
            OP_I32_GE_U => IrOp.I32GeUImm,
            _ => IrOp.Nop,
        };
        let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, imm: rhs.bits as! u32, .. }, true);
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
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
        OP_I32_GE_U => IrOp.I32GeU,
        _ => IrOp.Nop,
    };
    let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. }, true);
    guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn compile_numeric_op(mod: Module&, st: CompState&, op: u8) -> WasmError {
    if op >= OP_I32_EQ && op <= OP_I32_GE_U {
        return compile_i32_cmp(mod, st, op);
    }
    if op >= OP_I32_ADD && op <= OP_I32_ROTR {
        return compile_i32_binop(mod, st, op);
    }
    if op == OP_I32_EQZ || op == OP_I32_CLZ || op == OP_I32_CTZ || op == OP_I32_POPCNT
        || op == OP_I64_EQZ || op == OP_I64_CLZ || op == OP_I64_CTZ || op == OP_I64_POPCNT
    {
        let a, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let dst = home_slot(st, base_d);
        let ir_op = match op {
            OP_I32_EQZ => IrOp.I32Eqz,
            OP_I32_CLZ => IrOp.I32Clz,
            OP_I32_CTZ => IrOp.I32Ctz,
            OP_I32_POPCNT => IrOp.I32Popcnt,
            OP_I64_EQZ => IrOp.I64Eqz,
            OP_I64_CLZ => IrOp.I64Clz,
            OP_I64_CTZ => IrOp.I64Ctz,
            OP_I64_POPCNT => IrOp.I64Popcnt,
            _ => IrOp.Nop,
        };
        let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, .. }, op == OP_I32_EQZ);
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_I64_EQ && op <= OP_I64_GE_U {
        let b, ok2 = pop_vslot(st); let a, ok1 = pop_vslot(st);
        guard ok1 && ok2 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let r_b = ensure_in_reg(mod, st, b, base_d + 1);
        let dst = home_slot(st, base_d);
        let ir_op = match op {
            OP_I64_EQ => IrOp.I64Eq, OP_I64_NE => IrOp.I64Ne,
            OP_I64_LT_S => IrOp.I64LtS, OP_I64_LT_U => IrOp.I64LtU,
            OP_I64_GT_S => IrOp.I64GtS, OP_I64_GT_U => IrOp.I64GtU,
            OP_I64_LE_S => IrOp.I64LeS, OP_I64_LE_U => IrOp.I64LeU,
            OP_I64_GE_S => IrOp.I64GeS, OP_I64_GE_U => IrOp.I64GeU,
            _ => IrOp.Nop,
        };
        let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_I64_ADD && op <= OP_I64_ROTR {
        let b, ok2 = pop_vslot(st); let a, ok1 = pop_vslot(st);
        guard ok1 && ok2 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let dst = home_slot(st, base_d);
        if op == OP_I64_MUL && (b.kind == VK_CONST64 || a.kind == VK_CONST64) {
            let lhs = if b.kind == VK_CONST64 { a } else { b };
            let cval = if b.kind == VK_CONST64 { b.bits } else { a.bits };
            if lhs.kind == VK_TEMP && st.last_dst_ir == mod.ir.len - 1
                && mod.ir[st.last_dst_ir].op == IrOp.I64Xor && mod.ir[st.last_dst_ir].r0 == lhs.reg
            {
                let cidx = add_const64(mod, cval);
                if cidx < 256 {
                    let prev = mod.ir[st.last_dst_ir];
                    mod.ir[st.last_dst_ir] = IrInstr {
                        op: IrOp.I64XorMulConst, r0: dst, r1: prev.r1, r2: prev.r2, imm: cidx,
                    };
                    touch_reg(st, dst);
                    st.last_cmp_ir = -1;
                    st.last_tee_ir = -1;
                    st.last_fadd_ir = -1;
                    guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
                    return WasmError.Ok;
                }
            }
            let r_a = ensure_in_reg(mod, st, lhs, base_d);
            let cidx = add_const64(mod, cval);
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.I64MulConst, r0: dst, r1: r_a, imm: cidx, .. });
            guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
        if op == OP_I64_SHR_U && b.kind == VK_CONST64 {
            let r_a = ensure_in_reg(mod, st, a, base_d);
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.I64ShrUImm, r0: dst, r1: r_a, imm: (b.bits & 63) as! u32, .. });
            guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let r_b = ensure_in_reg(mod, st, b, base_d + 1);
        let ir_op = match op {
            OP_I64_ADD => IrOp.I64Add, OP_I64_SUB => IrOp.I64Sub, OP_I64_MUL => IrOp.I64Mul,
            OP_I64_DIV_S => IrOp.I64DivS, OP_I64_DIV_U => IrOp.I64DivU,
            OP_I64_REM_S => IrOp.I64RemS, OP_I64_REM_U => IrOp.I64RemU,
            OP_I64_AND => IrOp.I64And, OP_I64_OR => IrOp.I64Or, OP_I64_XOR => IrOp.I64Xor,
            OP_I64_SHL => IrOp.I64Shl, OP_I64_SHR_S => IrOp.I64ShrS, OP_I64_SHR_U => IrOp.I64ShrU,
            OP_I64_ROTL => IrOp.I64Rotl, OP_I64_ROTR => IrOp.I64Rotr,
            _ => IrOp.Nop,
        };
        let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_F32_EQ && op <= OP_F32_GE {
        let b, ok2 = pop_vslot(st); let a, ok1 = pop_vslot(st);
        guard ok1 && ok2 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let r_b = ensure_in_reg(mod, st, b, base_d + 1);
        let dst = home_slot(st, base_d);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.F32Cmp, r0: dst, r1: r_a, r2: r_b, imm: op - OP_F32_EQ });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_F64_EQ && op <= OP_F64_GE {
        let b, ok2 = pop_vslot(st); let a, ok1 = pop_vslot(st);
        guard ok1 && ok2 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let dst = home_slot(st, base_d);
        var lhs = a;
        var rhs = b;
        var cmp_sub: u32 = op - OP_F64_EQ;
        if lhs.kind == VK_CONST64 && rhs.kind != VK_CONST64 {
            let tmp = lhs; lhs = rhs; rhs = tmp;
            if cmp_sub == FCMP_LT { cmp_sub = FCMP_GT; }
            else if cmp_sub == FCMP_GT { cmp_sub = FCMP_LT; }
            else if cmp_sub == FCMP_LE { cmp_sub = FCMP_GE; }
            else if cmp_sub == FCMP_GE { cmp_sub = FCMP_LE; }
        }
        if rhs.kind == VK_CONST64 {
            let r_a = ensure_in_reg(mod, st, lhs, base_d);
            let cidx = add_const64(mod, rhs.bits);
            let _ = emit_dst_ir(mod, st, IrInstr {
                op: IrOp.F64CmpConst, r0: dst, r1: r_a, r2: cmp_sub as! u8, imm: cidx,
            }, true);
            guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
        let r_a = ensure_in_reg(mod, st, lhs, base_d);
        let r_b = ensure_in_reg(mod, st, rhs, base_d + 1);
        let _ = emit_dst_ir(mod, st, IrInstr {
            op: IrOp.F64Cmp, r0: dst, r1: r_a, r2: r_b, imm: cmp_sub,
        }, true);
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_F32_ABS && op <= OP_F32_SQRT {
        let a, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let dst = home_slot(st, base_d);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.F32Unary, r0: dst, r1: r_a, imm: op - OP_F32_ABS, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_F32_ADD && op <= OP_F32_COPYSIGN {
        let b, ok2 = pop_vslot(st); let a, ok1 = pop_vslot(st);
        guard ok1 && ok2 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let r_b = ensure_in_reg(mod, st, b, base_d + 1);
        let dst = home_slot(st, base_d);
        if op <= OP_F32_DIV {
            let ir_op = match op {
                OP_F32_ADD => IrOp.F32Add, OP_F32_SUB => IrOp.F32Sub,
                OP_F32_MUL => IrOp.F32Mul, _ => IrOp.F32Div,
            };
            let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. });
        } else {
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.F32MinMax, r0: dst, r1: r_a, r2: r_b, imm: op - OP_F32_MIN });
        }
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_F64_ABS && op <= OP_F64_SQRT {
        let a, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let dst = home_slot(st, base_d);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.F64Unary, r0: dst, r1: r_a, imm: op - OP_F64_ABS, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op >= OP_F64_ADD && op <= OP_F64_COPYSIGN {
        let b, ok2 = pop_vslot(st); let a, ok1 = pop_vslot(st);
        guard ok1 && ok2 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let dst = home_slot(st, base_d);
        if (op == OP_F64_ADD || op == OP_F64_MUL) && (b.kind == VK_CONST64 || a.kind == VK_CONST64) {
            let lhs = if b.kind == VK_CONST64 { a } else { b };
            let cval = if b.kind == VK_CONST64 { b.bits } else { a.bits };
            let r_a = ensure_in_reg(mod, st, lhs, base_d);
            let cidx = add_const64(mod, cval);
            let ir_op = if op == OP_F64_ADD { IrOp.F64AddConst } else { IrOp.F64MulConst };
            let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, imm: cidx, .. });
            guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
        if op == OP_F64_SUB && b.kind == VK_CONST64 {
            let r_a = ensure_in_reg(mod, st, a, base_d);
            let cidx = add_const64(mod, b.bits);
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.F64SubConst, r0: dst, r1: r_a, imm: cidx, .. });
            guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
        if op == OP_F64_ADD && st.last_dst_ir == mod.ir.len - 1 {
            let prev = mod.ir[st.last_dst_ir];
            if prev.op == IrOp.F64Mul || prev.op == IrOp.F64Sub {
                let a_is_prev = a.kind == VK_TEMP && a.reg == prev.r0 && (b.kind == VK_LOCAL || b.kind == VK_TEMP) && b.reg != prev.r0;
                let b_is_prev = b.kind == VK_TEMP && b.reg == prev.r0 && (a.kind == VK_LOCAL || a.kind == VK_TEMP) && a.reg != prev.r0;
                if a_is_prev || b_is_prev {
                    let other_r = if a_is_prev { b.reg } else { a.reg };
                    let fused = if prev.op == IrOp.F64Mul { IrOp.F64MulAdd } else { IrOp.F64SubAdd };
                    mod.ir[st.last_dst_ir] = IrInstr {
                        op: fused, r0: dst, r1: prev.r1, r2: prev.r2, imm: other_r,
                    };
                    touch_reg(st, dst);
                    st.last_cmp_ir = -1;
                    st.last_tee_ir = -1;
                    st.last_fadd_ir = -1;
                    guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
                    return WasmError.Ok;
                }
            }
        }
        let r_a = ensure_in_reg(mod, st, a, base_d);
        let r_b = ensure_in_reg(mod, st, b, base_d + 1);
        if op <= OP_F64_DIV {
            let ir_op = match op {
                OP_F64_ADD => IrOp.F64Add, OP_F64_SUB => IrOp.F64Sub,
                OP_F64_MUL => IrOp.F64Mul, _ => IrOp.F64Div,
            };
            let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_a, r2: r_b, .. });
        } else {
            let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.F64MinMax, r0: dst, r1: r_a, r2: r_b, imm: op - OP_F64_MIN });
        }
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }

    // Conversion & sign-extension opcodes (0xA7..0xC4)
    let a, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
    // All i32/f32 values are canonically zero-extended to u64 in registers:
    // i64.extend_i32_u and same-width bitcasts are zero-cost no-ops!
    if op == OP_I64_EXTEND_I32_U {
        if a.kind == VK_CONST32 {
            guard push_vslot(st, VSlot { kind: VK_CONST64, bits: a.bits & 0xFFFFFFFF, .. }) else {
                return WasmError.ValidationFailed;
            }
            return WasmError.Ok;
        }
        if a.kind == VK_LOCAL || a.kind == VK_TEMP {
            guard push_vslot(st, a) else { return WasmError.ValidationFailed; }
            return WasmError.Ok;
        }
    }
    if op == OP_I32_REINTERPRET_F32 || op == OP_I64_REINTERPRET_F64
        || op == OP_F32_REINTERPRET_I32 || op == OP_F64_REINTERPRET_I64
    {
        guard push_vslot(st, a) else { return WasmError.ValidationFailed; }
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
        OP_I32_REINTERPRET_F32 => IrOp.Mov,
        OP_I64_REINTERPRET_F64 => IrOp.Mov,
        OP_F32_REINTERPRET_I32 => IrOp.Mov,
        OP_F64_REINTERPRET_I64 => IrOp.Mov,
        _ => IrOp.ConvCold,
    };
    let _ = emit_dst_ir(mod, st, IrInstr { op: fast_conv, r0: dst, r1: r_a, imm: op, .. });
    guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn compile_memory_op(mod: Module&, st: CompState&, op: u8, code: const u8[:], ip: i64&, unreach: bool) -> WasmError {
    guard mod.memories.len > 0 else { return WasmError.ValidationFailed; }
    let align, ok_a = decode_u32_leb(code, ip);
    let offset, ok_o = decode_u32_leb(code, ip);
    guard ok_a && ok_o && align <= mem_natural_align_log2(op) else { return WasmError.ValidationFailed; }
    guard !unreach else { return WasmError.Ok; }

    if op >= OP_I32_STORE && op <= OP_I64_STORE32 {
        let val_v, ok1 = pop_vslot(st);
        let base_v, ok2 = pop_vslot(st);
        guard ok1 && ok2 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        if op == OP_I32_STORE8 && val_v.kind == VK_CONST32 {
            if offset == 0 && base_v.kind == VK_TEMP && st.last_dst_ir == mod.ir.len - 1
                && mod.ir[st.last_dst_ir].op == IrOp.I32AddImm && mod.ir[st.last_dst_ir].r0 == base_v.reg
            {
                let prev = mod.ir[st.last_dst_ir];
                mod.ir[st.last_dst_ir] = IrInstr {
                    op: IrOp.I32Store8ImmAdd, r0: (val_v.bits & 0xFF) as! u8, r1: prev.r1, imm: prev.imm, ..
                };
                st.last_dst_ir = -1;
                st.last_cmp_ir = -1;
                st.last_tee_ir = -1;
                st.last_fadd_ir = -1;
                st.last_fadd_ir = -1;
                return WasmError.Ok;
            }
            let r_base = ensure_in_reg(mod, st, base_v, base_d);
            let _ = emit_ir(mod, st, IrInstr {
                op: IrOp.I32Store8Imm, r0: (val_v.bits & 0xFF) as! u8, r1: r_base, imm: offset, ..
            });
            return WasmError.Ok;
        }
        if (op == OP_I32_STORE || op == OP_F32_STORE) && offset == 0
            && base_v.kind == VK_TEMP && st.last_dst_ir == mod.ir.len - 1
            && mod.ir[st.last_dst_ir].op == IrOp.I32AddImm && mod.ir[st.last_dst_ir].r0 == base_v.reg
            && (val_v.kind == VK_LOCAL || val_v.kind == VK_TEMP) && val_v.reg != base_v.reg
        {
            let prev = mod.ir[st.last_dst_ir];
            mod.ir[st.last_dst_ir] = IrInstr {
                op: IrOp.I32StoreAdd, r1: prev.r1, r2: val_v.reg, imm: prev.imm, ..
            };
            st.last_dst_ir = -1;
            st.last_cmp_ir = -1;
            st.last_tee_ir = -1;
            st.last_fadd_ir = -1;
            return WasmError.Ok;
        }
        let r_base = ensure_in_reg(mod, st, base_v, base_d);
        let r_val = ensure_in_reg(mod, st, val_v, base_d + 1);
        let ir_op = match op {
            OP_I32_STORE => IrOp.I32Store, OP_I64_STORE => IrOp.I64Store,
            OP_F32_STORE => IrOp.I32Store, OP_F64_STORE => IrOp.I64Store,
            OP_I32_STORE8 => IrOp.I32Store8, OP_I32_STORE16 => IrOp.I32Store16,
            OP_I64_STORE8 => IrOp.I64Store8, OP_I64_STORE16 => IrOp.I64Store16,
            OP_I64_STORE32 => IrOp.I64Store32,
            _ => IrOp.Nop,
        };
        let _ = emit_ir(mod, st, IrInstr { op: ir_op, r1: r_base, r2: r_val, imm: offset, .. });
        return WasmError.Ok;
    }

    let base_v, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
    let base_d = st.vstack_len;
    let dst = home_slot(st, base_d);
    if (op == OP_I32_LOAD8_U || op == OP_I32_LOAD || op == OP_F32_LOAD) && offset == 0
        && base_v.kind == VK_TEMP && st.last_dst_ir == mod.ir.len - 1
        && mod.ir[st.last_dst_ir].op == IrOp.I32AddImm && mod.ir[st.last_dst_ir].r0 == base_v.reg
    {
        let prev = mod.ir[st.last_dst_ir];
        let fused = if op == OP_I32_LOAD8_U { IrOp.I32Load8UAdd } else { IrOp.I32LoadAdd };
        mod.ir[st.last_dst_ir] = IrInstr { op: fused, r0: dst, r1: prev.r1, imm: prev.imm, .. };
        touch_reg(st, dst);
        st.last_cmp_ir = -1;
        st.last_tee_ir = -1;
        st.last_fadd_ir = -1;
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    let r_base = ensure_in_reg(mod, st, base_v, base_d);
    let ir_op = match op {
        OP_I32_LOAD => IrOp.I32Load, OP_I64_LOAD => IrOp.I64Load,
        OP_F32_LOAD => IrOp.F32Load, OP_F64_LOAD => IrOp.F64Load,
        OP_I32_LOAD8_S => IrOp.I32Load8S, OP_I32_LOAD8_U => IrOp.I32Load8U,
        OP_I32_LOAD16_S => IrOp.I32Load16S, OP_I32_LOAD16_U => IrOp.I32Load16U,
        OP_I64_LOAD8_S => IrOp.I64Load8S, OP_I64_LOAD8_U => IrOp.I64Load8U,
        OP_I64_LOAD16_S => IrOp.I64Load16S, OP_I64_LOAD16_U => IrOp.I64Load16U,
        OP_I64_LOAD32_S => IrOp.I64Load32S, OP_I64_LOAD32_U => IrOp.I64Load32U,
        _ => IrOp.Nop,
    };
    let _ = emit_dst_ir(mod, st, IrInstr { op: ir_op, r0: dst, r1: r_base, imm: offset, .. });
    guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn compile_branch(mod: Module&, st: CompState&, depth: u32, is_cond: bool) -> WasmError {
    let ctrl_top = st.ctrl_len;
    guard depth < ctrl_top else { return WasmError.ValidationFailed; }
    let t_idx = ctrl_top - 1 - depth;
    let tf = st.ctrl[t_idx];
    let arity = if tf.kind == CTRL_KIND_LOOP { tf.params_arity as i64 } else { tf.results_arity as i64 };
    let fuel = ir_fuel_byte(st.block_ops);

    if !is_cond {
        st.block_ops = 0;
        if tf.kind == CTRL_KIND_FUNC {
            guard emit_return_epilogue(mod, st, arity, fuel) else { return WasmError.ValidationFailed; }
            st.ctrl[ctrl_top - 1].unreachable = true;
            return WasmError.Ok;
        }
        if arity > 0 {
            guard materialize_range_to_base(mod, st, tf.base_depth, arity) else {
                return WasmError.ValidationFailed;
            }
        }
        if tf.kind == CTRL_KIND_LOOP {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: fuel, imm: tf.start_pc, .. });
        } else {
            let br_idx = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: fuel, imm: 0, .. });
            guard add_fixup(st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
        }
        st.ctrl[ctrl_top - 1].unreachable = true;
        return WasmError.Ok;
    }

    // Conditional br_if
    let cond_v, ok_c = pop_vslot(st); guard ok_c else { return WasmError.ValidationFailed; }
    let needs_shift = arity > 0 && (st.vstack_len - arity != tf.base_depth);
    st.block_ops = 0;

    if !needs_shift {
        if arity > 0 {
            guard materialize_range_to_base(mod, st, tf.base_depth, arity) else {
                return WasmError.ValidationFailed;
            }
        }
        let target_pc = if tf.kind == CTRL_KIND_LOOP { tf.start_pc } else { 0 };
        var br_idx = try_fuse_cmp_branch(mod, st, cond_v, false, target_pc, fuel);
        if br_idx < 0 && cond_v.kind == VK_LOCAL && st.last_tee_ir == mod.ir.len - 1 {
            let prev_t = mod.ir[st.last_tee_ir];
            if prev_t.op == IrOp.I32AddImm && prev_t.r0 == cond_v.reg && prev_t.r1 == cond_v.reg
                && prev_t.imm == 0xFFFFFFFF
            {
                br_idx = st.last_tee_ir;
                mod.ir[br_idx] = IrInstr {
                    op: IrOp.I32DecBrIf, r0: prev_t.r0, r1: fuel, imm: target_pc, ..
                };
                st.last_dst_ir = -1;
                st.last_cmp_ir = -1;
                st.last_tee_ir = -1;
                st.last_fadd_ir = -1;
                st.last_fadd_ir = -1;
            }
        }
        if br_idx < 0 {
            let r_c = ensure_in_reg(mod, st, cond_v, st.vstack_len);
            br_idx = emit_ir(mod, st, IrInstr { op: IrOp.BrIf, r0: fuel, r1: r_c, imm: target_pc, .. });
        }
        if tf.kind != CTRL_KIND_LOOP {
            guard add_fixup(st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
        }
        return WasmError.Ok;
    }

    // Multi-value br_if needing value relocation only when taken: skip over copy+br if !cond.
    let r_c = ensure_in_reg(mod, st, cond_v, st.vstack_len);
    let skip_idx = emit_ir(mod, st, IrInstr { op: IrOp.BrIfZero, r0: fuel, r1: r_c, imm: 0, .. });
    if tf.kind == CTRL_KIND_FUNC {
        guard emit_return_epilogue(mod, st, arity, 1) else { return WasmError.ValidationFailed; }
    } else {
        guard materialize_range_to_base(mod, st, tf.base_depth, arity) else {
            return WasmError.ValidationFailed;
        }
        if tf.kind == CTRL_KIND_LOOP {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: 1, imm: tf.start_pc, .. });
        } else {
            let br_idx = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: 1, imm: 0, .. });
            guard add_fixup(st, br_idx, t_idx) else { return WasmError.ValidationFailed; }
        }
    }
    mod.ir[skip_idx].imm = mod.ir.len as! u32;
    return WasmError.Ok;
}

fn compile_call(mod: Module&, st: CompState&, target_func: u32) -> WasmError {
    guard target_func < st.total_funcs else { return WasmError.ValidationFailed; }
    let type_idx = if target_func < mod.import_func_count {
        mod.import_funcs[target_func].type_idx
    } else {
        mod.funcs[target_func - mod.import_func_count].type_idx
    };
    let ft = mod.types[type_idx];
    let p_cnt: i64 = ft.param_len;
    let r_cnt: i64 = ft.result_len;
    guard st.vstack_len >= p_cnt else { return WasmError.ValidationFailed; }

    let arg_start = st.vstack_len - p_cnt;
    let call_base = home_slot(st, arg_start);
    let cb_i: i64 = call_base;
    guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
    for j in p_cnt {
        emit_move_to(mod, st, call_base + (j as! u8), st.vstack[arg_start + j]);
    }
    let fuel = ir_fuel_byte(st.block_ops);
    st.block_ops = 0;

    if target_func < mod.import_func_count {
        let _ = emit_ir(mod, st, IrInstr {
            op:  IrOp.CallImport,
            r0:  call_base,
            r1:  fuel,
            imm: target_func,
            ..
        });
    } else {
        let internal_idx = target_func - mod.import_func_count;
        let _ = emit_ir(mod, st, IrInstr {
            op:  IrOp.CallInternal,
            r0:  call_base,
            r1:  fuel,
            imm: internal_idx,
            ..
        });
    }

    st.vstack_len = arg_start;
    for j in r_cnt {
        let r_slot = call_base + (j as! u8);
        touch_reg(st, r_slot);
        let rs_i: i64 = ft.result_start;
        let is_v = mod.type_vals[rs_i + j] == ValType.V128;
        guard push_vslot(st, VSlot { kind: VK_TEMP, is_v128: is_v, reg: r_slot, .. }) else {
            return WasmError.ValidationFailed;
        }
    }
    return WasmError.Ok;
}

fn compile_non_ctrl_op(
    mod:        Module&,
    st:         CompState&,
    code:       const u8[:],
    ip:         i64&,
    op:         u8,
    local_v128: const u64[:],
    unreach:    bool,
) -> WasmError {
    if op == OP_UNREACHABLE {
        if !unreach {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.TrapUnreach, .. });
            st.ctrl[st.ctrl_len - 1].unreachable = true;
        }
        return WasmError.Ok;
    }
    if op == OP_NOP { return WasmError.Ok; }
    if op == OP_RETURN {
        if !unreach {
            let fuel = ir_fuel_byte(st.block_ops);
            st.block_ops = 0;
            guard emit_return_epilogue(mod, st, st.ctrl[0].results_arity, fuel) else {
                return WasmError.ValidationFailed;
            }
            st.ctrl[st.ctrl_len - 1].unreachable = true;
        }
        return WasmError.Ok;
    }
    if op == OP_BR || op == OP_BR_IF {
        let depth, ok_d = decode_u32_leb(code, ip);
        guard ok_d && depth < st.ctrl_len else { return WasmError.ValidationFailed; }
        if !unreach { return compile_branch(mod, st, depth, op == OP_BR_IF); }
        return WasmError.Ok;
    }
    if op == OP_BR_TABLE {
        let count, ok_c = decode_u32_leb(code, ip);
        guard ok_c else { return WasmError.ValidationFailed; }
        var depths = default<u32[256]>();
        var depths_len: i64 = 0;
        guard count <= 255 else { return WasmError.ValidationFailed; }
        for _ in count as i64 {
            let d, ok_d = decode_u32_leb(code, ip);
            guard ok_d && d < st.ctrl_len else { return WasmError.ValidationFailed; }
            depths[depths_len] = d;
            depths_len += 1;
        }
        let def_d, ok_def = decode_u32_leb(code, ip);
        guard ok_def && def_d < st.ctrl_len else { return WasmError.ValidationFailed; }
        guard !unreach else { return WasmError.Ok; }

        let idx_v, ok_iv = pop_vslot(st); guard ok_iv else { return WasmError.ValidationFailed; }
        let r_idx = ensure_in_reg(mod, st, idx_v, st.vstack_len);
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;

        let bt_idx = mod.br_tables.len as! u32;
        let tgt_start = mod.br_targets.len as! u32;
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.BrTable, r0: fuel, r1: r_idx, imm: bt_idx, .. });
        // Allocate target slots + default target placeholder
        for _ in depths_len { mod.br_targets.push(0); }
        let def_slot = mod.br_targets.len;
        mod.br_targets.push(0);
        mod.br_tables.push(BrTableDesc { start: tgt_start, count: count, default_pc: 0 });

        let ctrl_top = st.ctrl_len;
        // Emit trampolines for each entry (or direct target if arity==0 and non-func)
        for j in depths_len + 1 {
            let d = if j < depths_len { depths[j] } else { def_d };
            let d_i: i64 = d;
            let t_idx = ctrl_top - 1 - d_i;
            let tf = st.ctrl[t_idx];
            let arity: i64 = if tf.kind == CTRL_KIND_LOOP { tf.params_arity } else { tf.results_arity };
            let ts_i:  i64 = tgt_start;
            let tbl_pos = ts_i + j;
            if tf.kind != CTRL_KIND_FUNC && arity == 0 {
                if tf.kind == CTRL_KIND_LOOP {
                    mod.br_targets[tbl_pos] = tf.start_pc;
                } else {
                    guard add_fixup(st, tbl_pos, t_idx, true) else { return WasmError.ValidationFailed; }
                }
            } else {
                let tramp_pc = mod.ir.len as! u32;
                mod.br_targets[tbl_pos] = tramp_pc;
                if tf.kind == CTRL_KIND_FUNC {
                    guard emit_return_epilogue(mod, st, arity, 1) else { return WasmError.ValidationFailed; }
                } else {
                    guard materialize_range_to_base(mod, st, tf.base_depth, arity) else {
                        return WasmError.ValidationFailed;
                    }
                    if tf.kind == CTRL_KIND_LOOP {
                        let _ = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: 1, imm: tf.start_pc, .. });
                    } else {
                        let br_i = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: 1, imm: 0, .. });
                        guard add_fixup(st, br_i, t_idx) else { return WasmError.ValidationFailed; }
                    }
                }
            }
        }
        mod.br_tables[bt_idx].default_pc = def_slot as! u32;
        st.ctrl[ctrl_top - 1].unreachable = true;
        return WasmError.Ok;
    }
    if op == OP_CALL {
        let f_idx, ok_f = decode_u32_leb(code, ip);
        guard ok_f && f_idx < st.total_funcs else { return WasmError.ValidationFailed; }
        if !unreach { return compile_call(mod, st, f_idx); }
        return WasmError.Ok;
    }
    if op == OP_CALL_INDIRECT {
        let type_idx, ok_ti = decode_u32_leb(code, ip);
        let tbl_idx, ok_tb = decode_u32_leb(code, ip);
        guard ok_ti && ok_tb && type_idx < mod.types.len && tbl_idx == 0 && mod.tables.len > 0 else {
            return WasmError.ValidationFailed;
        }
        guard !unreach else { return WasmError.Ok; }
        let elem_v, ok_e = pop_vslot(st); guard ok_e else { return WasmError.ValidationFailed; }
        let ft = mod.types[type_idx];
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        guard st.vstack_len >= p_cnt else { return WasmError.ValidationFailed; }
        let arg_start = st.vstack_len - p_cnt;
        let call_base = home_slot(st, arg_start);
        let cb_i: i64 = call_base;
        guard cb_i + max(p_cnt, r_cnt) <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
        // Put elem_idx in a temp slot ABOVE args so moving args doesn't clobber it.
        let r_elem = ensure_in_reg(mod, st, elem_v, st.vstack_len);
        for j in p_cnt {
            emit_move_to(mod, st, call_base + (j as! u8), st.vstack[arg_start + j]);
        }
        let fuel = ir_fuel_byte(st.block_ops);
        st.block_ops = 0;
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.CallIndirect, r0: call_base, r1: r_elem, r2: fuel, imm: type_idx });
        st.vstack_len = arg_start;
        for j in r_cnt {
            let r_slot = call_base + (j as! u8);
            touch_reg(st, r_slot);
            let rs_i: i64 = ft.result_start;
            let is_v = mod.type_vals[rs_i + j] == ValType.V128;
            guard push_vslot(st, VSlot { kind: VK_TEMP, is_v128: is_v, reg: r_slot, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_DROP {
        if !unreach {
            let _, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        }
        return WasmError.Ok;
    }
    if op == OP_SELECT || op == OP_SELECT_TYPED {
        if op == OP_SELECT_TYPED {
            let cnt, ok_c = decode_u32_leb(code, ip);
            guard ok_c && cnt == 1 && ip < code.len else { return WasmError.ValidationFailed; }
            let vt, ok_vt = parse_val_type(code[ip]);
            ip += 1;
            guard ok_vt && vt != ValType.EmptyBlock else { return WasmError.ValidationFailed; }
        }
        guard !unreach else { return WasmError.Ok; }
        let c_v, ok1 = pop_vslot(st); let v2, ok2 = pop_vslot(st); let v1, ok3 = pop_vslot(st);
        guard ok1 && ok2 && ok3 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_v1 = ensure_in_reg(mod, st, v1, base_d);
        let r_v2 = ensure_in_reg(mod, st, v2, base_d + 1);
        let r_c = ensure_in_reg(mod, st, c_v, base_d + 2);
        let dst = home_slot(st, base_d);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.Select, r0: dst, r1: r_v1, r2: r_v2, imm: r_c });
        guard push_vslot(st, VSlot { kind: VK_TEMP, is_v128: v1.is_v128, reg: dst, .. }) else {
            return WasmError.ValidationFailed;
        }
        return WasmError.Ok;
    }
    if op == OP_LOCAL_GET {
        let l_idx, ok_l = decode_u32_leb(code, ip);
        let li: i64 = l_idx;
        guard ok_l && li < st.num_locals else { return WasmError.ValidationFailed; }
        if !unreach {
            let is_v = (local_v128[li >> 6] & ((1 as u64) << ((li & 63) as! u32))) != 0;
            guard push_vslot(st, VSlot { kind: VK_LOCAL, is_v128: is_v, reg: l_idx as! u8, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_LOCAL_SET || op == OP_LOCAL_TEE {
        let l_idx, ok_l = decode_u32_leb(code, ip);
        let li: i64 = l_idx;
        guard ok_l && li < st.num_locals else { return WasmError.ValidationFailed; }
        guard !unreach else { return WasmError.Ok; }
        let k = l_idx as! u8;
        let val, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        let preserved = preserve_local(mod, st, k, st.vstack_len);
        if !preserved && val.kind == VK_TEMP && st.last_dst_ir == mod.ir.len - 1
            && mod.ir[st.last_dst_ir].r0 == val.reg
        {
            let patched_idx = st.last_dst_ir;
            mod.ir[patched_idx].r0 = k;
            st.last_dst_ir = -1;
            st.last_cmp_ir = -1;
            st.last_tee_ir = patched_idx;
        } else {
            emit_move_to(mod, st, k, val);
        }
        if op == OP_LOCAL_TEE {
            guard push_vslot(st, VSlot { kind: VK_LOCAL, is_v128: val.is_v128, reg: k, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_GLOBAL_GET {
        let g_idx, ok_g = decode_u32_leb(code, ip);
        guard ok_g && g_idx < mod.globals.len else { return WasmError.ValidationFailed; }
        guard !unreach else { return WasmError.Ok; }
        let dst = home_slot(st, st.vstack_len);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.GlobalGet, r0: dst, imm: g_idx, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_GLOBAL_SET {
        let g_idx, ok_g = decode_u32_leb(code, ip);
        guard ok_g && g_idx < mod.globals.len && mod.globals[g_idx as i64].global_type.is_mut else {
            return WasmError.ValidationFailed;
        }
        guard !unreach else { return WasmError.Ok; }
        let val, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        let r_v = ensure_in_reg(mod, st, val, st.vstack_len);
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.GlobalSet, r1: r_v, imm: g_idx, .. });
        return WasmError.Ok;
    }
    if op == OP_TABLE_GET {
        let tbl_idx, ok_t = decode_u32_leb(code, ip);
        guard ok_t && tbl_idx == 0 && mod.tables.len > 0 else { return WasmError.ValidationFailed; }
        guard !unreach else { return WasmError.Ok; }
        let iv, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_i = ensure_in_reg(mod, st, iv, base_d);
        let dst = home_slot(st, base_d);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.TableGet, r0: dst, r1: r_i, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_TABLE_SET {
        let tbl_idx, ok_t = decode_u32_leb(code, ip);
        guard ok_t && tbl_idx == 0 && mod.tables.len > 0 else { return WasmError.ValidationFailed; }
        guard !unreach else { return WasmError.Ok; }
        let rv, ok1 = pop_vslot(st); let iv, ok2 = pop_vslot(st);
        guard ok1 && ok2 else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_i = ensure_in_reg(mod, st, iv, base_d);
        let r_r = ensure_in_reg(mod, st, rv, base_d + 1);
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.TableSet, r1: r_i, r2: r_r, .. });
        return WasmError.Ok;
    }
    if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
        return compile_memory_op(mod, st, op, code, ip, unreach);
    }
    if op == OP_MEMORY_SIZE {
        guard mod.memories.len > 0 && ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        guard !unreach else { return WasmError.Ok; }
        let dst = home_slot(st, st.vstack_len);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.MemorySize, r0: dst, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_MEMORY_GROW {
        guard mod.memories.len > 0 && ip < code.len && code[ip] == 0x00 else { return WasmError.ValidationFailed; }
        ip += 1;
        guard !unreach else { return WasmError.Ok; }
        let dv, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_d = ensure_in_reg(mod, st, dv, base_d);
        let dst = home_slot(st, base_d);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.MemoryGrow, r0: dst, r1: r_d, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_I32_CONST {
        let val, ok_v = decode_i32_leb(code, ip); guard ok_v else { return WasmError.ValidationFailed; }
        if !unreach {
            guard push_vslot(st, VSlot { kind: VK_CONST32, bits: val as! u32, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_I64_CONST {
        let val, ok_v = decode_i64_leb(code, ip); guard ok_v else { return WasmError.ValidationFailed; }
        if !unreach {
            guard push_vslot(st, VSlot { kind: VK_CONST64, bits: val as! u64, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_F32_CONST {
        guard ip + 4 <= code.len else { return WasmError.ValidationFailed; }
        let u = core::read_le_u32(code, ip);
        ip += 4;
        if !unreach {
            guard push_vslot(st, VSlot { kind: VK_CONST32, bits: u, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_F64_CONST {
        guard ip + 8 <= code.len else { return WasmError.ValidationFailed; }
        let u = core::read_le_u64(code, ip);
        ip += 8;
        if !unreach {
            guard push_vslot(st, VSlot { kind: VK_CONST64, bits: u, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_REF_NULL {
        guard ip < code.len else { return WasmError.ValidationFailed; }
        let vt, ok_vt = parse_val_type(code[ip]);
        ip += 1;
        guard ok_vt && (vt == ValType.FuncRef || vt == ValType.ExternRef) else { return WasmError.ValidationFailed; }
        if !unreach {
            guard push_vslot(st, VSlot { kind: VK_CONST32, bits: REF_NULL_BITS, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op == OP_REF_IS_NULL {
        guard !unreach else { return WasmError.Ok; }
        let v, ok = pop_vslot(st); guard ok else { return WasmError.ValidationFailed; }
        let base_d = st.vstack_len;
        let r_v = ensure_in_reg(mod, st, v, base_d);
        let dst = home_slot(st, base_d);
        let _ = emit_dst_ir(mod, st, IrInstr { op: IrOp.RefIsNull, r0: dst, r1: r_v, .. });
        guard push_vslot(st, VSlot { kind: VK_TEMP, reg: dst, .. }) else { return WasmError.ValidationFailed; }
        return WasmError.Ok;
    }
    if op == OP_REF_FUNC {
        let f_idx, ok_f = decode_u32_leb(code, ip);
        guard ok_f && f_idx < st.total_funcs else { return WasmError.ValidationFailed; }
        if !unreach {
            guard push_vslot(st, VSlot { kind: VK_CONST32, bits: f_idx, .. }) else {
                return WasmError.ValidationFailed;
            }
        }
        return WasmError.Ok;
    }
    if op >= OP_I32_EQZ && op <= OP_I64_EXTEND32_S {
        guard !unreach else { return WasmError.Ok; }
        return compile_numeric_op(mod, st, op);
    }
    if op == OP_PREFIX_FC { return compile_fc_op(mod, st, code, ip, unreach); }
    if op == OP_PREFIX_FD { return compile_fd_op(mod, st, code, ip, unreach); }
    return WasmError.ValidationFailed;
}

// Validates a single function body and compiles it in one pass into `mod.ir`.
fn validate_function(mod: Module&, fn_idx: i64) -> WasmError {
    let fn_body = mod.funcs[fn_idx];
    guard fn_body.type_idx < mod.types.len else { return WasmError.TypeValidationFailed; }
    let ft = mod.types[fn_body.type_idx];
    let p_len:   i64 = ft.param_len;
    let loc_len: i64 = fn_body.total_locals;
    let r_len:   i64 = ft.result_len;
    let total_locals = p_len + loc_len;
    guard total_locals <= MAX_FRAME_SLOTS else { return WasmError.ValidationFailed; }
    let code = func_code_slice(mod, fn_body);
    guard code.len > 0 else { return WasmError.InvalidCodeBody; }

    var local_v128: u64[4] = [0, 0, 0, 0];
    var has_ref = false;
    var loc_cursor: i64 = 0;
    let ps_i: i64 = ft.param_start;
    for i in p_len {
        let vt = mod.type_vals[ps_i + i];
        if vt == ValType.V128 {
            mod.uses_v128 = true;
            local_v128[loc_cursor >> 6] |= (1 as u64) << ((loc_cursor & 63) as! u32);
        }
        loc_cursor += 1;
    }
    let ld_start: i64 = fn_body.local_start;
    let ld_len:   i64 = fn_body.local_decl_len;
    for g in ld_len {
        let decl = mod.local_decls[ld_start + g];
        if decl.val_type == ValType.FuncRef || decl.val_type == ValType.ExternRef { has_ref = true; }
        let is_v = decl.val_type == ValType.V128;
        if is_v { mod.uses_v128 = true; }
        let d_cnt: i64 = decl.count;
        for _ in d_cnt {
            if is_v && loc_cursor < MAX_FRAME_SLOTS {
                local_v128[loc_cursor >> 6] |= (1 as u64) << ((loc_cursor & 63) as! u32);
            }
            loc_cursor += 1;
        }
    }

    let ir_start = mod.ir.len as! u32;
    var st = CompState {
        num_locals:  total_locals,
        max_reg:     max(total_locals, r_len),
        total_funcs: mod.import_func_count + (mod.funcs.len as! u32),
        ..
    };
    st.ctrl[0] = CompCtrl {
        kind:          CTRL_KIND_FUNC,
        start_pc:      ir_start,
        base_depth:    0,
        params_arity:  ft.param_len,
        results_arity: ft.result_len,
        ..
    };
    st.ctrl_len = 1;

    var ip: i64 = 0;
    while ip < code.len {
        let op = code[ip];
        ip += 1;
        st.block_ops += 1;
        let cur_idx = st.ctrl_len - 1;
        let unreach = st.ctrl[cur_idx].unreachable;

        if op == OP_BLOCK || op == OP_LOOP || op == OP_IF {
            let p_arity, r_arity, ok_bt = parse_block_type(mod, code, ip);
            guard ok_bt && st.ctrl_len < 256 && st.ctrl_len < mod.limits.max_control_depth else {
                return WasmError.ValidationFailed;
            }
            var if_br:  i64 = -1;
            var base_d: i64 = 0;
            let pa_i: i64 = p_arity;
            if !unreach {
                var cond_v = VSlot { .. };
                if op == OP_IF {
                    let cv, ok_c = pop_vslot(st); guard ok_c else { return WasmError.ValidationFailed; }
                    cond_v = cv;
                }
                guard st.vstack_len >= pa_i else { return WasmError.ValidationFailed; }
                base_d = st.vstack_len - pa_i;
                let moved = preserve_all_locals(mod, st, st.vstack_len);
                if p_arity > 0 {
                    guard materialize_range_to_base(mod, st, base_d, pa_i) else {
                        return WasmError.ValidationFailed;
                    }
                }
                if op == OP_IF {
                    let fuel = ir_fuel_byte(st.block_ops);
                    st.block_ops = 0;
                    if !moved && p_arity == 0 {
                        if_br = try_fuse_cmp_branch(mod, st, cond_v, true, 0, fuel);
                    }
                    if if_br < 0 {
                        let r_c = ensure_in_reg(mod, st, cond_v, st.vstack_len);
                        if_br = emit_ir(mod, st, IrInstr { op: IrOp.BrIfZero, r0: fuel, r1: r_c, imm: 0, .. });
                    }
                } else if op == OP_LOOP {
                    st.last_dst_ir = -1;
                    st.last_cmp_ir = -1;
                    st.last_tee_ir = -1;
                    st.last_fadd_ir = -1;
                }
            }
            let kind = if op == OP_LOOP { CTRL_KIND_LOOP } else if op == OP_IF { CTRL_KIND_IF } else { CTRL_KIND_BLOCK };
            st.ctrl[st.ctrl_len] = CompCtrl {
                kind:          kind,
                start_pc:      mod.ir.len as! u32,
                if_br_idx:     if_br,
                base_depth:    base_d,
                params_arity:  p_arity,
                results_arity: r_arity,
                unreachable:   unreach,
                ..
            };
            st.ctrl_len += 1;
        } else if op == OP_ELSE {
            guard st.ctrl_len > 1 else { return WasmError.ValidationFailed; }
            let f = st.ctrl[cur_idx];
            guard f.kind == CTRL_KIND_IF && !f.has_else else { return WasmError.ValidationFailed; }
            st.ctrl[cur_idx].has_else = true;

            let parent_unreach = st.ctrl[cur_idx - 1].unreachable;
            if !parent_unreach {
                if !f.unreachable {
                    let ra_i: i64 = f.results_arity;
                    if ra_i > 0 {
                        guard materialize_range_to_base(mod, st, f.base_depth, ra_i) else {
                            return WasmError.ValidationFailed;
                        }
                    }
                    let fuel = ir_fuel_byte(st.block_ops);
                    st.block_ops = 0;
                    let end_br = emit_ir(mod, st, IrInstr { op: IrOp.Br, r0: fuel, imm: 0, .. });
                    guard add_fixup(st, end_br, cur_idx) else { return WasmError.ValidationFailed; }
                }
                if f.if_br_idx >= 0 {
                    mod.ir[f.if_br_idx].imm = mod.ir.len as! u32;
                }
                st.ctrl[cur_idx].unreachable = false;
                st.vstack_len = f.base_depth;
                let pa_i: i64 = f.params_arity;
                for j in pa_i {
                    let h = home_slot(st, f.base_depth + j);
                    let _ = push_vslot(st, VSlot { kind: VK_TEMP, reg: h, .. });
                }
                st.last_dst_ir = -1;
                st.last_cmp_ir = -1;
                st.last_tee_ir = -1;
                st.last_fadd_ir = -1;
            }
        } else if op == OP_END {
            guard st.ctrl_len > 0 else { return WasmError.ValidationFailed; }
            let closed = st.ctrl[cur_idx];
            st.ctrl_len = cur_idx;
            if closed.kind == CTRL_KIND_IF && !closed.has_else {
                guard closed.params_arity == closed.results_arity else { return WasmError.ValidationFailed; }
            }

            let ra_i: i64 = closed.results_arity;
            if closed.kind == CTRL_KIND_FUNC {
                guard ip == code.len else { return WasmError.ValidationFailed; }
                let fuel = ir_fuel_byte(st.block_ops);
                if closed.has_fixups {
                    if !closed.unreachable && ra_i > 0 {
                        guard materialize_range_to_base(mod, st, 0, ra_i) else {
                            return WasmError.ValidationFailed;
                        }
                    }
                    let end_pc = mod.ir.len as! u32;
                    patch_fixups(mod, st, 0, end_pc);
                    st.vstack_len = 0;
                    for j in ra_i {
                        let _ = push_vslot(st, VSlot { kind: VK_TEMP, reg: home_slot(st, j), .. });
                    }
                    guard emit_return_epilogue(mod, st, ra_i, fuel) else {
                        return WasmError.ValidationFailed;
                    }
                } else if !closed.unreachable {
                    guard emit_return_epilogue(mod, st, ra_i, fuel) else {
                        return WasmError.ValidationFailed;
                    }
                } else {
                    let _ = emit_ir(mod, st, IrInstr { op: IrOp.TrapUnreach, .. });
                }
                break;
            }

            let parent_unreach = st.ctrl[cur_idx - 1].unreachable;
            if !parent_unreach {
                if !closed.unreachable && ra_i > 0 {
                    guard materialize_range_to_base(mod, st, closed.base_depth, ra_i) else {
                        return WasmError.ValidationFailed;
                    }
                }
                let end_pc = mod.ir.len as! u32;
                if closed.kind == CTRL_KIND_IF && !closed.has_else && closed.if_br_idx >= 0 {
                    mod.ir[closed.if_br_idx].imm = end_pc;
                }
                patch_fixups(mod, st, cur_idx, end_pc);
                st.vstack_len = closed.base_depth;
                for j in ra_i {
                    let h = home_slot(st, closed.base_depth + j);
                    touch_reg(st, h);
                    let _ = push_vslot(st, VSlot { kind: VK_TEMP, reg: h, .. });
                }
                st.last_dst_ir = -1;
                st.last_cmp_ir = -1;
                st.last_tee_ir = -1;
                st.last_fadd_ir = -1;
            }
        } else {
            let err = compile_non_ctrl_op(mod, st, code, ip, op, local_v128[..], unreach);
            guard err == WasmError.Ok else { return err; }
        }
    }

    guard st.ctrl_len == 0 && ip == code.len && !st.slot_overflow && st.max_reg <= MAX_FRAME_SLOTS else {
        return WasmError.ValidationFailed;
    }
    let ir_end = mod.ir.len as! u32;
    mod.funcs[fn_idx].ir_start = ir_start;
    mod.funcs[fn_idx].ir_len = ir_end - ir_start;
    mod.funcs[fn_idx].frame_slots = max(st.max_reg, 1) as! u16;
    mod.funcs[fn_idx].param_count = ft.param_len;
    mod.funcs[fn_idx].non_param_locals = fn_body.total_locals as! u16;
    mod.funcs[fn_idx].result_count = ft.result_len;
    mod.funcs[fn_idx].entry_fuel = max(min(st.block_ops, 255), 1) as! u16;
    mod.funcs[fn_idx].has_ref_locals = has_ref;
    return WasmError.Ok;
}

// Validates module resource limits, section consistency, and compiles every function body to IR.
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

    if mod.ir.len > 0 { mod.ir.clear(); }
    if mod.const64.len > 0 { mod.const64.clear(); }
    if mod.br_tables.len > 0 { mod.br_tables.clear(); }
    if mod.br_targets.len > 0 { mod.br_targets.clear(); }
    mod.uses_v128 = false;

    for f_idx in mod.funcs.len {
        let err = validate_function(mod, f_idx);
        guard err == WasmError.Ok else { return err; }
    }
    if mod.const64.len > 0 && mod.const64.len < 256 {
        while mod.const64.len < 256 {
            mod.const64.push(0);
        }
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
