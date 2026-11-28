// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Register-Machine IR builder state, virtual operand stack, and materialization helpers.
// Shared across bytecode validation and instruction lowering passes.
namespace gosling;

import std;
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
    guard ok_t && type_idx >= 0 && type_idx < mod.types.len else { return 0, 0, false; }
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
    return min(max(ops, 1), 255) as! u8;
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
    let end: i64 = (reg as i64) + 1;
    if end > st.max_reg { st.max_reg = end; }
}

inline fn clear_peephole(st: CompState&) {
    st.last_dst_ir = -1;
    st.last_cmp_ir = -1;
    st.last_tee_ir = -1;
    st.last_fadd_ir = -1;
}

fn add_const64(mod: Module&, val: u64) -> u32 {
    let n = mod.const64.len;
    let start = if n > 16 { n - 16 } else { 0 };
    for i in start..n {
        if mod.const64[i] == val { return i as! u32; }
    }
    mod.const64.push(val);
    return n as! u32;
}

inline fn emit_ir(mod: Module&, st: CompState&, ins: IrInstr) -> i64 {
    let idx = mod.ir.len;
    mod.ir.push(ins);
    clear_peephole(st);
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
    st.vstack_len -= 1;
    return st.vstack[st.vstack_len], true;
}

fn pop2(st: CompState&) -> VSlot, VSlot, bool {
    let b, ok2 = pop_vslot(st);
    let a, ok1 = pop_vslot(st);
    return a, b, ok1 && ok2;
}

fn emit_push(
    mod:     Module&,
    st:      CompState&,
    ins:     IrInstr,
    is_cmp:  bool = false,
    is_v128: bool = false,
) -> WasmError {
    let _ = emit_dst_ir(mod, st, ins, is_cmp);
    guard push_vslot(st, VSlot { kind: VK_TEMP, is_v128: is_v128, reg: ins.r0, .. }) else {
        return WasmError.ValidationFailed;
    }
    return WasmError.Ok;
}

fn finish_fused(mod: Module&, st: CompState&, ins: IrInstr) -> WasmError {
    guard st.last_dst_ir >= 0 && st.last_dst_ir < mod.ir.len else { return WasmError.ValidationFailed; }
    mod.ir[st.last_dst_ir] = ins;
    touch_reg(st, ins.r0);
    st.last_cmp_ir = -1;
    st.last_tee_ir = -1;
    st.last_fadd_ir = -1;
    guard push_vslot(st, VSlot { kind: VK_TEMP, reg: ins.r0, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn emit_move_to(mod: Module&, st: CompState&, dst: u8, v: VSlot) {
    touch_reg(st, dst);
    if (v.kind == VK_TEMP || v.kind == VK_LOCAL) && v.reg == dst { return; }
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
    if v.kind == VK_LOCAL || v.kind == VK_TEMP { return v.reg; }
    let slot = home_slot(st, depth);
    emit_move_to(mod, st, slot, v);
    return slot;
}

fn emit_unary_op(
    mod:     Module&,
    st:      CompState&,
    op:      IrOp,
    imm:     u32  = 0,
    is_cmp:  bool = false,
    is_v128: bool = false,
) -> WasmError {
    let a, ok = pop_vslot(st);
    guard ok else { return WasmError.ValidationFailed; }
    let depth = st.vstack_len;
    let r_a = ensure_in_reg(mod, st, a, depth);
    let dst = home_slot(st, depth);
    return emit_push(mod, st, IrInstr { op: op, r0: dst, r1: r_a, imm: imm, .. }, is_cmp, is_v128);
}

fn emit_binary_op(
    mod:     Module&,
    st:      CompState&,
    op:      IrOp,
    imm:     u32  = 0,
    is_cmp:  bool = false,
    is_v128: bool = false,
) -> WasmError {
    let a, b, ok = pop2(st);
    guard ok else { return WasmError.ValidationFailed; }
    let depth = st.vstack_len;
    let r_a = ensure_in_reg(mod, st, a, depth);
    let r_b = ensure_in_reg(mod, st, b, depth + 1);
    let dst = home_slot(st, depth);
    return emit_push(mod, st, IrInstr { op: op, r0: dst, r1: r_a, r2: r_b, imm: imm }, is_cmp, is_v128);
}

fn emit_bulk3(mod: Module&, st: CompState&, imm: u32) -> WasmError {
    let cnt_v, ok1 = pop_vslot(st);
    let src_v, ok2 = pop_vslot(st);
    let dst_v, ok3 = pop_vslot(st);
    guard ok1 && ok2 && ok3 else { return WasmError.ValidationFailed; }
    let base_d = st.vstack_len;
    let r_dst = ensure_in_reg(mod, st, dst_v, base_d);
    let r_src = ensure_in_reg(mod, st, src_v, base_d + 1);
    let r_cnt = ensure_in_reg(mod, st, cnt_v, base_d + 2);
    let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, r0: r_dst, r1: r_src, r2: r_cnt, imm: imm });
    return WasmError.Ok;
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
    for k in count {
        let j = if target_base < src_start { k } else { count - 1 - k };
        let dst = home_slot(st, target_base + j);
        emit_move_to(mod, st, dst, st.vstack[src_start + j]);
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
        let v = st.vstack[st.vstack_len - 1];
        if v.kind == VK_TEMP && !v.is_v128 && st.last_dst_ir == mod.ir.len - 1
            && mod.ir[st.last_dst_ir].op == IrOp.I32Add && mod.ir[st.last_dst_ir].r0 == v.reg
        {
            let prev = mod.ir[st.last_dst_ir];
            mod.ir[st.last_dst_ir] = IrInstr { op: IrOp.RetI32Add, r0: prev.r1, r1: prev.r2, r2: fuel, .. };
            clear_peephole(st);
            return true;
        }
        if (v.kind == VK_LOCAL || v.kind == VK_TEMP) && !v.is_v128 {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret1, r1: v.reg, r2: fuel, .. });
        } else {
            emit_move_to(mod, st, 0, v);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret0, r2: fuel, .. });
        }
        return true;
    }
    guard res_count <= 255 else { return false; }
    let src_start = st.vstack_len - res_count;
    for j in res_count {
        emit_move_to(mod, st, home_slot(st, src_start + j), st.vstack[src_start + j]);
    }
    let _ = emit_ir(mod, st, IrInstr { op: IrOp.RetN, r0: res_count as! u8, r1: home_slot(st, src_start), r2: fuel, .. });
    return true;
}

fn push_call_results(mod: const Module&, st: CompState&, ft: FuncType, call_base: u8, arg_start: i64) -> WasmError {
    st.vstack_len = arg_start;
    let rs_i:  i64 = ft.result_start;
    let r_cnt: i64 = ft.result_len;
    guard rs_i >= 0 && r_cnt >= 0 && rs_i <= mod.type_vals.len - r_cnt else { return WasmError.ValidationFailed; }
    let rvals = mod.type_vals[rs_i..rs_i + r_cnt];
    for j in r_cnt {
        let r_slot = call_base + (j as! u8);
        touch_reg(st, r_slot);
        guard push_vslot(st, VSlot { kind: VK_TEMP, is_v128: rvals[j] == ValType.V128, reg: r_slot, .. }) else {
            return WasmError.ValidationFailed;
        }
    }
    return WasmError.Ok;
}
