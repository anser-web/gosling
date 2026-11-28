// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Register-Machine IR builder state, strictly-typed virtual operand stack, and materialization helpers.
// Enforces W3C WebAssembly Core Specification Section 3 (Validation) including polymorphic stacks.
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
    kind:    u8      = VK_TEMP,
    vt:      ValType = ValType.I32,
    poly:    bool    = false,
    reg:     u8      = 0,
    bits:    u64     = 0,
    bits_hi: u64     = 0,
}

struct CompCtrl {
    kind:           u8      = CTRL_KIND_FUNC,
    start_pc:       u32     = 0,
    if_br_idx:      i64     = -1,
    base_depth:     i64     = 0,
    param_start:    u32     = 0,
    params_arity:   u32     = 0,
    res_start:      u32     = 0,
    results_arity:  u32     = 0,
    single_res:     ValType = ValType.EmptyBlock,
    has_single_res: bool    = false,
    has_else:       bool    = false,
    unreachable:    bool    = false,
    fixup_head:     i32     = -1,
}

struct JumpFixup {
    ir_idx:   u32  = 0,
    next:     i32  = -1,
    in_table: bool = false,
}

root struct CompState {
    num_locals:        i64            = 0,
    max_reg:           i64            = 0,
    total_funcs:       u32            = 0,
    fn_param_start:    u32            = 0,
    fn_param_len:      u16            = 0,
    fn_local_start:    u32            = 0,
    fn_local_decl_len: u32            = 0,
    local_fast_len:    i64            = 0,
    last_dst_ir:       i64            = -1,
    last_cmp_ir:       i64            = -1,
    last_tee_ir:       i64            = -1,
    last_fadd_ir:      i64            = -1,
    block_ops:         u32            = 0,
    slot_overflow:     bool           = false,
    ext_locals:        bool           = false,
    vstack_len:        i64            = 0,
    ctrl_len:          i64            = 0,
    local_fast:        ValType[64]    = default<ValType[64]>(),
    vstack:            VSlot[>..]     = [],
    ctrl:              CompCtrl[>..]  = [],
    fixups:            JumpFixup[>..] = [],
}

fn reset_comp_state(
    st:                CompState&,
    num_locals:        i64,
    max_reg:           i64,
    total_funcs:       u32,
    fn_param_start:    u32,
    fn_param_len:      u16,
    fn_local_start:    u32,
    fn_local_decl_len: u32,
    ext_locals:        bool,
) {
    st.num_locals = num_locals;
    st.max_reg = max_reg;
    st.total_funcs = total_funcs;
    st.fn_param_start = fn_param_start;
    st.fn_param_len = fn_param_len;
    st.fn_local_start = fn_local_start;
    st.fn_local_decl_len = fn_local_decl_len;
    st.local_fast_len = 0;
    st.last_dst_ir = -1;
    st.last_cmp_ir = -1;
    st.last_tee_ir = -1;
    st.last_fadd_ir = -1;
    st.block_ops = 0;
    st.slot_overflow = false;
    st.ext_locals = ext_locals;
    st.vstack_len = 0;
    st.ctrl_len = 0;
    if st.fixups.len > 0 { st.fixups.clear(); }
}

// Resolves local `li`'s `ValType` in O(1) via inline 64-slot cache, falling back to `local_decls`.
fn lookup_local_type(mod: const Module&, st: const CompState&, li: i64) -> ValType, bool {
    guard li >= 0 && li < st.num_locals else { return ValType.EmptyBlock, false; }
    if li < st.local_fast_len {
        return st.local_fast[li], true;
    }
    let p_len: i64 = st.fn_param_len;
    if li < p_len {
        let idx = st.fn_param_start + li;
        guard idx < mod.type_vals.len else { return ValType.EmptyBlock, false; }
        return mod.type_vals[idx], true;
    }
    var rem = li - p_len;
    let ld_start: i64 = st.fn_local_start;
    let ld_len:   i64 = st.fn_local_decl_len;
    guard ld_start >= 0 && ld_len >= 0 && ld_start <= mod.local_decls.len - ld_len else {
        return ValType.EmptyBlock, false;
    }
    let decls = mod.local_decls[ld_start..ld_start + ld_len];
    for g in ld_len {
        let cnt: i64 = decls[g].count;
        if rem < cnt { return decls[g].val_type, true; }
        rem -= cnt;
    }
    return ValType.EmptyBlock, false;
}

fn push_ctrl(st: CompState&, cf: CompCtrl) {
    if st.ctrl_len < st.ctrl.len {
        st.ctrl[st.ctrl_len] = cf;
    } else {
        st.ctrl.push(cf);
    }
    st.ctrl_len += 1;
}

// Parses a Wasm blocktype (0x40 empty, single ValType, or non-negative type index s33)
// into `out_ctrl`'s param/result signature fields and advances `ip`.
fn parse_block_ctrl(mod: const Module&, code: const u8[:], ip: i64&, out_ctrl: CompCtrl&) -> bool {
    guard ip < code.len else { return false; }
    let b = code[ip];
    if b == 0x40 {
        ip += 1;
        out_ctrl.params_arity = 0;
        out_ctrl.results_arity = 0;
        out_ctrl.has_single_res = false;
        return true;
    }
    let vt, ok_vt = parse_val_type(b);
    if ok_vt && vt != ValType.EmptyBlock {
        ip += 1;
        out_ctrl.params_arity = 0;
        out_ctrl.results_arity = 1;
        out_ctrl.single_res = vt;
        out_ctrl.has_single_res = true;
        return true;
    }
    let type_idx, ok_t = decode_i32_leb(code, ip);
    guard ok_t && type_idx >= 0 && type_idx < mod.types.len else { return false; }
    let ft = mod.types[type_idx as i64];
    out_ctrl.param_start = ft.param_start;
    out_ctrl.params_arity = ft.param_len;
    out_ctrl.res_start = ft.result_start;
    out_ctrl.results_arity = ft.result_len;
    out_ctrl.has_single_res = false;
    return true;
}

fn ctrl_param_vt(mod: const Module&, cf: const CompCtrl&, j: i64) -> ValType {
    let idx = cf.param_start + j;
    guard idx >= 0 && idx < mod.type_vals.len else { return ValType.EmptyBlock; }
    return mod.type_vals[idx];
}

fn ctrl_result_vt(mod: const Module&, cf: const CompCtrl&, j: i64) -> ValType {
    if cf.has_single_res { return cf.single_res; }
    let idx = cf.res_start + j;
    guard idx >= 0 && idx < mod.type_vals.len else { return ValType.EmptyBlock; }
    return mod.type_vals[idx];
}

fn ctrl_branch_arity(cf: const CompCtrl&) -> i64 {
    return if cf.kind == CTRL_KIND_LOOP { cf.params_arity } else { cf.results_arity };
}

fn ctrl_branch_vt(mod: const Module&, cf: const CompCtrl&, j: i64) -> ValType {
    if cf.kind == CTRL_KIND_LOOP { return ctrl_param_vt(mod, cf, j); }
    return ctrl_result_vt(mod, cf, j);
}

inline fn cur_unreach(st: const CompState&) -> bool {
    guard st.ctrl_len > 0 else { return false; }
    return st.ctrl[st.ctrl_len - 1].unreachable;
}

inline fn cur_base_depth(st: const CompState&) -> i64 {
    guard st.ctrl_len > 0 else { return 0; }
    return st.ctrl[st.ctrl_len - 1].base_depth;
}

// Marks the current control frame unreachable and resets the virtual stack to its `base_depth`
// so subsequent dead instructions validate against a polymorphic stack bottom (W3C Section 3.3.10).
fn mark_unreachable(st: CompState&) {
    guard st.ctrl_len > 0 else { return; }
    let idx = st.ctrl_len - 1;
    st.ctrl[idx].unreachable = true;
    st.vstack_len = st.ctrl[idx].base_depth;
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
    let s = if st.ext_locals { depth } else { st.num_locals + depth };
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

inline fn is_last_ir(idx: i64, ir_len: i64) -> bool {
    return idx >= 0 && idx == ir_len - 1;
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
    if cur_unreach(st) { return -1; }
    let idx = mod.ir.len;
    mod.ir.push(ins);
    clear_peephole(st);
    return idx;
}

inline fn emit_dst_ir(mod: Module&, st: CompState&, ins: IrInstr, is_cmp: bool = false) -> i64 {
    if cur_unreach(st) { return -1; }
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
    if st.vstack_len < st.vstack.len {
        st.vstack[st.vstack_len] = slot;
    } else {
        st.vstack.push(slot);
    }
    st.vstack_len += 1;
    return true;
}

// Pops any operand from the current control frame, honoring polymorphic unreachable bottoms.
fn pop_any(st: CompState&) -> VSlot, bool {
    let base = cur_base_depth(st);
    if st.vstack_len > base {
        st.vstack_len -= 1;
        return st.vstack[st.vstack_len], true;
    }
    if cur_unreach(st) {
        return VSlot { kind: VK_TEMP, vt: ValType.EmptyBlock, poly: true, .. }, true;
    }
    return VSlot { .. }, false;
}

// Pops an operand and verifies it matches `expected` (W3C Section 3.3 type checking).
fn pop_typed(st: CompState&, expected: ValType) -> VSlot, bool {
    let v, ok = pop_any(st);
    guard ok else { return VSlot { .. }, false; }
    if v.poly { return VSlot { kind: v.kind, vt: expected, poly: true, reg: v.reg, .. }, true; }
    guard v.vt == expected else { return VSlot { .. }, false; }
    return v, true;
}

fn pop2_typed(st: CompState&, t1: ValType, t2: ValType) -> VSlot, VSlot, bool {
    let b, ok2 = pop_typed(st, t2);
    let a, ok1 = pop_typed(st, t1);
    return a, b, ok1 && ok2;
}

fn emit_push(
    mod:    Module&,
    st:     CompState&,
    ins:    IrInstr,
    vt:     ValType,
    is_cmp: bool = false,
) -> WasmError {
    let _ = emit_dst_ir(mod, st, ins, is_cmp);
    guard push_vslot(st, VSlot { kind: VK_TEMP, vt: vt, reg: ins.r0, .. }) else {
        return WasmError.ValidationFailed;
    }
    return WasmError.Ok;
}

fn finish_fused(mod: Module&, st: CompState&, ins: IrInstr, vt: ValType) -> WasmError {
    guard st.last_dst_ir >= 0 && st.last_dst_ir < mod.ir.len else { return WasmError.ValidationFailed; }
    mod.ir[st.last_dst_ir] = ins;
    touch_reg(st, ins.r0);
    st.last_cmp_ir = -1;
    st.last_tee_ir = -1;
    st.last_fadd_ir = -1;
    guard push_vslot(st, VSlot { kind: VK_TEMP, vt: vt, reg: ins.r0, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn emit_move_to(mod: Module&, st: CompState&, dst: u8, v: VSlot) {
    if cur_unreach(st) { return; }
    touch_reg(st, dst);
    if (v.kind == VK_TEMP || v.kind == VK_LOCAL) && v.reg == dst { return; }
    if v.kind == VK_TEMP || v.kind == VK_LOCAL {
        let mov_op = if v.vt == ValType.V128 { IrOp.MovV128 } else { IrOp.Mov };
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
    if cur_unreach(st) { return 0; }
    if v.kind == VK_LOCAL || v.kind == VK_TEMP { return v.reg; }
    let slot = home_slot(st, depth);
    emit_move_to(mod, st, slot, v);
    return slot;
}

fn emit_unary_op(
    mod:    Module&,
    st:     CompState&,
    op:     IrOp,
    in_vt:  ValType,
    out_vt: ValType,
    imm:    u32  = 0,
    is_cmp: bool = false,
) -> WasmError {
    let a, ok = pop_typed(st, in_vt);
    guard ok else { return WasmError.TypeValidationFailed; }
    let depth = st.vstack_len;
    let r_a = ensure_in_reg(mod, st, a, depth);
    let dst = if cur_unreach(st) { 0 } else { home_slot(st, depth) };
    return emit_push(mod, st, IrInstr { op: op, r0: dst, r1: r_a, imm: imm, .. }, out_vt, is_cmp);
}

fn emit_binary_op(
    mod:    Module&,
    st:     CompState&,
    op:     IrOp,
    in1_vt: ValType,
    in2_vt: ValType,
    out_vt: ValType,
    imm:    u32  = 0,
    is_cmp: bool = false,
) -> WasmError {
    let a, b, ok = pop2_typed(st, in1_vt, in2_vt);
    guard ok else { return WasmError.TypeValidationFailed; }
    let depth = st.vstack_len;
    let r_a = ensure_in_reg(mod, st, a, depth);
    let r_b = ensure_in_reg(mod, st, b, depth + 1);
    let dst = if cur_unreach(st) { 0 } else { home_slot(st, depth) };
    return emit_push(mod, st, IrInstr { op: op, r0: dst, r1: r_a, r2: r_b, imm: imm }, out_vt, is_cmp);
}

fn emit_bulk3(mod: Module&, st: CompState&, imm: u32, t1: ValType = ValType.I32, t2: ValType = ValType.I32) -> WasmError {
    let cnt_v, ok1 = pop_typed(st, ValType.I32);
    let src_v, ok2 = pop_typed(st, t2);
    let dst_v, ok3 = pop_typed(st, t1);
    guard ok1 && ok2 && ok3 else { return WasmError.TypeValidationFailed; }
    if !cur_unreach(st) {
        let base_d = st.vstack_len;
        let r_dst = ensure_in_reg(mod, st, dst_v, base_d);
        let r_src = ensure_in_reg(mod, st, src_v, base_d + 1);
        let r_cnt = ensure_in_reg(mod, st, cnt_v, base_d + 2);
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.BulkOp, r0: r_dst, r1: r_src, r2: r_cnt, imm: imm });
    }
    return WasmError.Ok;
}

// Validates that the top `arity` values on the stack match `cf`'s branch/result signature.
// When `require_exact_height` is true (at `else` / `end` of a reachable frame), also rejects leftover values.
fn validate_ctrl_types(
    mod:                  const Module&,
    st:                   CompState&,
    cf:                   const CompCtrl&,
    is_branch:            bool,
    require_exact_height: bool,
) -> bool {
    let arity = if is_branch { ctrl_branch_arity(cf) } else { cf.results_arity as i64 };
    let unreach = cur_unreach(st);
    let base = cur_base_depth(st);
    if !unreach {
        if require_exact_height {
            guard st.vstack_len == base + arity else { return false; }
        } else {
            guard st.vstack_len >= base + arity else { return false; }
        }
        let start = st.vstack_len - arity;
        for j in arity {
            let expected = if is_branch { ctrl_branch_vt(mod, cf, j) } else { ctrl_result_vt(mod, cf, j) };
            let v = st.vstack[start + j];
            if !v.poly && v.vt != expected { return false; }
        }
        return true;
    }
    // Unreachable frame: pop from top down to polymorphic bottom, checking any concrete values present.
    let saved_len = st.vstack_len;
    var j = arity - 1;
    while j >= 0 {
        let expected = if is_branch { ctrl_branch_vt(mod, cf, j) } else { ctrl_result_vt(mod, cf, j) };
        let _, ok = pop_typed(st, expected);
        guard ok else {
            st.vstack_len = saved_len;
            return false;
        }
        j -= 1;
    }
    if require_exact_height && st.vstack_len != base {
        st.vstack_len = saved_len;
        return false;
    }
    st.vstack_len = saved_len;
    return true;
}

// Materializes any deferred `VK_LOCAL(local_idx)` sitting in `vstack[0..limit]` so mutating
// `local_idx` cannot clobber pending stack operands. Returns true if any move was emitted.
fn preserve_local(mod: Module&, st: CompState&, local_idx: u8, limit: i64) -> bool {
    var moved = false;
    for i in limit {
        if st.vstack[i].kind == VK_LOCAL && st.vstack[i].reg == local_idx {
            let dst = home_slot(st, i);
            emit_move_to(mod, st, dst, st.vstack[i]);
            st.vstack[i] = VSlot { kind: VK_TEMP, vt: st.vstack[i].vt, reg: dst, .. };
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
            st.vstack[i] = VSlot { kind: VK_TEMP, vt: st.vstack[i].vt, reg: dst, .. };
            moved = true;
        }
    }
    return moved;
}

// Materializes top `count` entries of `vstack` into `home_slot(target_base + 0..count-1)`.
fn materialize_range_to_base(mod: Module&, st: CompState&, target_base: i64, count: i64) -> bool {
    if cur_unreach(st) { return true; }
    guard count >= 0 && st.vstack_len >= count else { return false; }
    let src_start = st.vstack_len - count;
    if src_start == target_base {
        for j in count {
            let dst = home_slot(st, target_base + j);
            let v = st.vstack[src_start + j];
            if !(v.kind == VK_TEMP && v.reg == dst) {
                emit_move_to(mod, st, dst, v);
                st.vstack[src_start + j] = VSlot { kind: VK_TEMP, vt: v.vt, reg: dst, .. };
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

// Appends a forward branch fixup onto `ctrl_idx`'s intrusive list in O(1).
fn add_fixup(st: CompState&, ir_idx: i64, ctrl_idx: i64, in_table: bool = false) -> bool {
    guard ctrl_idx >= 0 && ctrl_idx < st.ctrl_len else { return false; }
    let idx = st.fixups.len as! i32;
    let prev = st.ctrl[ctrl_idx].fixup_head;
    st.fixups.push(JumpFixup { ir_idx: ir_idx as! u32, next: prev, in_table: in_table });
    st.ctrl[ctrl_idx].fixup_head = idx;
    return true;
}

// Patches only the fixups targeting `ctrl_idx` in O(fixups_for_block), avoiding O(B * F) scans.
fn patch_fixups(mod: Module&, st: CompState&, ctrl_idx: i64, target_pc: u32) {
    guard ctrl_idx >= 0 && ctrl_idx < st.ctrl.len else { return; }
    var cur = st.ctrl[ctrl_idx].fixup_head;
    st.ctrl[ctrl_idx].fixup_head = -1;
    while cur >= 0 && cur < st.fixups.len {
        let f = st.fixups[cur];
        if f.in_table {
            mod.br_targets[f.ir_idx] = target_pc;
        } else {
            mod.ir[f.ir_idx].imm = target_pc;
        }
        cur = f.next;
    }
}

fn emit_return_epilogue(mod: Module&, st: CompState&, res_count: i64, fuel: u8) -> bool {
    if cur_unreach(st) { return true; }
    guard st.vstack_len >= res_count else { return false; }
    if res_count == 0 {
        let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret0, r2: fuel, .. });
        return true;
    }
    if res_count == 1 {
        let v = st.vstack[st.vstack_len - 1];
        if v.kind == VK_TEMP && v.vt != ValType.V128 && is_last_ir(st.last_dst_ir, mod.ir.len)
            && mod.ir[st.last_dst_ir].op == IrOp.I32Add && mod.ir[st.last_dst_ir].r0 == v.reg
        {
            let prev = mod.ir[st.last_dst_ir];
            mod.ir[st.last_dst_ir] = IrInstr { op: IrOp.RetI32Add, r0: prev.r1, r1: prev.r2, r2: fuel, .. };
            clear_peephole(st);
            return true;
        }
        if (v.kind == VK_LOCAL || v.kind == VK_TEMP) && v.vt != ValType.V128 {
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret1, r1: v.reg, r2: fuel, .. });
        } else if v.vt != ValType.V128 {
            emit_move_to(mod, st, 0, v);
            let _ = emit_ir(mod, st, IrInstr { op: IrOp.Ret1, r1: 0, r2: fuel, .. });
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
    if !cur_unreach(st) { st.vstack_len = arg_start; }
    let rs_i:  i64 = ft.result_start;
    let r_cnt: i64 = ft.result_len;
    guard rs_i >= 0 && r_cnt >= 0 && rs_i <= mod.type_vals.len - r_cnt else { return WasmError.ValidationFailed; }
    let rvals = mod.type_vals[rs_i..rs_i + r_cnt];
    for j in r_cnt {
        let r_slot = if cur_unreach(st) { 0 } else { call_base + (j as! u8) };
        if !cur_unreach(st) { touch_reg(st, r_slot); }
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: rvals[j], reg: r_slot, .. }) else {
            return WasmError.ValidationFailed;
        }
    }
    return WasmError.Ok;
}
