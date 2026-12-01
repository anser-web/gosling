// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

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
    kind: u8      = VK_TEMP,
    vt:   ValType = ValType.I32,
    rq:   u32     = 0,
    poly: bool    = false,
    reg:  u8      = 0,
    bits: u64     = 0,
}

struct CompCtrl {
    kind:              u8      = CTRL_KIND_FUNC,
    single_res:        ValType = ValType.EmptyBlock,
    single_res_rq:     u32     = 0,
    has_single_res:    bool    = false,
    has_else:          bool    = false,
    unreachable:       bool    = false,
    dead:              bool    = false,
    start_pc:          u32     = 0,
    if_br_idx:         i32     = -1,
    base_depth:        i32     = 0,
    param_start:       u32     = 0,
    params_arity:      u32     = 0,
    res_start:         u32     = 0,
    results_arity:     u32     = 0,
    ir_fixup_head:     i32     = -1,
    tbl_fixup_head:    i32     = -1,
    catch_fixup_head:  i32     = -1,
    handler_start:     u32     = 0,
    handler_end:       u32     = 0,
    saved_local_init:  u64[4]  = [0, 0, 0, 0],
    ext_init_log_mark: u32     = 0,
}

struct CompState {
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
    for_linking:       bool           = false,
    local_fast:        ValType[64]    = default<ValType[64]>(),
    local_fast_rq:     u32[64]        = default<u32[64]>(),
    local_init:        u64[4]         = [0, 0, 0, 0],
    ext_init:          u64[60]        = default<u64[60]>(),
    ext_init_undo:     u16[..3840]    = [],
    vstack:            VSlot[..256]   = [],
    ctrl:              CompCtrl[>..<] = [],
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
    st.local_init = [0, 0, 0, 0];
    if st.ext_init_undo.len > 0 { st.ext_init_undo.clear(); }
    if num_locals > 256 { st.ext_init = default<u64[60]>(); }
    st.vstack.clear();
    if st.ctrl.len > 0 { st.ctrl.clear(); }
}

checkfree inline fn local_is_init(st: const CompState&, li: i64, rq: u32 = 0) -> bool {
    guard li >= 0 else { return false; }
    if li < 256 {
        let w = li >> 6;
        guard w >= 0 && w < st.local_init.len else { return false; }
        return (st.local_init[w] & ((1 as u64) << ((li & 63) as! u64))) != 0;
    }
    if li < 4096 {
        let ei = li - 256;
        let ew = ei >> 6;
        guard ew >= 0 && ew < st.ext_init.len else { return false; }
        return (st.ext_init[ew] & ((1 as u64) << ((ei & 63) as! u64))) != 0;
    }
    return (rq & REFQ_NON_NULL) == 0;
}

checkfree inline fn local_mark_init(st: CompState&, li: i64, record_undo: bool = true) {
    guard li >= 0 else { return; }
    if li < 256 {
        let w = li >> 6;
        guard w >= 0 && w < st.local_init.len else { return; }
        st.local_init[w] |= (1 as u64) << ((li & 63) as! u64);
        return;
    }
    if li < 4096 {
        let ei = li - 256;
        let ew = ei >> 6;
        guard ew >= 0 && ew < st.ext_init.len else { return; }
        let mask = (1 as u64) << ((ei & 63) as! u64);
        if (st.ext_init[ew] & mask) == 0 {
            if record_undo {
                guard st.ext_init_undo.len < st.ext_init_undo.cap else { return; }
                st.ext_init_undo.push(li as! u16);
            }
            st.ext_init[ew] |= mask;
        }
    }
}

checkfree fn restore_local_init(st: CompState&, cf: const CompCtrl&) {
    st.local_init = cf.saved_local_init;
    let mark: i64 = cf.ext_init_log_mark;
    while st.ext_init_undo.len > mark && st.ext_init_undo.len > 0 {
        let top_i = st.ext_init_undo.len - 1;
        let li: i64 = st.ext_init_undo[top_i];
        st.ext_init_undo.pop();
        if li >= 256 && li < 4096 {
            let ei = li - 256;
            let ew = ei >> 6;
            if ew >= 0 && ew < st.ext_init.len {
                st.ext_init[ew] &= ~((1 as u64) << ((ei & 63) as! u64));
            }
        }
    }
}

// Resolves local `li`'s `(ValType, RefQual)` in O(1) via inline 64-slot cache, falling back to `local_decls`.
checkfree fn lookup_local_type(
    type_vals:   const ValType[:],
    type_quals:  const u32[:],
    local_decls: const LocalDecl[:],
    st:          const CompState&,
    li:          i64,
) -> ValType, u32, bool {
    guard li >= 0 && li < st.num_locals else { return ValType.EmptyBlock, 0, false; }
    if li < st.local_fast_len && li < st.local_fast.len && li < st.local_fast_rq.len {
        return st.local_fast[li], st.local_fast_rq[li], true;
    }
    let p_len: i64 = st.fn_param_len;
    if li < p_len {
        let idx = st.fn_param_start + li;
        guard idx >= 0 && idx < type_vals.len else { return ValType.EmptyBlock, 0, false; }
        let rq = if idx < type_quals.len { type_quals[idx] } else { 0 };
        return type_vals[idx], rq, true;
    }
    var rem = li - p_len;
    let ld_start: i64 = st.fn_local_start;
    let ld_end = ld_start + st.fn_local_decl_len;
    guard ld_start >= 0 && ld_start <= ld_end && ld_end <= local_decls.len else {
        return ValType.EmptyBlock, 0, false;
    }
    for &decl in local_decls[ld_start..ld_end] {
        let cnt: i64 = decl.count;
        if rem < cnt { return decl.val_type, decl.ref_qual, true; }
        rem -= cnt;
    }
    return ValType.EmptyBlock, 0, false;
}

// Parses a Wasm blocktype (0x40 empty, single ValType, or non-negative type index s33)
// into `out_ctrl`'s param/result signature fields and advances `ip`.
fn parse_block_ctrl(mod: const Module&, code: const u8[:], ip: i64&, out_ctrl: CompCtrl&) -> bool {
    let p = ip;
    guard p >= 0 && p < code.len else { return false; }
    let b = code[p];
    if b == 0x40 {
        ip = p + 1;
        out_ctrl.params_arity = 0;
        out_ctrl.results_arity = 0;
        out_ctrl.has_single_res = false;
        return true;
    }
    if b == 0x63 || b == 0x64 {
        let vt, rq, ok_vt = decode_val_type_ext(code, ip, mod.types.len);
        guard ok_vt else { return false; }
        out_ctrl.params_arity = 0;
        out_ctrl.results_arity = 1;
        out_ctrl.single_res = vt;
        out_ctrl.single_res_rq = rq;
        out_ctrl.has_single_res = true;
        return true;
    }
    let vt, ok_vt = parse_val_type(b);
    if ok_vt && vt != ValType.EmptyBlock {
        ip = p + 1;
        out_ctrl.params_arity = 0;
        out_ctrl.results_arity = 1;
        out_ctrl.single_res = vt;
        out_ctrl.single_res_rq = 0;
        out_ctrl.has_single_res = true;
        return true;
    }
    let type_idx, ok_t = decode_i32_leb(code, ip);
    let ti: i64 = type_idx;
    guard ok_t && ti >= 0 && ti < mod.types.len else { return false; }
    let ft = mod.types[ti];
    out_ctrl.param_start = ft.param_start;
    out_ctrl.params_arity = ft.param_len;
    out_ctrl.res_start = ft.result_start;
    out_ctrl.results_arity = ft.result_len;
    out_ctrl.has_single_res = false;
    return true;
}

checkfree fn ctrl_param_vt(mod: const Module&, cf: const CompCtrl&, j: i64) -> ValType {
    let idx = cf.param_start + j;
    guard idx >= 0 && idx < mod.type_vals.len else { return ValType.EmptyBlock; }
    return mod.type_vals[idx];
}

checkfree fn ctrl_param_rq(mod: const Module&, cf: const CompCtrl&, j: i64) -> u32 {
    let idx = cf.param_start + j;
    guard idx >= 0 && idx < mod.type_quals.len else { return 0; }
    return mod.type_quals[idx];
}

checkfree fn ctrl_result_vt(mod: const Module&, cf: const CompCtrl&, j: i64) -> ValType {
    if cf.has_single_res { return cf.single_res; }
    let idx = cf.res_start + j;
    guard idx >= 0 && idx < mod.type_vals.len else { return ValType.EmptyBlock; }
    return mod.type_vals[idx];
}

checkfree fn ctrl_result_rq(mod: const Module&, cf: const CompCtrl&, j: i64) -> u32 {
    if cf.has_single_res { return cf.single_res_rq; }
    let idx = cf.res_start + j;
    guard idx >= 0 && idx < mod.type_quals.len else { return 0; }
    return mod.type_quals[idx];
}

checkfree inline fn ctrl_branch_arity(cf: const CompCtrl&) -> i64 {
    return if cf.kind == CTRL_KIND_LOOP { cf.params_arity } else { cf.results_arity };
}

checkfree fn ctrl_branch_vt(mod: const Module&, cf: const CompCtrl&, j: i64) -> ValType {
    if cf.kind == CTRL_KIND_LOOP { return ctrl_param_vt(mod, cf, j); }
    return ctrl_result_vt(mod, cf, j);
}

checkfree fn ctrl_branch_rq(mod: const Module&, cf: const CompCtrl&, j: i64) -> u32 {
    if cf.kind == CTRL_KIND_LOOP { return ctrl_param_rq(mod, cf, j); }
    return ctrl_result_rq(mod, cf, j);
}

checkfree inline fn cur_unreach(st: const CompState&) -> bool {
    guard st.ctrl.len > 0 else { return false; }
    return st.ctrl[st.ctrl.len - 1].unreachable;
}

checkfree inline fn cur_dead(st: const CompState&) -> bool {
    guard st.ctrl.len > 0 else { return false; }
    let cf = st.ctrl[st.ctrl.len - 1];
    return cf.dead || cf.unreachable;
}

checkfree inline fn cur_base_depth(st: const CompState&) -> i64 {
    guard st.ctrl.len > 0 else { return 0; }
    return st.ctrl[st.ctrl.len - 1].base_depth;
}

// Marks the current control frame unreachable and resets the virtual stack to its `base_depth`
// so subsequent dead instructions validate against a polymorphic stack bottom (W3C Section 3.3.10).
fn mark_unreachable(st: CompState&) {
    guard st.ctrl.len > 0 else { return; }
    let cf .= st.ctrl[st.ctrl.len - 1];
    cf.unreachable = true;
    let bd: i64 = cf.base_depth;
    if bd >= 0 && bd <= st.vstack.len {
        st.vstack.resize(bd);
    }
}

// Returns log2 of the natural alignment in bytes for a memory load/store opcode.
fn mem_natural_align_log2(op: u8) -> u32 {
    return match op {
        OP_I32_LOAD8_S, OP_I32_LOAD8_U, OP_I64_LOAD8_S, OP_I64_LOAD8_U, OP_I32_STORE8, OP_I64_STORE8 => 0,
        OP_I32_LOAD16_S, OP_I32_LOAD16_U, OP_I64_LOAD16_S, OP_I64_LOAD16_U, OP_I32_STORE16, OP_I64_STORE16 => 1,
        OP_I64_LOAD, OP_F64_LOAD, OP_I64_STORE, OP_F64_STORE => 3,
        _ => 2,
    };
}

// Decodes a Wasm 3.0 multi-memory / Memory64 memarg (`align_raw`, optional `mem_idx`, `offset64`).
fn decode_memarg(memories: const MemoryType[:], code: const u8[:], ip: i64&, max_align: u32) -> u32, u64, bool, bool {
    let align_raw, ok_a = decode_u32_leb(code, ip);
    guard ok_a && align_raw < 128 else { return 0, 0, false, false; }
    let has_mem_idx = (align_raw & 0x40) != 0;
    let align = align_raw & 0x3F;
    guard align <= max_align else { return 0, 0, false, false; }
    var mem_idx: u32 = 0;
    if has_mem_idx {
        let mi, ok_m = decode_u32_leb(code, ip);
        guard ok_m else { return 0, 0, false, false; }
        mem_idx = mi;
    }
    let mi_i: i64 = mem_idx;
    guard mi_i >= 0 && mi_i < memories.len else { return 0, 0, false, false; }
    let is_m64 = memories[mi_i].limits.is_mem64;
    if is_m64 {
        let off64, ok_o = decode_u64_leb(code, ip);
        guard ok_o else { return 0, 0, false, false; }
        return mem_idx, off64, true, true;
    }
    let offset, ok_o = decode_u32_leb(code, ip);
    guard ok_o else { return 0, 0, false, false; }
    return mem_idx, offset, false, true;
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

inline fn clear_peephole(st: CompState&) {
    st.last_dst_ir = -1;
    st.last_cmp_ir = -1;
    st.last_tee_ir = -1;
    st.last_fadd_ir = -1;
}

fn add_const64(const64: u64[>..]&, val: u64) -> u32 {
    let n = const64.len;
    let start = if n > 16 { n - 16 } else { 0 };
    for i in start..n {
        if const64[i] == val { return i as! u32; }
    }
    const64.push(val);
    return n as! u32;
}

inline fn emit_ir(ir: IrInstr[>..<]&, st: CompState&, ins: IrInstr) -> i64 {
    if cur_dead(st) { return -1; }
    let idx = ir.len;
    ir.push(ins);
    clear_peephole(st);
    return idx;
}

inline fn emit_dst_ir(ir: IrInstr[>..<]&, st: CompState&, ins: IrInstr, is_cmp: bool = false) -> i64 {
    if cur_dead(st) { return -1; }
    let idx = ir.len;
    ir.push(ins);
    touch_reg(st, ins.r0);
    st.last_dst_ir = idx;
    st.last_cmp_ir = if is_cmp { idx } else { -1 };
    if !is_cmp {
        st.last_tee_ir = -1;
        st.last_fadd_ir = if ins.op == IrOp.F64Add { idx } else { -1 };
    }
    return idx;
}

inline fn push_vslot(st: CompState&, slot: VSlot) -> bool {
    guard st.vstack.len < 256 else { return false; }
    st.vstack.push(slot);
    return true;
}

// Pops any operand from the current control frame, honoring polymorphic unreachable bottoms.
fn pop_any(st: CompState&) -> VSlot, bool {
    let base = cur_base_depth(st);
    let top = st.vstack.len;
    if top > base && top > 0 {
        let v = st.vstack[top - 1];
        st.vstack.pop();
        return v, true;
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
    if v.poly {
        if (v.rq & REFQ_POLY_REF) != 0 && !is_ref_type(expected) { return VSlot { .. }, false; }
        return VSlot { kind: v.kind, vt: expected, poly: true, reg: v.reg, .. }, true;
    }
    guard v.vt == expected else { return VSlot { .. }, false; }
    return v, true;
}

// Pops an operand and verifies it matches `(expected, exp_rq)` with Wasm 3.0 subtyping.
fn pop_typed_rq(mod: const Module&, st: CompState&, expected: ValType, exp_rq: u32) -> VSlot, bool {
    let v, ok = pop_any(st);
    guard ok else { return VSlot { .. }, false; }
    if v.poly {
        if (v.rq & REFQ_POLY_REF) != 0 && !is_ref_type(expected) { return VSlot { .. }, false; }
        return VSlot { kind: v.kind, vt: expected, rq: exp_rq, poly: true, reg: v.reg, .. }, true;
    }
    guard ref_type_matches(mod, v.vt, v.rq, expected, exp_rq) else { return VSlot { .. }, false; }
    return v, true;
}

fn pop2_typed(st: CompState&, t1: ValType, t2: ValType) -> VSlot, VSlot, bool {
    let b, ok2 = pop_typed(st, t2);
    let a, ok1 = pop_typed(st, t1);
    return a, b, ok1 && ok2;
}

inline fn emit_push(
    ir:     IrInstr[>..<]&,
    st:     CompState&,
    ins:    IrInstr,
    vt:     ValType,
    is_cmp: bool = false,
    rq:     u32  = 0,
) -> WasmError {
    let _ = emit_dst_ir(ir, st, ins, is_cmp);
    guard push_vslot(st, VSlot { kind: VK_TEMP, vt: vt, rq: rq, reg: ins.r0, .. }) else {
        return WasmError.ValidationFailed;
    }
    return WasmError.Ok;
}

inline fn finish_fused(ir: IrInstr[>..<]&, st: CompState&, ins: IrInstr, vt: ValType) -> WasmError {
    let idx = st.last_dst_ir;
    guard idx >= 0 && idx < ir.len else { return WasmError.ValidationFailed; }
    ir[idx] = ins;
    touch_reg(st, ins.r0);
    st.last_cmp_ir = -1;
    st.last_tee_ir = -1;
    st.last_fadd_ir = -1;
    guard push_vslot(st, VSlot { kind: VK_TEMP, vt: vt, reg: ins.r0, .. }) else { return WasmError.ValidationFailed; }
    return WasmError.Ok;
}

fn emit_move_to(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, dst: u8, v: VSlot) {
    if cur_dead(st) { return; }
    touch_reg(st, dst);
    if (v.kind == VK_TEMP || v.kind == VK_LOCAL) && v.reg == dst { return; }
    match v.kind {
        VK_LOCAL, VK_TEMP => {
            let mov_op = if v.vt == ValType.V128 { IrOp.MovV128 } else { IrOp.Mov };
            let _ = emit_ir(ir, st, IrInstr { op: mov_op, r0: dst, r1: v.reg, .. });
        },
        VK_CONST32 => {
            let _ = emit_ir(ir, st, IrInstr { op: IrOp.ConstU32, r0: dst, imm: v.bits as! u32, .. });
        },
        VK_CONST64 => {
            let cidx = add_const64(const64, v.bits);
            let _ = emit_ir(ir, st, IrInstr { op: IrOp.Const64, r0: dst, imm: cidx, .. });
        },
        _ => {
            let _ = emit_ir(ir, st, IrInstr { op: IrOp.V128Const, r0: dst, imm: v.bits as! u32, .. });
        },
    }
}

inline fn ensure_in_reg(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, v: VSlot, depth: i64) -> u8 {
    if cur_dead(st) { return 0; }
    if v.kind == VK_LOCAL || v.kind == VK_TEMP { return v.reg; }
    let slot = home_slot(st, depth);
    emit_move_to(ir, const64, st, slot, v);
    return slot;
}

fn emit_unary_op(
    ir:      IrInstr[>..<]&,
    const64: u64[>..]&,
    st:      CompState&,
    op:      IrOp,
    in_vt:   ValType,
    out_vt:  ValType,
    imm:     u32  = 0,
    is_cmp:  bool = false,
) -> WasmError {
    let a, ok = pop_typed(st, in_vt);
    guard ok else { return WasmError.TypeValidationFailed; }
    let depth = st.vstack.len;
    let r_a = ensure_in_reg(ir, const64, st, a, depth);
    let dst = if cur_dead(st) { 0 } else { home_slot(st, depth) };
    return emit_push(ir, st, IrInstr { op: op, r0: dst, r1: r_a, imm: imm, .. }, out_vt, is_cmp);
}

fn emit_binary_op(
    ir:      IrInstr[>..<]&,
    const64: u64[>..]&,
    st:      CompState&,
    op:      IrOp,
    in1_vt:  ValType,
    in2_vt:  ValType,
    out_vt:  ValType,
    imm:     u32  = 0,
    is_cmp:  bool = false,
) -> WasmError {
    let a, b, ok = pop2_typed(st, in1_vt, in2_vt);
    guard ok else { return WasmError.TypeValidationFailed; }
    let depth = st.vstack.len;
    let r_a = ensure_in_reg(ir, const64, st, a, depth);
    let r_b = ensure_in_reg(ir, const64, st, b, depth + 1);
    let dst = if cur_dead(st) { 0 } else { home_slot(st, depth) };
    return emit_push(ir, st, IrInstr { op: op, r0: dst, r1: r_a, r2: r_b, imm: imm }, out_vt, is_cmp);
}

fn emit_bulk3(
    ir:      IrInstr[>..<]&,
    const64: u64[>..]&,
    st:      CompState&,
    imm:     u32,
    t1:      ValType = ValType.I32,
    t2:      ValType = ValType.I32,
) -> WasmError {
    let cnt_v, ok1 = pop_typed(st, ValType.I32);
    let src_v, ok2 = pop_typed(st, t2);
    let dst_v, ok3 = pop_typed(st, t1);
    guard ok1 && ok2 && ok3 else { return WasmError.TypeValidationFailed; }
    if !cur_dead(st) {
        let base_d = st.vstack.len;
        let r_dst = ensure_in_reg(ir, const64, st, dst_v, base_d);
        let r_src = ensure_in_reg(ir, const64, st, src_v, base_d + 1);
        let r_cnt = ensure_in_reg(ir, const64, st, cnt_v, base_d + 2);
        let _ = emit_ir(ir, st, IrInstr { op: IrOp.BulkOp, r0: r_dst, r1: r_src, r2: r_cnt, imm: imm });
    }
    return WasmError.Ok;
}

// Validates that the top `arity` values on the stack match `cf`'s branch/result signature.
// When `require_exact_height` is true (at `else` / `end` of a reachable frame), also rejects leftover values.
checkfree fn validate_ctrl_types(
    mod:                  const Module&,
    st:                   const CompState&,
    cf:                   const CompCtrl&,
    is_branch:            bool,
    require_exact_height: bool,
) -> bool {
    let arity = if is_branch { ctrl_branch_arity(cf) } else { cf.results_arity as i64 };
    let unreach = cur_unreach(st);
    let base = cur_base_depth(st);
    let vlen = st.vstack.len;
    if !unreach {
        if require_exact_height {
            guard vlen == base + arity else { return false; }
        } else {
            guard vlen >= base + arity else { return false; }
        }
        let start = vlen - arity;
        guard start >= 0 && start <= vlen else { return false; }
        for &v, j in st.vstack[start..vlen] {
            let expected = if is_branch { ctrl_branch_vt(mod, cf, j) } else { ctrl_result_vt(mod, cf, j) };
            let exp_rq = if is_branch { ctrl_branch_rq(mod, cf, j) } else { ctrl_result_rq(mod, cf, j) };
            if v.poly {
                if (v.rq & REFQ_POLY_REF) != 0 && !is_ref_type(expected) { return false; }
            } else if !ref_type_matches(mod, v.vt, v.rq, expected, exp_rq) {
                return false;
            }
        }
        return true;
    }
    // Unreachable frame: inspect from top down to polymorphic bottom without mutating `st.vstack`.
    var top = vlen;
    for k in arity {
        let j = arity - 1 - k;
        if top > base && top > 0 {
            top -= 1;
            let expected = if is_branch { ctrl_branch_vt(mod, cf, j) } else { ctrl_result_vt(mod, cf, j) };
            let exp_rq = if is_branch { ctrl_branch_rq(mod, cf, j) } else { ctrl_result_rq(mod, cf, j) };
            let v = st.vstack[top];
            if v.poly {
                if (v.rq & REFQ_POLY_REF) != 0 && !is_ref_type(expected) { return false; }
            } else if !ref_type_matches(mod, v.vt, v.rq, expected, exp_rq) {
                return false;
            }
        }
    }
    if require_exact_height && top != base { return false; }
    return true;
}

// Materializes any deferred `VK_LOCAL(local_idx)` sitting in `vstack[0..limit]` so mutating
// `local_idx` cannot clobber pending stack operands. Returns true if any move was emitted.
fn preserve_local(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, local_idx: u8, limit: i64) -> bool {
    let n = min(limit, st.vstack.len);
    var moved = false;
    for i in n {
        guard i >= 0 && i < st.vstack.len else { break; }
        let v = st.vstack[i];
        if v.kind == VK_LOCAL && v.reg == local_idx {
            let dst = home_slot(st, i);
            emit_move_to(ir, const64, st, dst, v);
            if i < st.vstack.len {
                st.vstack[i] = VSlot { kind: VK_TEMP, vt: v.vt, rq: v.rq, reg: dst, .. };
            }
            moved = true;
        }
    }
    return moved;
}

// Materializes all deferred locals in `vstack[0..limit]` before entering a structured block/loop/if.
fn preserve_all_locals(ir: IrInstr[>..<]&, const64: u64[>..]&, st: CompState&, limit: i64) -> bool {
    let n = min(limit, st.vstack.len);
    var moved = false;
    for i in n {
        guard i >= 0 && i < st.vstack.len else { break; }
        let v = st.vstack[i];
        if v.kind == VK_LOCAL {
            let dst = home_slot(st, i);
            emit_move_to(ir, const64, st, dst, v);
            if i < st.vstack.len {
                st.vstack[i] = VSlot { kind: VK_TEMP, vt: v.vt, rq: v.rq, reg: dst, .. };
            }
            moved = true;
        }
    }
    return moved;
}

// Materializes top `count` entries of `vstack` into `home_slot(target_base + 0..count-1)`.
fn materialize_range_to_base(
    ir:           IrInstr[>..<]&,
    const64:      u64[>..]&,
    st:           CompState&,
    target_base:  i64,
    count:        i64,
    mutate_stack: bool = true,
) -> bool {
    if cur_dead(st) { return true; }
    let vlen = st.vstack.len;
    guard count >= 0 && vlen >= count else { return false; }
    let src_start = vlen - count;
    if src_start == target_base {
        for j in count {
            let idx = src_start + j;
            guard idx >= 0 && idx < st.vstack.len else { return false; }
            let dst = home_slot(st, target_base + j);
            let v = st.vstack[idx];
            if !(v.kind == VK_TEMP && v.reg == dst) {
                emit_move_to(ir, const64, st, dst, v);
                if mutate_stack && idx < st.vstack.len {
                    st.vstack[idx] = VSlot { kind: VK_TEMP, vt: v.vt, rq: v.rq, reg: dst, .. };
                }
            }
        }
        return true;
    }
    for k in count {
        let j = if target_base < src_start { k } else { count - 1 - k };
        let idx = src_start + j;
        guard idx >= 0 && idx < st.vstack.len else { return false; }
        let dst = home_slot(st, target_base + j);
        emit_move_to(ir, const64, st, dst, st.vstack[idx]);
    }
    return true;
}

// Appends a forward branch fixup onto `ctrl_idx`'s intrusive chain inside `mod.ir[].imm` or `mod.br_targets[]`.
fn add_fixup(mod: Module&, st: CompState&, ir_idx: i64, ctrl_idx: i64, in_table: bool = false) -> bool {
    guard ctrl_idx >= 0 && ctrl_idx < st.ctrl.len else { return false; }
    let cf .= st.ctrl[ctrl_idx];
    if in_table {
        guard ir_idx >= 0 && ir_idx < mod.br_targets.len else { return false; }
        let prev = cf.tbl_fixup_head;
        mod.br_targets[ir_idx] = prev as! u32;
        cf.tbl_fixup_head = ir_idx as! i32;
        return true;
    }
    guard ir_idx >= 0 && ir_idx < mod.ir.len else { return false; }
    let prev = cf.ir_fixup_head;
    mod.ir[ir_idx].imm = prev as! u32;
    cf.ir_fixup_head = ir_idx as! i32;
    return true;
}

// Appends a forward `try_table` catch-target fixup onto `ctrl_idx`'s intrusive chain inside `mod.exn_handlers[].target_pc`.
fn add_catch_fixup(mod: Module&, st: CompState&, h_idx: i64, ctrl_idx: i64) -> bool {
    guard ctrl_idx >= 0 && ctrl_idx < st.ctrl.len && h_idx >= 0 && h_idx < mod.exn_handlers.len else { return false; }
    let cf .= st.ctrl[ctrl_idx];
    let prev = cf.catch_fixup_head;
    mod.exn_handlers[h_idx].target_pc = prev as! u32;
    cf.catch_fixup_head = h_idx as! i32;
    return true;
}

// Patches only the intrusive fixup chains targeting `ctrl_idx` in O(fixups_for_block), zero scratch memory.
fn patch_fixups(mod: Module&, st: CompState&, ctrl_idx: i64, target_pc: u32) {
    clear_peephole(st);
    guard ctrl_idx >= 0 && ctrl_idx < st.ctrl.len else { return; }
    let cf .= st.ctrl[ctrl_idx];
    var cur_ir = cf.ir_fixup_head;
    cf.ir_fixup_head = -1;
    let ir_len = mod.ir.len;
    while cur_ir >= 0 && cur_ir < ir_len {
        let next = mod.ir[cur_ir].imm as! i32;
        mod.ir[cur_ir].imm = target_pc;
        cur_ir = next;
    }
    var cur_tbl = cf.tbl_fixup_head;
    cf.tbl_fixup_head = -1;
    let tbl_len = mod.br_targets.len;
    while cur_tbl >= 0 && cur_tbl < tbl_len {
        let next = mod.br_targets[cur_tbl] as! i32;
        mod.br_targets[cur_tbl] = target_pc;
        cur_tbl = next;
    }
    var cur_c = cf.catch_fixup_head;
    cf.catch_fixup_head = -1;
    let h_len = mod.exn_handlers.len;
    while cur_c >= 0 && cur_c < h_len {
        let next = mod.exn_handlers[cur_c].target_pc as! i32;
        mod.exn_handlers[cur_c].target_pc = target_pc;
        cur_c = next;
    }
}

fn emit_return_epilogue(
    ir:        IrInstr[>..<]&,
    const64:   u64[>..]&,
    st:        CompState&,
    res_count: i64,
    fuel:      u8,
) -> bool {
    if cur_dead(st) { return true; }
    let vlen = st.vstack.len;
    guard res_count >= 0 && vlen >= res_count else { return false; }
    if res_count == 0 {
        let _ = emit_ir(ir, st, IrInstr { op: IrOp.Ret0, r2: fuel, .. });
        return true;
    }
    if res_count == 1 {
        let v = st.vstack[vlen - 1];
        let lidx = st.last_dst_ir;
        if v.kind == VK_TEMP && v.vt != ValType.V128 && lidx >= 0 && lidx < ir.len && lidx == ir.len - 1 {
            let prev = ir[lidx];
            if prev.op == IrOp.I32Add && prev.r0 == v.reg {
                ir[lidx] = IrInstr { op: IrOp.RetI32Add, r0: prev.r1, r1: prev.r2, r2: fuel, .. };
                clear_peephole(st);
                return true;
            }
        }
        if (v.kind == VK_LOCAL || v.kind == VK_TEMP) && v.vt != ValType.V128 {
            let _ = emit_ir(ir, st, IrInstr { op: IrOp.Ret1, r1: v.reg, r2: fuel, .. });
        } else if v.vt != ValType.V128 {
            emit_move_to(ir, const64, st, 0, v);
            let _ = emit_ir(ir, st, IrInstr { op: IrOp.Ret1, r1: 0, r2: fuel, .. });
        } else {
            let src = home_slot(st, vlen - 1);
            emit_move_to(ir, const64, st, src, v);
            let _ = emit_ir(ir, st, IrInstr { op: IrOp.RetV128, r0: 1, r1: src, r2: fuel, .. });
        }
        return true;
    }
    guard res_count <= 255 else { return false; }
    let src_start = vlen - res_count;
    var has_v128 = false;
    for j in res_count {
        let idx = src_start + j;
        guard idx >= 0 && idx < st.vstack.len else { return false; }
        if st.vstack[idx].vt == ValType.V128 { has_v128 = true; }
        emit_move_to(ir, const64, st, home_slot(st, idx), st.vstack[idx]);
    }
    let ret_op = if has_v128 { IrOp.RetV128 } else { IrOp.RetN };
    let _ = emit_ir(ir, st, IrInstr { op: ret_op, r0: res_count as! u8, r1: home_slot(st, src_start), r2: fuel, .. });
    return true;
}

fn push_call_results(mod: const Module&, st: CompState&, ft: FuncType, call_base: u8, arg_start: i64) -> WasmError {
    if !cur_unreach(st) && arg_start >= 0 && arg_start <= st.vstack.len {
        st.vstack.resize(arg_start);
    }
    let rs_i: i64 = ft.result_start;
    let r_end = rs_i + ft.result_len;
    guard rs_i >= 0 && rs_i <= r_end && r_end <= mod.type_vals.len else { return WasmError.ValidationFailed; }
    let dead = cur_dead(st);
    for vt, j in mod.type_vals[rs_i..r_end] {
        let r_slot = if dead { 0 } else { call_base + (j as! u8) };
        if !dead { touch_reg(st, r_slot); }
        let r_idx = rs_i + j;
        let rq = if r_idx >= 0 && r_idx < mod.type_quals.len { mod.type_quals[r_idx] } else { 0 };
        guard push_vslot(st, VSlot { kind: VK_TEMP, vt: vt, rq: rq, reg: r_slot, .. }) else {
            return WasmError.ValidationFailed;
        }
    }
    return WasmError.Ok;
}
