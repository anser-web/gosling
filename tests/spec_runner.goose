// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Standalone W3C WebAssembly 1.0/2.0 Spec Testsuite Runner for gosling.
// Supports batch manifest execution (`--batch <file>`) and single-command CLI mode,
// verifying bit-exact Interp vs x86-64 Baseline JIT differential conformance.
import std;
import os;
import gosling from "..";

const MODE_INTERP: u8 = 1;
const MODE_JIT:    u8 = 2;
const MODE_BOTH:   u8 = 3;

const EXP_EXACT:    u8 = 0;
const EXP_NAN_CAN:  u8 = 1;
const EXP_NAN_ARIT: u8 = 2;
const EXP_ANY_REF:  u8 = 3;
const EXP_V128_ANY: u8 = 4;
const EXP_V128_F32: u8 = 5;
const EXP_V128_F64: u8 = 6;
const EXP_REF_NULL: u8 = 7;
const EXP_EITHER:   u8 = 8;

struct ExpectedVal {
    kind:       gosling::ValType = gosling::ValType.I32,
    mode:       u8               = EXP_EXACT,
    bits:       u64              = 0,
    bits_hi:    u64              = 0,
    lane_modes: u8[4]            = [0, 0, 0, 0],
    raw_alts:   const u8[:]      = "",
}

fn spec_sandbox_limits() -> gosling::SandboxLimits {
    return gosling::SandboxLimits {
        max_memory_pages:     4096,
        max_table_elements:   65536,
        max_types:            8192,
        max_functions:        16384,
        max_imports:          1024,
        max_exports:          8192,
        max_globals:          8192,
        max_data_segments:    8192,
        max_elem_segments:    4096,
        max_locals_per_fn:    8192,
        max_br_table_targets: 65536,
        max_call_depth:       512,
        max_value_stack:      32768,
        max_control_depth:    1024,
        max_total_locals:     65536,
        initial_fuel:         100000000,
        enable_fuel:          false,
    };
}

fn spectest_overrides() -> gosling::HostImportOverrides {
    return gosling::HostImportOverrides {
        mem_limits:  gosling::Limits { min: 1, max: 2, min64: 1, max64: 2, has_max: true, .. },
        tbl0_limits: gosling::Limits { min: 10, max: 20, min64: 10, max64: 20, has_max: true, .. },
        has_mem:     true,
        has_tbl0:    true,
        run_start:   false,
    };
}

fn unescape_field(raw: const u8[:], out: u8[>..]&) {
    out.clear();
    var i: i64 = 0;
    while i < raw.len {
        if raw[i] == '\\' && i + 1 < raw.len {
            let nxt = raw[i + 1];
            if nxt == 't' { out.push('\t'); i += 2; continue; }
            if nxt == 'n' { out.push('\n'); i += 2; continue; }
            if nxt == 'r' { out.push('\r'); i += 2; continue; }
            if nxt == '\\' { out.push('\\'); i += 2; continue; }
        }
        out.push(raw[i]);
        i += 1;
    }
}

fn parse_val_arg(spec: const u8[:]) -> gosling::Val, bool {
    let ty, val_s, ok = split_once(spec, ':');
    guard ok else { return gosling::Val { .. }, false; }
    if ty == "funcref" || ty == "externref" || ty == "exnref" {
        let vt = if ty == "funcref" {
            gosling::ValType.FuncRef
        } else if ty == "externref" {
            gosling::ValType.ExternRef
        } else {
            gosling::ValType.ExnRef
        };
        if val_s == "null" { return gosling::val_null_ref(vt), true; }
        let u, ok_u = parse_uint(val_s, 10);
        guard ok_u else { return gosling::Val { .. }, false; }
        return gosling::Val { kind: vt, bits: u & 0xFFFFFFFF, bits_hi: 0 }, true;
    }
    if ty == "v128" {
        let lo_s, hi_s, ok_sp = split_once(val_s, ',');
        guard ok_sp else { return gosling::Val { .. }, false; }
        let lo, ok_lo = parse_uint(lo_s, 10);
        let hi, ok_hi = parse_uint(hi_s, 10);
        guard ok_lo && ok_hi else { return gosling::Val { .. }, false; }
        return gosling::Val { kind: gosling::ValType.V128, bits: lo, bits_hi: hi }, true;
    }
    let u, ok_u = parse_uint(val_s, 10);
    guard ok_u else { return gosling::Val { .. }, false; }
    if ty == "i32" { return gosling::val_u32(u as! u32), true; }
    if ty == "i64" { return gosling::val_u64(u), true; }
    if ty == "f32" { return gosling::Val { kind: gosling::ValType.F32, bits: u & 0xFFFFFFFF, bits_hi: 0 }, true; }
    if ty == "f64" { return gosling::Val { kind: gosling::ValType.F64, bits: u, bits_hi: 0 }, true; }
    return gosling::Val { .. }, false;
}

fn parse_expected_val(spec: const u8[:]) -> ExpectedVal, bool {
    let ty, val_s, ok = split_once(spec, ':');
    guard ok else { return ExpectedVal { .. }, false; }
    if ty == "either" {
        return ExpectedVal { mode: EXP_EITHER, raw_alts: val_s, .. }, true;
    }
    if ty == "refnull" {
        return ExpectedVal { mode: EXP_REF_NULL, .. }, true;
    }
    if (ty == "f32" || ty == "f64") && (val_s == "nan:canonical" || val_s == "nan:arithmetic") {
        let vt = if ty == "f32" { gosling::ValType.F32 } else { gosling::ValType.F64 };
        let m = if val_s == "nan:canonical" { EXP_NAN_CAN } else { EXP_NAN_ARIT };
        return ExpectedVal { kind: vt, mode: m, .. }, true;
    }
    if (ty == "funcref" || ty == "externref" || ty == "exnref") && val_s == "any" {
        let vt = if ty == "funcref" {
            gosling::ValType.FuncRef
        } else if ty == "externref" {
            gosling::ValType.ExternRef
        } else {
            gosling::ValType.ExnRef
        };
        return ExpectedVal { kind: vt, mode: EXP_ANY_REF, .. }, true;
    }
    if ty == "v128" && val_s == "any" {
        return ExpectedVal { kind: gosling::ValType.V128, mode: EXP_V128_ANY, .. }, true;
    }
    if ty == "v128f32" {
        let lanes = split(val_s, ',');
        guard lanes.len == 4 else { return ExpectedVal { .. }, false; }
        var ev = ExpectedVal { kind: gosling::ValType.V128, mode: EXP_V128_F32, .. };
        var lo: u64 = 0;
        var hi: u64 = 0;
        for i in 4 {
            let ls = lanes[i];
            if ls == "nan:canonical" {
                ev.lane_modes[i] = EXP_NAN_CAN;
            } else if ls == "nan:arithmetic" {
                ev.lane_modes[i] = EXP_NAN_ARIT;
            } else {
                let u, ok_u = parse_uint(ls, 10);
                guard ok_u else { return ExpectedVal { .. }, false; }
                let u32v: u64 = u & 0xFFFFFFFF;
                if i < 2 { lo |= u32v << ((i as u64) * 32); } else { hi |= u32v << (((i - 2) as u64) * 32); }
            }
        }
        ev.bits = lo;
        ev.bits_hi = hi;
        return ev, true;
    }
    if ty == "v128f64" {
        let lanes = split(val_s, ',');
        guard lanes.len == 2 else { return ExpectedVal { .. }, false; }
        var ev = ExpectedVal { kind: gosling::ValType.V128, mode: EXP_V128_F64, .. };
        for i in 2 {
            let ls = lanes[i];
            if ls == "nan:canonical" {
                ev.lane_modes[i] = EXP_NAN_CAN;
            } else if ls == "nan:arithmetic" {
                ev.lane_modes[i] = EXP_NAN_ARIT;
            } else {
                let u, ok_u = parse_uint(ls, 10);
                guard ok_u else { return ExpectedVal { .. }, false; }
                if i == 0 { ev.bits = u; } else { ev.bits_hi = u; }
            }
        }
        return ev, true;
    }
    let v, ok_v = parse_val_arg(spec);
    guard ok_v else { return ExpectedVal { .. }, false; }
    return ExpectedVal { kind: v.kind, mode: EXP_EXACT, bits: v.bits, bits_hi: v.bits_hi, .. }, true;
}

// W3C WebAssembly Core Spec Section 4.3.3 exact, canonical NaN, arithmetic NaN, and ref checks.
fn check_val_match_atom(actual: const gosling::Val&, exp: const ExpectedVal&) -> bool {
    if exp.mode == EXP_REF_NULL {
        return gosling::is_ref_type(actual.kind) && (actual.bits as! u32) == (gosling::REF_NULL_BITS as! u32);
    }
    guard actual.kind == exp.kind else { return false; }
    if exp.mode == EXP_ANY_REF { return actual.bits != gosling::REF_NULL_BITS; }
    if exp.mode == EXP_V128_ANY { return true; }
    if exp.mode == EXP_V128_F32 {
        for i in 4 {
            let act_u: u32 = if i < 2 {
                ((actual.bits >> ((i as u64) * 32)) & 0xFFFFFFFF) as! u32
            } else {
                ((actual.bits_hi >> (((i - 2) as u64) * 32)) & 0xFFFFFFFF) as! u32
            };
            let lm = exp.lane_modes[i];
            if lm == EXP_NAN_CAN {
                guard (act_u & 0x7FFFFFFF) == 0x7FC00000 else { return false; }
            } else if lm == EXP_NAN_ARIT {
                guard (act_u & 0x7FC00000) == 0x7FC00000 else { return false; }
            } else {
                let exp_u: u32 = if i < 2 {
                    ((exp.bits >> ((i as u64) * 32)) & 0xFFFFFFFF) as! u32
                } else {
                    ((exp.bits_hi >> (((i - 2) as u64) * 32)) & 0xFFFFFFFF) as! u32
                };
                guard act_u == exp_u else { return false; }
            }
        }
        return true;
    }
    if exp.mode == EXP_V128_F64 {
        for i in 2 {
            let act_u: u64 = if i == 0 { actual.bits } else { actual.bits_hi };
            let lm = exp.lane_modes[i];
            if lm == EXP_NAN_CAN {
                guard (act_u & 0x7FFFFFFFFFFFFFFF) == 0x7FF8000000000000 else { return false; }
            } else if lm == EXP_NAN_ARIT {
                guard (act_u & 0x7FF8000000000000) == 0x7FF8000000000000 else { return false; }
            } else {
                let exp_u: u64 = if i == 0 { exp.bits } else { exp.bits_hi };
                guard act_u == exp_u else { return false; }
            }
        }
        return true;
    }
    if exp.mode == EXP_NAN_CAN {
        if exp.kind == gosling::ValType.F32 { return ((actual.bits as! u32) & 0x7FFFFFFF) == 0x7FC00000; }
        return (actual.bits & 0x7FFFFFFFFFFFFFFF) == 0x7FF8000000000000;
    }
    if exp.mode == EXP_NAN_ARIT {
        if exp.kind == gosling::ValType.F32 { return ((actual.bits as! u32) & 0x7FC00000) == 0x7FC00000; }
        return (actual.bits & 0x7FF8000000000000) == 0x7FF8000000000000;
    }
    if exp.kind == gosling::ValType.I32 || exp.kind == gosling::ValType.F32
        || exp.kind == gosling::ValType.FuncRef || exp.kind == gosling::ValType.ExternRef
        || exp.kind == gosling::ValType.ExnRef
    {
        return (actual.bits as! u32) == (exp.bits as! u32);
    }
    if exp.kind == gosling::ValType.V128 { return actual.bits == exp.bits && actual.bits_hi == exp.bits_hi; }
    return actual.bits == exp.bits;
}

fn check_val_match(actual: const gosling::Val&, exp: const ExpectedVal&) -> bool {
    if exp.mode == EXP_EITHER {
        for alt in split(exp.raw_alts, '|') {
            let ae, ok = parse_expected_val(alt);
            if ok && ae.mode != EXP_EITHER && check_val_match_atom(actual, ae) { return true; }
        }
        return false;
    }
    return check_val_match_atom(actual, exp);
}

fn trap_matches_text(trap: gosling::TrapCode, text: const u8[:]) -> bool {
    guard trap != gosling::TrapCode.None else { return false; }
    if text.len == 0 { return true; }
    if text == "unreachable" { return trap == gosling::TrapCode.Unreachable; }
    if text == "integer divide by zero" { return trap == gosling::TrapCode.IntegerDivideByZero; }
    if text == "integer overflow" { return trap == gosling::TrapCode.IntegerOverflow; }
    if text == "invalid conversion to integer" { return trap == gosling::TrapCode.InvalidConversionToInteger; }
    if text == "out of bounds memory access" { return trap == gosling::TrapCode.MemoryOutOfBounds; }
    if text == "out of bounds table access" { return trap == gosling::TrapCode.TableOutOfBounds; }
    if text == "indirect call type mismatch" || text == "indirect call" {
        return trap == gosling::TrapCode.IndirectCallTypeMismatch;
    }
    if text == "undefined element" || text == "undefined" {
        return trap == gosling::TrapCode.TableOutOfBounds || trap == gosling::TrapCode.UninitializedElement;
    }
    if starts_with(text, "uninitialized") { return trap == gosling::TrapCode.UninitializedElement; }
    if text == "call stack exhausted" {
        return trap == gosling::TrapCode.CallStackExhausted || trap == gosling::TrapCode.ValueStackExhausted;
    }
    if text == "unknown import" { return trap == gosling::TrapCode.UnknownImport; }
    if text == "incompatible import type" { return trap == gosling::TrapCode.IncompatibleImportType; }
    if text == "data segment does not fit" { return trap == gosling::TrapCode.MemoryOutOfBounds; }
    if text == "elements segment does not fit" { return trap == gosling::TrapCode.TableOutOfBounds; }
    if text == "uncaught exception" { return trap == gosling::TrapCode.UncaughtException; }
    if text == "null function reference" || text == "null reference" || text == "null exception reference" {
        return trap == gosling::TrapCode.NullReference;
    }
    return true;
}

fn dispatch_spec_host(
    inst:      gosling::Instance&,
    mod:       const gosling::Module&,
    imp_idx:   u32,
    args_base: i64,
) -> gosling::TrapCode {
    guard imp_idx < mod.import_funcs.len else { return gosling::TrapCode.InvalidFunctionIndex; }
    let imp = mod.import_funcs[imp_idx as i64];
    if imp.module_name[..] == "spectest" {
        let nm = imp.field_name[..];
        if nm == "print" || nm == "print_i32" || nm == "print_i64" || nm == "print_f32"
            || nm == "print_f64" || nm == "print_i32_f32" || nm == "print_f64_f64"
        {
            return gosling::TrapCode.None;
        }
        return gosling::TrapCode.HostTrap;
    }
    return gosling::dispatch_import_regs(inst, mod, imp_idx, args_base);
}

fn build_spectest_import_globals(mod: const gosling::Module&, out: gosling::Val[..64]&) {
    out.clear();
    for &g in mod.globals {
        if !g.is_import { continue; }
        guard out.len < out.cap else { break; }
        let v = match g.global_type.val_type {
            I32 => gosling::val_i32(666),
            I64 => gosling::val_i64(666),
            F32 => gosling::Val { kind: gosling::ValType.F32, bits: 0x4426A666, bits_hi: 0 },
            F64 => gosling::Val { kind: gosling::ValType.F64, bits: 0x4084D4CCCCCCCCCD, bits_hi: 0 },
            FuncRef => gosling::val_null_ref(gosling::ValType.FuncRef),
            ExternRef => gosling::val_null_ref(gosling::ValType.ExternRef),
            _ => gosling::Val { kind: g.global_type.val_type, bits: 0, bits_hi: 0 },
        };
        out.push(v);
    }
}

fn drive_exec(
    inst:    gosling::Instance&,
    mod:     const gosling::Module&,
    jit:     const gosling::JitModule&,
    use_jit: bool,
    exec:    gosling::ExecState&,
) -> gosling::TrapCode {
    while true {
        let ev = if use_jit { gosling::jit_step(inst, mod, jit, exec) } else { gosling::step(inst, mod, exec) };
        match ev.kind {
            Done => { return gosling::TrapCode.None; },
            Trap => { return ev.trap; },
            OutOfFuel => { return gosling::TrapCode.OutOfFuel; },
            HostCall => {
                let tr_i = dispatch_spec_host(inst, mod, ev.import_idx, ev.args_base);
                guard tr_i == gosling::TrapCode.None else { return tr_i; }
            },
            MemoryGrow => {
                let prev = gosling::memory_grow(inst.mem, ev.grow_delta);
                if ev.grow_dst >= 0 && ev.grow_dst < inst.regs.len { inst.regs[ev.grow_dst] = prev as! u32; }
            },
        }
    }
    return gosling::TrapCode.None;
}

fn run_export(
    inst:        gosling::Instance&,
    mod:         const gosling::Module&,
    jit:         const gosling::JitModule&,
    use_jit:     bool,
    export_name: const u8[:],
    args:        const gosling::Val[:],
    out_res:     gosling::Val[..32]&,
) -> gosling::TrapCode {
    out_res.clear();
    var exec = gosling::ExecState { .. };
    let ft, tr_b = gosling::begin_export_call(inst, mod, export_name, args, exec);
    guard tr_b == gosling::TrapCode.None else { return tr_b; }
    let tr_d = drive_exec(inst, mod, jit, use_jit, exec);
    guard tr_d == gosling::TrapCode.None else { return tr_d; }
    let rs:    i64 = ft.result_start;
    let r_len: i64 = ft.result_len;
    guard r_len <= out_res.cap && r_len <= inst.regs.len else { return gosling::TrapCode.ValueStackExhausted; }
    guard rs >= 0 && r_len >= 0 && rs <= mod.type_vals.len - r_len else { return gosling::TrapCode.TypeMismatch; }
    for vt, i in mod.type_vals[rs..rs + r_len] {
        let hi = if vt == gosling::ValType.V128 && mod.uses_v128 && i < inst.v128_hi.len { inst.v128_hi[i] } else { 0 };
        out_res.push(gosling::Val { kind: vt, bits: inst.regs[i], bits_hi: hi });
    }
    return gosling::TrapCode.None;
}

fn results_bit_equal(a: const gosling::Val[:], b: const gosling::Val[:]) -> bool {
    guard a.len == b.len else { return false; }
    for i in a.len {
        guard a[i].kind == b[i].kind else { return false; }
        if a[i].kind == gosling::ValType.I32 || a[i].kind == gosling::ValType.F32
            || a[i].kind == gosling::ValType.FuncRef || a[i].kind == gosling::ValType.ExternRef
            || a[i].kind == gosling::ValType.ExnRef
        {
            guard (a[i].bits as! u32) == (b[i].bits as! u32) else { return false; }
        } else if a[i].kind == gosling::ValType.V128 {
            guard a[i].bits == b[i].bits && a[i].bits_hi == b[i].bits_hi else { return false; }
        } else {
            guard a[i].bits == b[i].bits else { return false; }
        }
    }
    return true;
}

fn format_val_list(out: u8[>..]&, vals: const gosling::Val[:]) {
    out.push('[');
    for &v, i in vals {
        if i > 0 { out.append(", "); }
        match v.kind {
            I32 => { out.append("i32:"); format_uint(out, v.bits as! u32, 10, 0, ' '); },
            I64 => { out.append("i64:"); format_uint(out, v.bits, 10, 0, ' '); },
            F32 => { out.append("f32:0x"); format_uint(out, v.bits as! u32, 16, 8, '0'); },
            F64 => { out.append("f64:0x"); format_uint(out, v.bits, 16, 16, '0'); },
            FuncRef => { out.append("funcref:"); format_uint(out, v.bits as! u32, 10, 0, ' '); },
            ExternRef => { out.append("externref:"); format_uint(out, v.bits as! u32, 10, 0, ' '); },
            _ => { out.append("v128"); },
        }
    }
    out.push(']');
}

fn instantiate_and_start(
    inst:    gosling::Instance&,
    mod:     const gosling::Module&,
    jit:     const gosling::JitModule&,
    use_jit: bool,
    imp_g:   const gosling::Val[:],
    limits:  gosling::SandboxLimits,
) -> gosling::TrapCode {
    let tr = gosling::instantiate_with_globals(inst, mod, imp_g, limits, spectest_overrides());
    guard tr == gosling::TrapCode.None else { return tr; }
    guard mod.start_func_idx >= 0 else { return gosling::TrapCode.None; }
    var exec = gosling::ExecState { .. };
    let tb = gosling::begin_call(inst, mod, mod.start_func_idx as! u32, exec);
    guard tb == gosling::TrapCode.None else { return tb; }
    return drive_exec(inst, mod, jit, use_jit, exec);
}

fn load_module_slot(
    mod:      gosling::Module&,
    inst_i:   gosling::Instance&,
    inst_j:   gosling::Instance&,
    jit:      gosling::JitModule&,
    wasm_buf: u8[>..]&,
    path:     const u8[:],
    mode:     u8,
    limits:   gosling::SandboxLimits,
) -> bool, u8[..256] {
    var msg: u8[..256] = [];
    wasm_buf.clear();
    guard read_file(path, wasm_buf) else { msg.append("failed to read wasm file"); return false, msg; }
    let err = gosling::parse_module(mod, wasm_buf[..], limits);
    guard err == gosling::WasmError.Ok else {
        msg.append("parse_module error: "); msg.append(gosling::wasm_error_name(err));
        return false, msg;
    }
    var imp_g: gosling::Val[..64] = [];
    build_spectest_import_globals(mod, imp_g);
    if mode == MODE_INTERP || mode == MODE_BOTH {
        let tr = instantiate_and_start(inst_i, mod, jit, false, imp_g[..], limits);
        guard tr == gosling::TrapCode.None else {
            msg.append("interp instantiate trap: "); msg.append(gosling::trap_code_name(tr));
            return false, msg;
        }
    }
    if mode == MODE_JIT || mode == MODE_BOTH {
        guard gosling::jit_compile_module(jit, mod) else { msg.append("jit_compile_module failed"); return false, msg; }
        let tr = instantiate_and_start(inst_j, mod, jit, true, imp_g[..], limits);
        guard tr == gosling::TrapCode.None else {
            msg.append("jit instantiate trap: "); msg.append(gosling::trap_code_name(tr));
            return false, msg;
        }
    }
    return true, msg;
}

fn check_results(actual: const gosling::Val[:], exps: const ExpectedVal[:]) -> bool {
    guard actual.len == exps.len else { return false; }
    for i in exps.len { guard check_val_match(actual[i], exps[i]) else { return false; } }
    return true;
}

fn exec_return_or_action(
    line_s: const u8[:],
    is_act: bool,
    act_ty: const u8[:],
    field:  const u8[:],
    args:   const gosling::Val[:],
    exps:   const ExpectedVal[:],
    mode:   u8,
    mod:    const gosling::Module&,
    inst_i: gosling::Instance&,
    inst_j: gosling::Instance&,
    jit:    const gosling::JitModule&,
) {
    var res_i: gosling::Val[..32] = [];
    var res_j: gosling::Val[..32] = [];
    var tr_i = gosling::TrapCode.None;
    var tr_j = gosling::TrapCode.None;
    if act_ty == "get" {
        if mode != MODE_JIT {
            let v, ok = gosling::get_export_global(inst_i, mod, field);
            if ok { res_i.push(v); } else { tr_i = gosling::TrapCode.InvalidGlobalIndex; }
        }
        if mode != MODE_INTERP {
            let v, ok = gosling::get_export_global(inst_j, mod, field);
            if ok { res_j.push(v); } else { tr_j = gosling::TrapCode.InvalidGlobalIndex; }
        }
    } else {
        if mode != MODE_JIT { tr_i = run_export(inst_i, mod, jit, false, field, args, res_i); }
        if mode != MODE_INTERP { tr_j = run_export(inst_j, mod, jit, true, field, args, res_j); }
    }
    let ok_i = mode == MODE_JIT || (tr_i == gosling::TrapCode.None && (is_act || check_results(res_i[..], exps)));
    let ok_j = mode == MODE_INTERP || (tr_j == gosling::TrapCode.None && (is_act || check_results(res_j[..], exps)));
    if ok_i && ok_j {
        if mode == MODE_BOTH && !is_act && !results_bit_equal(res_i[..], res_j[..]) {
            var d: u8[>..] = [];
            d.append("interp="); format_val_list(d, res_i[..]); d.append(" jit="); format_val_list(d, res_j[..]);
            print("DIFF\t", line_s, "\t", d[..], "\n");
            return;
        }
        let tag = if mode == MODE_BOTH { "both" } else if mode == MODE_JIT { "jit" } else { "interp" };
        print("OK\t", line_s, "\t", tag, "\n");
        return;
    }
    var dbg: u8[>..] = [];
    if !ok_i {
        dbg.append("interp ");
        if tr_i != gosling::TrapCode.None { dbg.append("trap="); dbg.append(gosling::trap_code_name(tr_i)); }
        else { dbg.append("got="); format_val_list(dbg, res_i[..]); }
    }
    if !ok_j {
        if dbg.len > 0 { dbg.append("; "); }
        dbg.append("jit ");
        if tr_j != gosling::TrapCode.None { dbg.append("trap="); dbg.append(gosling::trap_code_name(tr_j)); }
        else { dbg.append("got="); format_val_list(dbg, res_j[..]); }
    }
    let who = if !ok_i && !ok_j { "both" } else if !ok_i { "interp" } else { "jit" };
    print("FAIL\t", line_s, "\t", who, "\t", dbg[..], "\n");
}

fn exec_trap_or_exh(
    line_s:   const u8[:],
    field:    const u8[:],
    exp_text: const u8[:],
    args:     const gosling::Val[:],
    mode:     u8,
    mod:      const gosling::Module&,
    inst_i:   gosling::Instance&,
    inst_j:   gosling::Instance&,
    jit:      const gosling::JitModule&,
) {
    var res_i: gosling::Val[..32] = [];
    var res_j: gosling::Val[..32] = [];
    let tr_i = if mode != MODE_JIT { run_export(inst_i, mod, jit, false, field, args, res_i) } else { gosling::TrapCode.None };
    let tr_j = if mode != MODE_INTERP { run_export(inst_j, mod, jit, true, field, args, res_j) } else { gosling::TrapCode.None };
    let ok_i = mode == MODE_JIT || trap_matches_text(tr_i, exp_text);
    let ok_j = mode == MODE_INTERP || trap_matches_text(tr_j, exp_text);
    if ok_i && ok_j {
        if mode == MODE_BOTH && tr_i != tr_j {
            print("DIFF\t", line_s, "\ttrap interp=", gosling::trap_code_name(tr_i), " jit=", gosling::trap_code_name(tr_j), "\n");
            return;
        }
        let tag = if mode == MODE_BOTH { "both" } else if mode == MODE_JIT { "jit" } else { "interp" };
        print("OK\t", line_s, "\t", tag, "\n");
        return;
    }
    let who = if !ok_i && !ok_j { "both" } else if !ok_i { "interp" } else { "jit" };
    print("FAIL\t", line_s, "\t", who, "\twant=", exp_text, " interp=", gosling::trap_code_name(tr_i), " jit=", gosling::trap_code_name(tr_j), "\n");
}

fn check_negative_module(
    cmd:      const u8[:],
    line_s:   const u8[:],
    path:     const u8[:],
    exp_text: const u8[:],
    mode:     u8,
    limits:   gosling::SandboxLimits,
    wasm_buf: u8[>..]&,
    test_mod: gosling::Module&,
    test_ins: gosling::Instance&,
) {
    let tag = if mode == MODE_BOTH { "both" } else if mode == MODE_JIT { "jit" } else { "interp" };
    wasm_buf.clear();
    guard read_file(path, wasm_buf) else { print("FAIL\t", line_s, "\t", tag, "\tfailed to read wasm\n"); return; }
    let err = gosling::parse_module(test_mod, wasm_buf[..], limits);
    if cmd == "INV" || cmd == "MAL" {
        if err != gosling::WasmError.Ok { print("OK\t", line_s, "\t", tag, "\n"); }
        else { print("FAIL\t", line_s, "\t", tag, "\texpected ", cmd, " (", exp_text, ") got Ok\n"); }
        return;
    }
    if err != gosling::WasmError.Ok {
        print("FAIL\t", line_s, "\t", tag, "\tuninstantiable parse err: ", gosling::wasm_error_name(err), "\n");
        return;
    }
    var imp_g: gosling::Val[..64] = [];
    build_spectest_import_globals(test_mod, imp_g);
    var empty_jit = gosling::JitModule { .. };
    let tr = instantiate_and_start(test_ins, test_mod, empty_jit, false, imp_g[..], limits);
    if tr != gosling::TrapCode.None { print("OK\t", line_s, "\t", tag, "\n"); }
    else { print("FAIL\t", line_s, "\t", tag, "\texpected uninstantiable (", exp_text, ") got None\n"); }
}

fn exec_store_return_or_action(
    line_s:   const u8[:],
    is_act:   bool,
    act_ty:   const u8[:],
    mod_name: const u8[:],
    field:    const u8[:],
    args:     const gosling::Val[:],
    exps:     const ExpectedVal[:],
    mode:     u8,
    link_i:   gosling::Linker&,
    mod_i:    const gosling::Module&,
    inst_i:   gosling::Instance&,
    jit_i:    gosling::JitModule&,
    link_j:   gosling::Linker&,
    mod_j:    const gosling::Module&,
    inst_j:   gosling::Instance&,
    jit_j:    gosling::JitModule&,
    cur_si:   i64,
    cur_sj:   i64,
) {
    let si = if mod_name.len > 0 { gosling::linker_find_module(link_i, mod_name) } else { cur_si };
    let sj = if mod_name.len > 0 { gosling::linker_find_module(link_j, mod_name) } else { cur_sj };
    var res_i: gosling::Val[..32] = [];
    var res_j: gosling::Val[..32] = [];
    var tr_i = gosling::TrapCode.None;
    var tr_j = gosling::TrapCode.None;
    if act_ty == "get" {
        if mode != MODE_JIT {
            let v, ok = gosling::linker_get_global(link_i, mod_i, inst_i, si, field);
            if ok { res_i.push(v); } else { tr_i = gosling::TrapCode.InvalidGlobalIndex; }
        }
        if mode != MODE_INTERP {
            let v, ok = gosling::linker_get_global(link_j, mod_j, inst_j, sj, field);
            if ok { res_j.push(v); } else { tr_j = gosling::TrapCode.InvalidGlobalIndex; }
        }
    } else {
        if mode != MODE_JIT { tr_i = gosling::linker_call(link_i, mod_i, inst_i, jit_i, si, field, args, false, res_i); }
        if mode != MODE_INTERP { tr_j = gosling::linker_call(link_j, mod_j, inst_j, jit_j, sj, field, args, true, res_j); }
    }
    let ok_i = mode == MODE_JIT || (tr_i == gosling::TrapCode.None && (is_act || check_results(res_i[..], exps)));
    let ok_j = mode == MODE_INTERP || (tr_j == gosling::TrapCode.None && (is_act || check_results(res_j[..], exps)));
    if ok_i && ok_j {
        if mode == MODE_BOTH && !is_act && !results_bit_equal(res_i[..], res_j[..]) {
            var d: u8[>..] = [];
            d.append("interp="); format_val_list(d, res_i[..]); d.append(" jit="); format_val_list(d, res_j[..]);
            print("DIFF\t", line_s, "\t", d[..], "\n");
            return;
        }
        let tag = if mode == MODE_BOTH { "both" } else if mode == MODE_JIT { "jit" } else { "interp" };
        print("OK\t", line_s, "\t", tag, "\n");
        return;
    }
    var dbg: u8[>..] = [];
    if !ok_i {
        dbg.append("interp ");
        if tr_i != gosling::TrapCode.None { dbg.append("trap="); dbg.append(gosling::trap_code_name(tr_i)); }
        else { dbg.append("got="); format_val_list(dbg, res_i[..]); }
    }
    if !ok_j {
        if dbg.len > 0 { dbg.append("; "); }
        dbg.append("jit ");
        if tr_j != gosling::TrapCode.None { dbg.append("trap="); dbg.append(gosling::trap_code_name(tr_j)); }
        else { dbg.append("got="); format_val_list(dbg, res_j[..]); }
    }
    let who = if !ok_i && !ok_j { "both" } else if !ok_i { "interp" } else { "jit" };
    print("FAIL\t", line_s, "\t", who, "\t", dbg[..], "\n");
}

fn exec_store_trap_or_exh(
    line_s:   const u8[:],
    mod_name: const u8[:],
    field:    const u8[:],
    exp_text: const u8[:],
    args:     const gosling::Val[:],
    mode:     u8,
    link_i:   gosling::Linker&,
    mod_i:    const gosling::Module&,
    inst_i:   gosling::Instance&,
    jit_i:    gosling::JitModule&,
    link_j:   gosling::Linker&,
    mod_j:    const gosling::Module&,
    inst_j:   gosling::Instance&,
    jit_j:    gosling::JitModule&,
    cur_si:   i64,
    cur_sj:   i64,
) {
    let si = if mod_name.len > 0 { gosling::linker_find_module(link_i, mod_name) } else { cur_si };
    let sj = if mod_name.len > 0 { gosling::linker_find_module(link_j, mod_name) } else { cur_sj };
    var res_i: gosling::Val[..32] = [];
    var res_j: gosling::Val[..32] = [];
    let tr_i = if mode != MODE_JIT { gosling::linker_call(link_i, mod_i, inst_i, jit_i, si, field, args, false, res_i) } else { gosling::TrapCode.None };
    let tr_j = if mode != MODE_INTERP { gosling::linker_call(link_j, mod_j, inst_j, jit_j, sj, field, args, true, res_j) } else { gosling::TrapCode.None };
    let ok_i = mode == MODE_JIT || trap_matches_text(tr_i, exp_text);
    let ok_j = mode == MODE_INTERP || trap_matches_text(tr_j, exp_text);
    if ok_i && ok_j {
        if mode == MODE_BOTH && tr_i != tr_j {
            print("DIFF\t", line_s, "\ttrap interp=", gosling::trap_code_name(tr_i), " jit=", gosling::trap_code_name(tr_j), "\n");
            return;
        }
        let tag = if mode == MODE_BOTH { "both" } else if mode == MODE_JIT { "jit" } else { "interp" };
        print("OK\t", line_s, "\t", tag, "\n");
        return;
    }
    let who = if !ok_i && !ok_j { "both" } else if !ok_i { "interp" } else { "jit" };
    print("FAIL\t", line_s, "\t", who, "\twant=", exp_text, " interp=", gosling::trap_code_name(tr_i), " jit=", gosling::trap_code_name(tr_j), "\n");
}

fn check_store_negative_module(
    cmd:      const u8[:],
    line_s:   const u8[:],
    path:     const u8[:],
    exp_text: const u8[:],
    mode:     u8,
    limits:   gosling::SandboxLimits,
    wasm_buf: u8[>..]&,
    test_mod: gosling::Module&,
    link_i:   gosling::Linker&,
    mod_i:    gosling::Module&,
    inst_i:   gosling::Instance&,
    jit_i:    gosling::JitModule&,
    link_j:   gosling::Linker&,
    mod_j:    gosling::Module&,
    inst_j:   gosling::Instance&,
    jit_j:    gosling::JitModule&,
) {
    let tag = if mode == MODE_BOTH { "both" } else if mode == MODE_JIT { "jit" } else { "interp" };
    wasm_buf.clear();
    guard read_file(path, wasm_buf) else { print("FAIL\t", line_s, "\t", tag, "\tfailed to read wasm\n"); return; }
    let err = gosling::parse_module(test_mod, wasm_buf[..], limits, true);
    if err != gosling::WasmError.Ok {
        print("FAIL\t", line_s, "\t", tag, "\t", cmd, " parse err: ", gosling::wasm_error_name(err), "\n");
        return;
    }
    var tr_i = gosling::TrapCode.None;
    var tr_j = gosling::TrapCode.None;
    if mode != MODE_JIT { let _, t = gosling::linker_instantiate(link_i, mod_i, inst_i, jit_i, test_mod, "", false); tr_i = t; }
    if mode != MODE_INTERP { let _, t = gosling::linker_instantiate(link_j, mod_j, inst_j, jit_j, test_mod, "", true); tr_j = t; }
    let ok_i = mode == MODE_JIT || trap_matches_text(tr_i, exp_text);
    let ok_j = mode == MODE_INTERP || trap_matches_text(tr_j, exp_text);
    if ok_i && ok_j {
        if mode == MODE_BOTH && tr_i != tr_j {
            print("DIFF\t", line_s, "\ttrap interp=", gosling::trap_code_name(tr_i), " jit=", gosling::trap_code_name(tr_j), "\n");
            return;
        }
        print("OK\t", line_s, "\t", tag, "\n");
        return;
    }
    let who = if !ok_i && !ok_j { "both" } else if !ok_i { "interp" } else { "jit" };
    print("FAIL\t", line_s, "\t", who, "\twant=", exp_text, " interp=", gosling::trap_code_name(tr_i), " jit=", gosling::trap_code_name(tr_j), "\n");
}

fn run_batch(manifest_path: const u8[:], mode: u8) -> bool {
    var manifest: u8[>..] = [];
    guard read_file(manifest_path, manifest) else { print("ERROR\t0\tfailed to read manifest\n"); return false; }
    let limits = spec_sandbox_limits();
    var cur_mod = gosling::Module { .. };
    var cur_inst_i = gosling::Instance { .. };
    var cur_inst_j = gosling::Instance { .. };
    var cur_jit = gosling::JitModule { .. };
    defer gosling::jit_free(cur_jit);
    var cur_loaded = false;

    var use_linker = false;
    var link_i = gosling::Linker { .. };
    var link_j = gosling::Linker { .. };
    var lmod_i = gosling::Module { .. };
    var lmod_j = gosling::Module { .. };
    var ljit_i = gosling::JitModule { .. };
    defer gosling::jit_free(ljit_i);
    var cur_si: i64 = -1;
    var cur_sj: i64 = -1;

    var test_mod = gosling::Module { .. };
    var test_inst = gosling::Instance { .. };
    var wasm_buf:  u8[>..]            = [];
    var mod_buf:   u8[>..]            = [];
    var field_buf: u8[>..]            = [];
    var args_buf:  gosling::Val[..64] = [];
    var exps_buf:  ExpectedVal[..32]  = [];
    let tag = if mode == MODE_BOTH { "both" } else if mode == MODE_JIT { "jit" } else { "interp" };

    for raw_line in split(manifest[..], '\n') {
        let line = if raw_line.len > 0 && raw_line[raw_line.len - 1] == '\r' { raw_line[..^1] } else { raw_line };
        if line.len == 0 { continue; }
        let parts = split(line, '\t');
        guard parts.len >= 3 else { continue; }
        let cmd = parts[0];
        let line_s = parts[1];
        if cmd == "LINK_MODE" {
            use_linker = true;
            if mode != MODE_JIT { gosling::linker_init(link_i, lmod_i, cur_inst_i, ljit_i, limits, true); }
            if mode != MODE_INTERP { gosling::linker_init(link_j, lmod_j, cur_inst_j, cur_jit, limits, true); }
            cur_si = -1;
            cur_sj = -1;
            continue;
        }
        if cmd == "M" && parts.len >= 4 {
            if use_linker {
                unescape_field(parts[2], mod_buf);
                wasm_buf.clear();
                guard read_file(parts[3], wasm_buf) else { print("FAIL\t", line_s, "\t", tag, "\tfailed to read wasm\n"); continue; }
                let err = gosling::parse_module(test_mod, wasm_buf[..], limits, true);
                if err != gosling::WasmError.Ok {
                    print("FAIL\t", line_s, "\t", tag, "\tparse_module error: ", gosling::wasm_error_name(err), "\n");
                    continue;
                }
                var tr_i = gosling::TrapCode.None;
                var tr_j = gosling::TrapCode.None;
                if mode != MODE_JIT {
                    let s, t = gosling::linker_instantiate(link_i, lmod_i, cur_inst_i, ljit_i, test_mod, mod_buf[..], false);
                    tr_i = t;
                    if t == gosling::TrapCode.None { cur_si = s; }
                }
                if mode != MODE_INTERP {
                    let s, t = gosling::linker_instantiate(link_j, lmod_j, cur_inst_j, cur_jit, test_mod, mod_buf[..], true);
                    tr_j = t;
                    if t == gosling::TrapCode.None { cur_sj = s; }
                }
                if tr_i == gosling::TrapCode.None && tr_j == gosling::TrapCode.None {
                    print("OK\t", line_s, "\t", tag, "\n");
                } else {
                    print("FAIL\t", line_s, "\t", tag, "\tinstantiate interp=", gosling::trap_code_name(tr_i), " jit=", gosling::trap_code_name(tr_j), "\n");
                }
                continue;
            }
            let ok, msg = load_module_slot(cur_mod, cur_inst_i, cur_inst_j, cur_jit, wasm_buf, parts[3], mode, limits);
            cur_loaded = ok;
            if ok { print("OK\t", line_s, "\t", tag, "\n"); }
            else { print("FAIL\t", line_s, "\t", tag, "\t", msg[..], "\n"); }
        } else if cmd == "REG" && parts.len >= 4 {
            unescape_field(parts[2], field_buf);
            unescape_field(parts[3], mod_buf);
            var ok_i = true;
            var ok_j = true;
            if mode != MODE_JIT {
                let si = if mod_buf.len > 0 { gosling::linker_find_module(link_i, mod_buf[..]) } else { cur_si };
                ok_i = gosling::linker_register(link_i, si, field_buf[..]);
            }
            if mode != MODE_INTERP {
                let sj = if mod_buf.len > 0 { gosling::linker_find_module(link_j, mod_buf[..]) } else { cur_sj };
                ok_j = gosling::linker_register(link_j, sj, field_buf[..]);
            }
            if ok_i && ok_j { print("OK\t", line_s, "\t", tag, "\n"); }
            else { print("FAIL\t", line_s, "\t", tag, "\tregister failed\n"); }
        } else if cmd == "MODDEF" && parts.len >= 3 {
            wasm_buf.clear();
            guard read_file(parts[2], wasm_buf) else { print("FAIL\t", line_s, "\t", tag, "\tfailed to read wasm\n"); continue; }
            var def_limits = limits;
            def_limits.max_memory_pages = 0xFFFFFFFF;
            def_limits.max_table_elements = 0xFFFFFFFF;
            let err = gosling::parse_module(test_mod, wasm_buf[..], def_limits, true);
            if err == gosling::WasmError.Ok { print("OK\t", line_s, "\t", tag, "\n"); }
            else { print("FAIL\t", line_s, "\t", tag, "\tparse_module error: ", gosling::wasm_error_name(err), "\n"); }
        } else if cmd == "INV" || cmd == "MAL" || cmd == "UNINST" || cmd == "UNLINK" {
            let txt: const u8[:] = if parts.len >= 4 { parts[3] } else { "" };
            if use_linker && (cmd == "UNINST" || cmd == "UNLINK") {
                check_store_negative_module(
                    cmd, line_s, parts[2], txt, mode, limits, wasm_buf, test_mod,
                    link_i, lmod_i, cur_inst_i, ljit_i, link_j, lmod_j, cur_inst_j, cur_jit,
                );
            } else {
                check_negative_module(cmd, line_s, parts[2], txt, mode, limits, wasm_buf, test_mod, test_inst);
            }
        } else if (cmd == "RET" || cmd == "ACT") && parts.len >= 7 {
            unescape_field(parts[3], mod_buf);
            unescape_field(parts[4], field_buf);
            let nargs, ok_na = parse_int(parts[5], 10);
            guard ok_na && nargs >= 0 && 6 + nargs < parts.len else { continue; }
            args_buf.clear();
            var pok = true;
            for i in nargs {
                let v, ov = parse_val_arg(parts[6 + i]);
                if !ov || args_buf.len >= args_buf.cap { pok = false; break; }
                args_buf.push(v);
            }
            let nexps, ok_ne = parse_int(parts[6 + nargs], 10);
            guard pok && ok_ne && nexps >= 0 && 7 + nargs + nexps <= parts.len else {
                print("FAIL\t", line_s, "\t", tag, "\tmanifest parse error\n");
                continue;
            }
            exps_buf.clear();
            for i in nexps {
                let ev, oe = parse_expected_val(parts[7 + nargs + i]);
                if !oe || exps_buf.len >= exps_buf.cap { pok = false; break; }
                exps_buf.push(ev);
            }
            guard pok else { print("FAIL\t", line_s, "\t", tag, "\texpected parse error\n"); continue; }
            if use_linker {
                exec_store_return_or_action(
                    line_s, cmd == "ACT", parts[2], mod_buf[..], field_buf[..], args_buf[..], exps_buf[..],
                    mode, link_i, lmod_i, cur_inst_i, ljit_i, link_j, lmod_j, cur_inst_j, cur_jit, cur_si, cur_sj,
                );
            } else {
                guard cur_loaded else { print("FAIL\t", line_s, "\t", tag, "\tno loaded module\n"); continue; }
                exec_return_or_action(
                    line_s, cmd == "ACT", parts[2], field_buf[..], args_buf[..], exps_buf[..],
                    mode, cur_mod, cur_inst_i, cur_inst_j, cur_jit,
                );
            }
        } else if (cmd == "TRAP" || cmd == "EXH") && parts.len >= 6 {
            unescape_field(parts[2], mod_buf);
            unescape_field(parts[3], field_buf);
            let nargs, ok_na = parse_int(parts[5], 10);
            guard ok_na && nargs >= 0 && 6 + nargs <= parts.len else { continue; }
            args_buf.clear();
            var pok = true;
            for i in nargs {
                let v, ov = parse_val_arg(parts[6 + i]);
                if !ov || args_buf.len >= args_buf.cap { pok = false; break; }
                args_buf.push(v);
            }
            guard pok else { print("FAIL\t", line_s, "\t", tag, "\ttrap arg parse error\n"); continue; }
            if use_linker {
                exec_store_trap_or_exh(
                    line_s, mod_buf[..], field_buf[..], parts[4], args_buf[..], mode,
                    link_i, lmod_i, cur_inst_i, ljit_i, link_j, lmod_j, cur_inst_j, cur_jit, cur_si, cur_sj,
                );
            } else {
                guard cur_loaded else { print("FAIL\t", line_s, "\t", tag, "\tno loaded module\n"); continue; }
                exec_trap_or_exh(line_s, field_buf[..], parts[4], args_buf[..], mode, cur_mod, cur_inst_i, cur_inst_j, cur_jit);
            }
        }
    }
    return true;
}

fn main() {
    let argv = args();
    if argv.len <= 1 {
        print("usage: spec_runner --mode <interp|jit|both> --batch <manifest>\n");
        return;
    }
    var mode:       u8                 = MODE_BOTH;
    var batch_path: const u8[:]        = "";
    var wasm_path:  const u8[:]        = "";
    var cmd_name:   const u8[:]        = "";
    var field_name: const u8[:]        = "";
    var text_msg:   const u8[:]        = "";
    var cli_args:   gosling::Val[..64] = [];
    var cli_exps:   ExpectedVal[..32]  = [];

    var i: i64 = 1;
    while i < argv.len {
        let a = argv[i];
        if a == "--interp" { mode = MODE_INTERP; i += 1; }
        else if a == "--jit" { mode = MODE_JIT; i += 1; }
        else if a == "--both" { mode = MODE_BOTH; i += 1; }
        else if a == "--mode" && i + 1 < argv.len {
            let m = argv[i + 1];
            if m == "interp" { mode = MODE_INTERP; } else if m == "jit" { mode = MODE_JIT; } else if m == "both" { mode = MODE_BOTH; }
            i += 2;
        } else if a == "--batch" && i + 1 < argv.len { batch_path = argv[i + 1]; i += 2; }
        else if a == "--wasm" && i + 1 < argv.len { wasm_path = argv[i + 1]; i += 2; }
        else if a == "--cmd" && i + 1 < argv.len { cmd_name = argv[i + 1]; i += 2; }
        else if a == "--field" && i + 1 < argv.len { field_name = argv[i + 1]; i += 2; }
        else if a == "--text" && i + 1 < argv.len { text_msg = argv[i + 1]; i += 2; }
        else if a == "--arg" && i + 1 < argv.len {
            let v, ok = parse_val_arg(argv[i + 1]);
            if ok && cli_args.len < cli_args.cap { cli_args.push(v); }
            i += 2;
        } else if a == "--exp" && i + 1 < argv.len {
            let ev, ok = parse_expected_val(argv[i + 1]);
            if ok && cli_exps.len < cli_exps.cap { cli_exps.push(ev); }
            i += 2;
        } else { i += 1; }
    }
    if batch_path.len > 0 { let _ = run_batch(batch_path, mode); return; }
    guard wasm_path.len > 0 && cmd_name.len > 0 else { print("ERROR\t0\tmissing --batch or --wasm/--cmd\n"); return; }

    let limits = spec_sandbox_limits();
    var wasm_buf: u8[>..] = [];
    var mod = gosling::Module { .. };
    var inst_i = gosling::Instance { .. };
    var inst_j = gosling::Instance { .. };
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);
    if cmd_name == "assert_invalid" || cmd_name == "assert_malformed" || cmd_name == "assert_uninstantiable" {
        let tag = if cmd_name == "assert_invalid" { "INV" } else if cmd_name == "assert_malformed" { "MAL" } else { "UNINST" };
        check_negative_module(tag, "1", wasm_path, text_msg, mode, limits, wasm_buf, mod, inst_i);
        return;
    }
    let ok, msg = load_module_slot(mod, inst_i, inst_j, jit, wasm_buf, wasm_path, mode, limits);
    guard ok else { print("FAIL\t1\tboth\t", msg[..], "\n"); return; }
    if cmd_name == "assert_return" || cmd_name == "invoke" {
        exec_return_or_action("1", cmd_name == "invoke", "invoke", field_name, cli_args[..], cli_exps[..], mode, mod, inst_i, inst_j, jit);
    } else if cmd_name == "assert_trap" || cmd_name == "assert_exhaustion" {
        let txt = if cmd_name == "assert_exhaustion" { "call stack exhausted" } else { text_msg };
        exec_trap_or_exh("1", field_name, txt, cli_args[..], mode, mod, inst_i, inst_j, jit);
    }
}
