// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly Register-Machine IR interpreter and sandbox execution state.
// Implements W3C WebAssembly 1.0/2.0 with block fuel metering, unboxed u64 register frames,
// and u64 effective memory bounds checks.
namespace gosling;

import std;
import binary;
import core;
import .types;
import .leb128;
import .opcodes;
import .ir;
import .memory;
import .table;
import .stack;
import .module;
import .validate;
import .wasi;

const RUN_DONE:            u8 = 0;
const RUN_TRAP:            u8 = 1;
const RUN_COLD:            u8 = 2;
const RUN_GROW_REGS:       u8 = 3;
const RUN_INIT_REF_LOCALS: u8 = 4;

// Mutable sandbox execution state, decoupled from the immutable validated `Module` blueprint.
root struct Instance {
    limits:          SandboxLimits      = SandboxLimits { .. },
    mem:             Memory             = Memory { .. },
    tbl:             Table              = Table { .. },
    globals:         u64[>..]           = [],
    regs:            u64[>..]           = [],
    v128_hi:         u64[>..]           = [],
    fast_frames:     FastCallFrame[>..] = [],
    data_dropped:    bool[>..]          = [],
    elem_dropped:    bool[>..]          = [],
    vs:              ValueStack         = ValueStack { .. },
    cs:              ControlStack       = ControlStack { .. },
    call_stack:      CallStack          = CallStack { .. },
    locals:          LocalStorage       = LocalStorage { .. },
    wasi:            WasiContext        = WasiContext { .. },
    fuel_remaining:  u64                = 0,
    fuel_enabled:    bool               = true,
    is_instantiated: bool               = false,
}

// Truncated-toward-zero signed 32-bit division and remainder (W3C Wasm Section 4.3.2).
// Computed via unsigned magnitudes because Goose `%` is Euclidean.
inline fn wasm_div_rem_i32_s(a: i32, b: i32) -> i32, i32 {
    let neg_a = a < 0;
    let neg_b = b < 0;
    let ua: u32 = if neg_a { 0 - (a as! u32) } else { a as! u32 };
    let ub: u32 = if neg_b { 0 - (b as! u32) } else { b as! u32 };
    let uq = ua / ub;
    let ur = ua % ub;
    let q = if neg_a != neg_b { (0 - uq) as! i32 } else { uq as! i32 };
    let r = if neg_a { (0 - ur) as! i32 } else { ur as! i32 };
    return q, r;
}

// Truncated-toward-zero signed 64-bit division and remainder (W3C Wasm Section 4.3.2).
inline fn wasm_div_rem_i64_s(a: i64, b: i64) -> i64, i64 {
    let neg_a = a < 0;
    let neg_b = b < 0;
    let ua: u64 = if neg_a { 0 - (a as! u64) } else { a as! u64 };
    let ub: u64 = if neg_b { 0 - (b as! u64) } else { b as! u64 };
    let uq = ua / ub;
    let ur = ua % ub;
    let q = if neg_a != neg_b { (0 - uq) as! i64 } else { uq as! i64 };
    let r = if neg_a { (0 - ur) as! i64 } else { ur as! i64 };
    return q, r;
}

inline fn trunc_status_to_trap(rc: i32) -> TrapCode {
    if rc == 1 { return TrapCode.InvalidConversionToInteger; }
    return TrapCode.IntegerOverflow;
}

inline fn charge_fuel(fuel: u64&, cost: u8, fuel_on: bool) -> bool {
    if !fuel_on { return true; }
    let c: u64 = cost;
    if fuel < c {
        fuel = 0;
        return false;
    }
    fuel -= c;
    return true;
}

// Hot register-machine IR loop operating strictly on plain slices and local scalars.
// Uses a 256-slot active frame slice `fregs` with `u8` register indices so Goose BCE
// elides 100% of register bounds checks, and overflow-free 1-comparison `i64` memory checks.
fn run_ir_loop(
    ir:         const IrInstr[:],
    consts:     const u64[:],
    funcs:      const FunctionBody[:],
    br_tables:  const BrTableDesc[:],
    br_targets: const u32[:],
    regs:       u64[:],
    frames:     FastCallFrame[:],
    globals:    u64[:],
    mem:        u8[:],
    pc:         i64&,
    fp:         i64&,
    csp:        i64&,
    fuel:       u64&,
    fuel_on:    bool,
) -> TrapCode, u8 {
    var lpc = pc;
    var lfp = fp;
    var lcsp = csp;
    var lfuel: u64 = if fuel_on { fuel } else { 0x7FFFFFFFFFFFFFFF };
    guard consts.len >= 256 else {
        return TrapCode.InvalidTypeIndex, RUN_TRAP;
    }
    let c256 = consts[0..256];

    while true {
        let cur_fp = lfp;
        guard cur_fp >= 0 && cur_fp <= regs.len - MAX_FRAME_SLOTS else {
            pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; }
            return TrapCode.ValueStackExhausted, RUN_TRAP;
        }
        let fregs = regs[cur_fp..cur_fp + MAX_FRAME_SLOTS];

        while lpc >= 0 && lpc < ir.len {
            let ins = ir[lpc];
            lpc += 1;

            match ins.op {
                Nop => {},
                TrapUnreach => {
                    pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; }
                    return TrapCode.Unreachable, RUN_TRAP;
                },

                // ---- Control flow & fused compare-and-branch -------------------
                Br => {
                    let c: u64 = ins.r0;
                    if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                    lfuel -= c;
                    lpc = ins.imm;
                },
                BrIf => {
                    if (fregs[ins.r1] as! u32) != 0 {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfZero => {
                    if (fregs[ins.r1] as! u32) == 0 {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32Eq => {
                    if (fregs[ins.r1] as! u32) == (fregs[ins.r2] as! u32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32Ne => {
                    if (fregs[ins.r1] as! u32) != (fregs[ins.r2] as! u32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32LtS => {
                    if ((fregs[ins.r1] as! u32) as! i32) < ((fregs[ins.r2] as! u32) as! i32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32LtU => {
                    if (fregs[ins.r1] as! u32) < (fregs[ins.r2] as! u32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32GtS => {
                    if ((fregs[ins.r1] as! u32) as! i32) > ((fregs[ins.r2] as! u32) as! i32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32GtU => {
                    if (fregs[ins.r1] as! u32) > (fregs[ins.r2] as! u32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32LeS => {
                    if ((fregs[ins.r1] as! u32) as! i32) <= ((fregs[ins.r2] as! u32) as! i32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32LeU => {
                    if (fregs[ins.r1] as! u32) <= (fregs[ins.r2] as! u32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32GeS => {
                    if ((fregs[ins.r1] as! u32) as! i32) >= ((fregs[ins.r2] as! u32) as! i32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32GeU => {
                    if (fregs[ins.r1] as! u32) >= (fregs[ins.r2] as! u32) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32EqImm => {
                    let imm_s: i32 = ins.r2 as! i8;
                    if ((fregs[ins.r1] as! u32) as! i32) == imm_s {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32NeImm => {
                    let imm_s: i32 = ins.r2 as! i8;
                    if ((fregs[ins.r1] as! u32) as! i32) != imm_s {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32LtSImm => {
                    let imm_s: i32 = ins.r2 as! i8;
                    if ((fregs[ins.r1] as! u32) as! i32) < imm_s {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32LtUImm => {
                    let imm_u: u32 = ins.r2;
                    if (fregs[ins.r1] as! u32) < imm_u {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32GtSImm => {
                    let imm_s: i32 = ins.r2 as! i8;
                    if ((fregs[ins.r1] as! u32) as! i32) > imm_s {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32GtUImm => {
                    let imm_u: u32 = ins.r2;
                    if (fregs[ins.r1] as! u32) > imm_u {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32LeSImm => {
                    let imm_s: i32 = ins.r2 as! i8;
                    if ((fregs[ins.r1] as! u32) as! i32) <= imm_s {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32LeUImm => {
                    let imm_u: u32 = ins.r2;
                    if (fregs[ins.r1] as! u32) <= imm_u {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32GeSImm => {
                    let imm_s: i32 = ins.r2 as! i8;
                    if ((fregs[ins.r1] as! u32) as! i32) >= imm_s {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfI32GeUImm => {
                    let imm_u: u32 = ins.r2;
                    if (fregs[ins.r1] as! u32) >= imm_u {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfF64Lt => {
                    if binary::f64_of_bits(fregs[ins.r1]) < binary::f64_of_bits(fregs[ins.r2]) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfF64Gt => {
                    if binary::f64_of_bits(fregs[ins.r1]) > binary::f64_of_bits(fregs[ins.r2]) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfF64Le => {
                    if binary::f64_of_bits(fregs[ins.r1]) <= binary::f64_of_bits(fregs[ins.r2]) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfF64Ge => {
                    if binary::f64_of_bits(fregs[ins.r1]) >= binary::f64_of_bits(fregs[ins.r2]) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfNotF64Lt => {
                    if !(binary::f64_of_bits(fregs[ins.r1]) < binary::f64_of_bits(fregs[ins.r2])) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfNotF64Gt => {
                    if !(binary::f64_of_bits(fregs[ins.r1]) > binary::f64_of_bits(fregs[ins.r2])) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfNotF64Le => {
                    if !(binary::f64_of_bits(fregs[ins.r1]) <= binary::f64_of_bits(fregs[ins.r2])) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfNotF64Ge => {
                    if !(binary::f64_of_bits(fregs[ins.r1]) >= binary::f64_of_bits(fregs[ins.r2])) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfF64LtConst => {
                    if binary::f64_of_bits(fregs[ins.r1]) < binary::f64_of_bits(c256[ins.r2]) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfF64GtConst => {
                    if binary::f64_of_bits(fregs[ins.r1]) > binary::f64_of_bits(c256[ins.r2]) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfF64LeConst => {
                    if binary::f64_of_bits(fregs[ins.r1]) <= binary::f64_of_bits(c256[ins.r2]) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfF64GeConst => {
                    if binary::f64_of_bits(fregs[ins.r1]) >= binary::f64_of_bits(c256[ins.r2]) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfNotF64LtConst => {
                    if !(binary::f64_of_bits(fregs[ins.r1]) < binary::f64_of_bits(c256[ins.r2])) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfNotF64GtConst => {
                    if !(binary::f64_of_bits(fregs[ins.r1]) > binary::f64_of_bits(c256[ins.r2])) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfNotF64LeConst => {
                    if !(binary::f64_of_bits(fregs[ins.r1]) <= binary::f64_of_bits(c256[ins.r2])) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                BrIfNotF64GeConst => {
                    if !(binary::f64_of_bits(fregs[ins.r1]) >= binary::f64_of_bits(c256[ins.r2])) {
                        let c: u64 = ins.r0;
                        if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                I32AddBrIfLeS => {
                    let nv = (fregs[ins.r0] as! u32) + (fregs[ins.r1] as! u32);
                    fregs[ins.r0] = nv;
                    if (nv as! i32) <= ((fregs[ins.r2] as! u32) as! i32) {
                        if lfuel < 4 { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= 4;
                        lpc = ins.imm;
                    }
                },
                I32AddBrIfLtS => {
                    let nv = (fregs[ins.r0] as! u32) + (fregs[ins.r1] as! u32);
                    fregs[ins.r0] = nv;
                    if (nv as! i32) < ((fregs[ins.r2] as! u32) as! i32) {
                        if lfuel < 4 { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= 4;
                        lpc = ins.imm;
                    }
                },
                I32AddBrIfLeU => {
                    let nv = (fregs[ins.r0] as! u32) + (fregs[ins.r1] as! u32);
                    fregs[ins.r0] = nv;
                    if nv <= (fregs[ins.r2] as! u32) {
                        if lfuel < 4 { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= 4;
                        lpc = ins.imm;
                    }
                },
                I32AddBrIfLtU => {
                    let nv = (fregs[ins.r0] as! u32) + (fregs[ins.r1] as! u32);
                    fregs[ins.r0] = nv;
                    if nv < (fregs[ins.r2] as! u32) {
                        if lfuel < 4 { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= 4;
                        lpc = ins.imm;
                    }
                },
                I32AddBrIfNe => {
                    let nv = (fregs[ins.r0] as! u32) + (fregs[ins.r1] as! u32);
                    fregs[ins.r0] = nv;
                    if nv != (fregs[ins.r2] as! u32) {
                        if lfuel < 4 { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= 4;
                        lpc = ins.imm;
                    }
                },
                I32IncBrIfLtS => {
                    let nv = (fregs[ins.r0] as! u32) + 1;
                    fregs[ins.r0] = nv;
                    if (nv as! i32) < ((fregs[ins.r1] as! u32) as! i32) {
                        let c: u64 = ins.r2;
                        if lfuel < c { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                I32IncBrIfLeS => {
                    let nv = (fregs[ins.r0] as! u32) + 1;
                    fregs[ins.r0] = nv;
                    if (nv as! i32) <= ((fregs[ins.r1] as! u32) as! i32) {
                        let c: u64 = ins.r2;
                        if lfuel < c { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                I32IncBrIfLtU => {
                    let nv = (fregs[ins.r0] as! u32) + 1;
                    fregs[ins.r0] = nv;
                    if nv < (fregs[ins.r1] as! u32) {
                        let c: u64 = ins.r2;
                        if lfuel < c { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                I32IncBrIfLeU => {
                    let nv = (fregs[ins.r0] as! u32) + 1;
                    fregs[ins.r0] = nv;
                    if nv <= (fregs[ins.r1] as! u32) {
                        let c: u64 = ins.r2;
                        if lfuel < c { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                I32IncBrIfNe => {
                    let nv = (fregs[ins.r0] as! u32) + 1;
                    fregs[ins.r0] = nv;
                    if nv != (fregs[ins.r1] as! u32) {
                        let c: u64 = ins.r2;
                        if lfuel < c { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                I32AddImmBrIfNe => {
                    let step: u32 = ins.r2;
                    let nv = (fregs[ins.r0] as! u32) + step;
                    fregs[ins.r0] = nv;
                    if nv != (fregs[ins.r1] as! u32) {
                        if lfuel < 4 { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= 4;
                        lpc = ins.imm;
                    }
                },
                I32DecBrIf => {
                    let nv = (fregs[ins.r0] as! u32) - 1;
                    fregs[ins.r0] = nv;
                    if nv != 0 {
                        let c: u64 = ins.r1;
                        if lfuel < c { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= c;
                        lpc = ins.imm;
                    }
                },
                F64AddBrIfGtConst => {
                    if (binary::f64_of_bits(fregs[ins.r0]) + binary::f64_of_bits(fregs[ins.r1]))
                        > binary::f64_of_bits(c256[ins.r2])
                    {
                        if lfuel < 2 { pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                        lfuel -= 2;
                        lpc = ins.imm;
                    }
                },
                BrTable => {
                    let c: u64 = ins.r0;
                    if lfuel < c { pc = lpc; fp = lfp; csp = lcsp; fuel = 0; return TrapCode.OutOfFuel, RUN_TRAP; }
                    lfuel -= c;
                    let desc = br_tables[ins.imm];
                    let idx = fregs[ins.r1] as! u32;
                    let st_i:  i64 = desc.start;
                    let idx_i: i64 = idx;
                    let def_i: i64 = desc.default_pc;
                    let slot = if idx < desc.count { st_i + idx_i } else { def_i };
                    lpc = br_targets[slot];
                },

                // ---- Calls & returns -------------------------------------------
                CallInternal => {
                    let c: u64 = ins.r1;
                    if lfuel < c {
                        pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0;
                        return TrapCode.OutOfFuel, RUN_TRAP;
                    }
                    lfuel -= c;
                    guard lcsp >= 0 && lcsp < frames.len else {
                        pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                        return TrapCode.CallStackExhausted, RUN_TRAP;
                    }
                    let callee = funcs[ins.imm];
                    let r0_i: i64 = ins.r0;
                    let new_fp = cur_fp + r0_i;
                    guard new_fp >= 0 && new_fp <= regs.len - MAX_FRAME_SLOTS else {
                        pc = lpc - 1; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                        return TrapCode.None, RUN_GROW_REGS;
                    }
                    frames[lcsp] = FastCallFrame {
                        return_pc: lpc as! u32,
                        prev_fp:   cur_fp as! u32,
                        ret_slot:  ins.r0,
                    };
                    lcsp += 1;
                    lfp = new_fp;
                    lpc = callee.ir_start;
                    if callee.non_param_locals > 0 {
                        if callee.has_ref_locals {
                            pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; }
                            return TrapCode.None, RUN_INIT_REF_LOCALS;
                        }
                        let cfregs = regs[new_fp..new_fp + MAX_FRAME_SLOTS];
                        let l_base: i64 = callee.param_count;
                        let l_cnt:  i64 = callee.non_param_locals;
                        let l_end = l_base + l_cnt;
                        if l_base >= 0 && l_end <= MAX_FRAME_SLOTS {
                            for idx in l_base..l_end {
                                cfregs[idx] = 0;
                            }
                        }
                    }
                    break;
                },
                Ret0 => {
                    let c: u64 = ins.r2;
                    if lfuel < c {
                        pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0;
                        return TrapCode.OutOfFuel, RUN_TRAP;
                    }
                    lfuel -= c;
                    if lcsp <= 0 {
                        pc = lpc; fp = cur_fp; csp = 0; if fuel_on { fuel = lfuel; }
                        return TrapCode.None, RUN_DONE;
                    }
                    lcsp -= 1;
                    guard lcsp < frames.len else {
                        pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                        return TrapCode.CallStackExhausted, RUN_TRAP;
                    }
                    let cf = frames[lcsp];
                    lfp = cf.prev_fp;
                    lpc = cf.return_pc;
                    break;
                },
                Ret1 => {
                    let c: u64 = ins.r2;
                    if lfuel < c {
                        pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0;
                        return TrapCode.OutOfFuel, RUN_TRAP;
                    }
                    lfuel -= c;
                    let rv = fregs[ins.r1];
                    if lcsp <= 0 {
                        fregs[0] = rv;
                        pc = lpc; fp = cur_fp; csp = 0; if fuel_on { fuel = lfuel; }
                        return TrapCode.None, RUN_DONE;
                    }
                    lcsp -= 1;
                    guard lcsp < frames.len else {
                        pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                        return TrapCode.CallStackExhausted, RUN_TRAP;
                    }
                    let cf = frames[lcsp];
                    let prev_fp: i64 = cf.prev_fp;
                    guard prev_fp >= 0 && prev_fp <= regs.len - MAX_FRAME_SLOTS else {
                        pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                        return TrapCode.ValueStackExhausted, RUN_TRAP;
                    }
                    let pfregs = regs[prev_fp..prev_fp + MAX_FRAME_SLOTS];
                    pfregs[cf.ret_slot] = rv;
                    lfp = prev_fp;
                    lpc = cf.return_pc;
                    break;
                },
                RetI32Add => {
                    let c: u64 = ins.r2;
                    if lfuel < c {
                        pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0;
                        return TrapCode.OutOfFuel, RUN_TRAP;
                    }
                    lfuel -= c;
                    let rv: u64 = (fregs[ins.r0] as! u32) + (fregs[ins.r1] as! u32);
                    if lcsp <= 0 {
                        fregs[0] = rv;
                        pc = lpc; fp = cur_fp; csp = 0; if fuel_on { fuel = lfuel; }
                        return TrapCode.None, RUN_DONE;
                    }
                    lcsp -= 1;
                    guard lcsp < frames.len else {
                        pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                        return TrapCode.CallStackExhausted, RUN_TRAP;
                    }
                    let cf = frames[lcsp];
                    let prev_fp: i64 = cf.prev_fp;
                    guard prev_fp >= 0 && prev_fp <= regs.len - MAX_FRAME_SLOTS else {
                        pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                        return TrapCode.ValueStackExhausted, RUN_TRAP;
                    }
                    let pfregs = regs[prev_fp..prev_fp + MAX_FRAME_SLOTS];
                    pfregs[cf.ret_slot] = rv;
                    lfp = prev_fp;
                    lpc = cf.return_pc;
                    break;
                },
                RetN => {
                    let c: u64 = ins.r2;
                    if lfuel < c {
                        pc = lpc; fp = cur_fp; csp = lcsp; fuel = 0;
                        return TrapCode.OutOfFuel, RUN_TRAP;
                    }
                    lfuel -= c;
                    let cnt:  i64 = ins.r0;
                    let r1_i: i64 = ins.r1;
                    let src = cur_fp + r1_i;
                    if lcsp <= 0 {
                        for j in cnt { regs[j] = regs[src + j]; }
                        pc = lpc; fp = cur_fp; csp = 0; if fuel_on { fuel = lfuel; }
                        return TrapCode.None, RUN_DONE;
                    }
                    lcsp -= 1;
                    guard lcsp < frames.len else {
                        pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                        return TrapCode.CallStackExhausted, RUN_TRAP;
                    }
                    let cf = frames[lcsp];
                    let prev_fp: i64 = cf.prev_fp;
                    let rs_i:    i64 = cf.ret_slot;
                    let dst = prev_fp + rs_i;
                    for j in cnt { regs[dst + j] = regs[src + j]; }
                    lfp = prev_fp;
                    lpc = cf.return_pc;
                    break;
                },

                // ---- Moves, constants, globals, select, references -------------
                Mov => { fregs[ins.r0] = fregs[ins.r1]; },
                ConstU32 => { fregs[ins.r0] = ins.imm; },
                Const64 => { fregs[ins.r0] = consts[ins.imm]; },
                Select => {
                    let rc = ins.imm as! u8;
                    let c = fregs[rc] as! u32;
                    let v1 = fregs[ins.r1];
                    let v2 = fregs[ins.r2];
                    fregs[ins.r0] = if c != 0 { v1 } else { v2 };
                },
                GlobalGet => { fregs[ins.r0] = globals[ins.imm]; },
                GlobalSet => { globals[ins.imm] = fregs[ins.r1]; },
                RefNull => { fregs[ins.r0] = REF_NULL_BITS; },
                RefIsNull => {
                    let v = fregs[ins.r1] as! u32;
                    fregs[ins.r0] = if v == (REF_NULL_BITS as! u32) { 1 } else { 0 };
                },
                RefFunc => { fregs[ins.r0] = ins.imm; },

                // ---- Linear memory loads & stores (1-cmp BCE-elided 64-bit checks) -
                I32Load => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 4 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 4];
                    fregs[ins.r0] = (s[0]) | ((s[1] as u32) << 8) | ((s[2] as u32) << 16) | ((s[3] as u32) << 24);
                },
                I32LoadAdd => {
                    let eff: i64 = (fregs[ins.r1] as! u32) + ins.imm;
                    guard eff >= 0 && eff <= mem.len - 4 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 4];
                    fregs[ins.r0] = (s[0]) | ((s[1] as u32) << 8) | ((s[2] as u32) << 16) | ((s[3] as u32) << 24);
                },
                I64Load => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 8 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 8];
                    fregs[ins.r0] = (s[0]) | ((s[1] as u64) << 8) | ((s[2] as u64) << 16) | ((s[3] as u64) << 24)
                        | ((s[4] as u64) << 32) | ((s[5] as u64) << 40) | ((s[6] as u64) << 48) | ((s[7] as u64) << 56);
                },
                F32Load => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 4 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 4];
                    fregs[ins.r0] = (s[0]) | ((s[1] as u32) << 8) | ((s[2] as u32) << 16) | ((s[3] as u32) << 24);
                },
                F64Load => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 8 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 8];
                    fregs[ins.r0] = (s[0]) | ((s[1] as u64) << 8) | ((s[2] as u64) << 16) | ((s[3] as u64) << 24)
                        | ((s[4] as u64) << 32) | ((s[5] as u64) << 40) | ((s[6] as u64) << 48) | ((s[7] as u64) << 56);
                },
                I32Load8S => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s: i32 = mem[eff] as! i8;
                    fregs[ins.r0] = s as! u32;
                },
                I32Load8U => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    fregs[ins.r0] = mem[eff];
                },
                I32Load8UAdd => {
                    let eff: i64 = (fregs[ins.r1] as! u32) + ins.imm;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    fregs[ins.r0] = mem[eff];
                },
                I32Load16S => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 2 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 2];
                    let u: u16 = (s[0]) | ((s[1] as u16) << 8);
                    let v: i32 = u as! i16;
                    fregs[ins.r0] = v as! u32;
                },
                I32Load16U => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 2 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 2];
                    fregs[ins.r0] = (s[0]) | ((s[1] as u16) << 8);
                },
                I64Load8S => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s: i64 = mem[eff] as! i8;
                    fregs[ins.r0] = s as! u64;
                },
                I64Load8U => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    fregs[ins.r0] = mem[eff];
                },
                I64Load16S => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 2 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 2];
                    let u: u16 = (s[0]) | ((s[1] as u16) << 8);
                    let v: i64 = u as! i16;
                    fregs[ins.r0] = v as! u64;
                },
                I64Load16U => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 2 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 2];
                    fregs[ins.r0] = (s[0]) | ((s[1] as u16) << 8);
                },
                I64Load32S => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 4 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 4];
                    let u: u32 = (s[0]) | ((s[1] as u32) << 8) | ((s[2] as u32) << 16) | ((s[3] as u32) << 24);
                    let v: i64 = u as! i32;
                    fregs[ins.r0] = v as! u64;
                },
                I64Load32U => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 4 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let s = mem[eff..eff + 4];
                    fregs[ins.r0] = (s[0]) | ((s[1] as u32) << 8) | ((s[2] as u32) << 16) | ((s[3] as u32) << 24);
                },
                I32Store => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 4 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let v = fregs[ins.r2] as! u32;
                    let s = mem[eff..eff + 4];
                    s[0] = (v & 0xFF) as! u8;
                    s[1] = ((v >> 8) & 0xFF) as! u8;
                    s[2] = ((v >> 16) & 0xFF) as! u8;
                    s[3] = ((v >> 24) & 0xFF) as! u8;
                },
                I32StoreAdd => {
                    let eff: i64 = (fregs[ins.r1] as! u32) + ins.imm;
                    guard eff >= 0 && eff <= mem.len - 4 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let v = fregs[ins.r2] as! u32;
                    let s = mem[eff..eff + 4];
                    s[0] = (v & 0xFF) as! u8;
                    s[1] = ((v >> 8) & 0xFF) as! u8;
                    s[2] = ((v >> 16) & 0xFF) as! u8;
                    s[3] = ((v >> 24) & 0xFF) as! u8;
                },
                I64Store => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 8 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let v = fregs[ins.r2];
                    let s = mem[eff..eff + 8];
                    s[0] = (v & 0xFF) as! u8;
                    s[1] = ((v >> 8) & 0xFF) as! u8;
                    s[2] = ((v >> 16) & 0xFF) as! u8;
                    s[3] = ((v >> 24) & 0xFF) as! u8;
                    s[4] = ((v >> 32) & 0xFF) as! u8;
                    s[5] = ((v >> 40) & 0xFF) as! u8;
                    s[6] = ((v >> 48) & 0xFF) as! u8;
                    s[7] = ((v >> 56) & 0xFF) as! u8;
                },
                I32Store8 => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    mem[eff] = (fregs[ins.r2] & 0xFF) as! u8;
                },
                I32Store8Imm => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    mem[eff] = ins.r0;
                },
                I32Store8ImmAdd => {
                    let eff: i64 = (fregs[ins.r1] as! u32) + ins.imm;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    mem[eff] = ins.r0;
                },
                I32Store16 => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 2 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let v = fregs[ins.r2];
                    let s = mem[eff..eff + 2];
                    s[0] = (v & 0xFF) as! u8;
                    s[1] = ((v >> 8) & 0xFF) as! u8;
                },
                I64Store8 => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff < mem.len else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    mem[eff] = (fregs[ins.r2] & 0xFF) as! u8;
                },
                I64Store16 => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 2 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let v = fregs[ins.r2];
                    let s = mem[eff..eff + 2];
                    s[0] = (v & 0xFF) as! u8;
                    s[1] = ((v >> 8) & 0xFF) as! u8;
                },
                I64Store32 => {
                    let base: i64 = fregs[ins.r1] as! u32;
                    let off:  i64 = ins.imm;
                    let eff = base + off;
                    guard eff >= 0 && eff <= mem.len - 4 else { pc = lpc; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.MemoryOutOfBounds, RUN_TRAP; }
                    let v = fregs[ins.r2] as! u32;
                    let s = mem[eff..eff + 4];
                    s[0] = (v & 0xFF) as! u8;
                    s[1] = ((v >> 8) & 0xFF) as! u8;
                    s[2] = ((v >> 16) & 0xFF) as! u8;
                    s[3] = ((v >> 24) & 0xFF) as! u8;
                },
                MemorySize => { fregs[ins.r0] = (mem.len as! u64) >> 16; },

                // ---- i32 ALU & comparisons -------------------------------------
                I32Add => { fregs[ins.r0] = (fregs[ins.r1] as! u32) + (fregs[ins.r2] as! u32); },
                I32Sub => { fregs[ins.r0] = (fregs[ins.r1] as! u32) - (fregs[ins.r2] as! u32); },
                I32Mul => { fregs[ins.r0] = (fregs[ins.r1] as! u32) * (fregs[ins.r2] as! u32); },
                I32DivS => {
                    let sa = (fregs[ins.r1] as! u32) as! i32;
                    let sb = (fregs[ins.r2] as! u32) as! i32;
                    if sb == 0 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerDivideByZero, RUN_TRAP; }
                    if sa == (-2147483647 - 1) && sb == -1 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerOverflow, RUN_TRAP; }
                    let q, _ = wasm_div_rem_i32_s(sa, sb);
                    fregs[ins.r0] = q as! u32;
                },
                I32DivU => {
                    let ua = fregs[ins.r1] as! u32;
                    let ub = fregs[ins.r2] as! u32;
                    if ub == 0 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerDivideByZero, RUN_TRAP; }
                    fregs[ins.r0] = ua / ub;
                },
                I32RemS => {
                    let sa = (fregs[ins.r1] as! u32) as! i32;
                    let sb = (fregs[ins.r2] as! u32) as! i32;
                    if sb == 0 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerDivideByZero, RUN_TRAP; }
                    if sa == (-2147483647 - 1) && sb == -1 {
                        fregs[ins.r0] = 0;
                    } else {
                        let _, rem = wasm_div_rem_i32_s(sa, sb);
                        fregs[ins.r0] = rem as! u32;
                    }
                },
                I32RemU => {
                    let ua = fregs[ins.r1] as! u32;
                    let ub = fregs[ins.r2] as! u32;
                    if ub == 0 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerDivideByZero, RUN_TRAP; }
                    fregs[ins.r0] = ua % ub;
                },
                I32And => { fregs[ins.r0] = (fregs[ins.r1] as! u32) & (fregs[ins.r2] as! u32); },
                I32Or => { fregs[ins.r0] = (fregs[ins.r1] as! u32) | (fregs[ins.r2] as! u32); },
                I32Xor => { fregs[ins.r0] = (fregs[ins.r1] as! u32) ^ (fregs[ins.r2] as! u32); },
                I32Shl => { fregs[ins.r0] = (fregs[ins.r1] as! u32) << ((fregs[ins.r2] as! u32) & 31); },
                I32ShrS => { fregs[ins.r0] = (((fregs[ins.r1] as! u32) as! i32) >> ((fregs[ins.r2] as! u32) & 31)) as! u32; },
                I32ShrU => { fregs[ins.r0] = (fregs[ins.r1] as! u32) >> ((fregs[ins.r2] as! u32) & 31); },
                I32Rotl => { fregs[ins.r0] = core::rotl32(fregs[ins.r1] as! u32, fregs[ins.r2] as! u32); },
                I32Rotr => { fregs[ins.r0] = core::rotr32(fregs[ins.r1] as! u32, fregs[ins.r2] as! u32); },
                I32AddImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) + ins.imm; },
                I32SubImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) - ins.imm; },
                I32MulImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) * ins.imm; },
                I32AndImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) & ins.imm; },
                I32OrImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) | ins.imm; },
                I32XorImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) ^ ins.imm; },
                I32ShlImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) << (ins.imm & 31); },
                I32ShrSImm => { fregs[ins.r0] = (((fregs[ins.r1] as! u32) as! i32) >> (ins.imm & 31)) as! u32; },
                I32ShrUImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) >> (ins.imm & 31); },
                I32RotlImm => { fregs[ins.r0] = core::rotl32(fregs[ins.r1] as! u32, ins.imm); },
                I32RotrImm => { fregs[ins.r0] = core::rotr32(fregs[ins.r1] as! u32, ins.imm); },
                I32XorRotlImm => { fregs[ins.r0] = core::rotl32((fregs[ins.r1] as! u32) ^ (fregs[ins.r2] as! u32), ins.imm); },
                I32AddRotlImm => { fregs[ins.r0] = core::rotl32((fregs[ins.r1] as! u32) + (fregs[ins.r2] as! u32), ins.imm); },
                I32XorShrUImm => { fregs[ins.r0] = (fregs[ins.r1] as! u32) ^ ((fregs[ins.r2] as! u32) >> (ins.imm & 31)); },
                I32Eqz => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) == 0 { 1 } else { 0 }; },
                I32Clz => {
                    let u = fregs[ins.r1] as! u32;
                    fregs[ins.r0] = if u == 0 { 32 } else { (clz(u) - 32) as! u64 };
                },
                I32Ctz => {
                    let u = fregs[ins.r1] as! u32;
                    fregs[ins.r0] = if u == 0 { 32 } else { ctz(u) as! u64 };
                },
                I32Popcnt => { fregs[ins.r0] = popcount(fregs[ins.r1] as! u32) as! u64; },
                I32Eq => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) == (fregs[ins.r2] as! u32) { 1 } else { 0 }; },
                I32Ne => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) != (fregs[ins.r2] as! u32) { 1 } else { 0 }; },
                I32LtS => { fregs[ins.r0] = if ((fregs[ins.r1] as! u32) as! i32) < ((fregs[ins.r2] as! u32) as! i32) { 1 } else { 0 }; },
                I32LtU => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) < (fregs[ins.r2] as! u32) { 1 } else { 0 }; },
                I32GtS => { fregs[ins.r0] = if ((fregs[ins.r1] as! u32) as! i32) > ((fregs[ins.r2] as! u32) as! i32) { 1 } else { 0 }; },
                I32GtU => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) > (fregs[ins.r2] as! u32) { 1 } else { 0 }; },
                I32LeS => { fregs[ins.r0] = if ((fregs[ins.r1] as! u32) as! i32) <= ((fregs[ins.r2] as! u32) as! i32) { 1 } else { 0 }; },
                I32LeU => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) <= (fregs[ins.r2] as! u32) { 1 } else { 0 }; },
                I32GeS => { fregs[ins.r0] = if ((fregs[ins.r1] as! u32) as! i32) >= ((fregs[ins.r2] as! u32) as! i32) { 1 } else { 0 }; },
                I32GeU => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) >= (fregs[ins.r2] as! u32) { 1 } else { 0 }; },
                I32EqImm => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) == ins.imm { 1 } else { 0 }; },
                I32NeImm => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) != ins.imm { 1 } else { 0 }; },
                I32LtSImm => { fregs[ins.r0] = if ((fregs[ins.r1] as! u32) as! i32) < (ins.imm as! i32) { 1 } else { 0 }; },
                I32LtUImm => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) < ins.imm { 1 } else { 0 }; },
                I32GtSImm => { fregs[ins.r0] = if ((fregs[ins.r1] as! u32) as! i32) > (ins.imm as! i32) { 1 } else { 0 }; },
                I32GtUImm => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) > ins.imm { 1 } else { 0 }; },
                I32LeSImm => { fregs[ins.r0] = if ((fregs[ins.r1] as! u32) as! i32) <= (ins.imm as! i32) { 1 } else { 0 }; },
                I32LeUImm => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) <= ins.imm { 1 } else { 0 }; },
                I32GeSImm => { fregs[ins.r0] = if ((fregs[ins.r1] as! u32) as! i32) >= (ins.imm as! i32) { 1 } else { 0 }; },
                I32GeUImm => { fregs[ins.r0] = if (fregs[ins.r1] as! u32) >= ins.imm { 1 } else { 0 }; },

                // ---- i64 ALU & comparisons -------------------------------------
                I64Add => { fregs[ins.r0] = fregs[ins.r1] + fregs[ins.r2]; },
                I64Sub => { fregs[ins.r0] = fregs[ins.r1] - fregs[ins.r2]; },
                I64Mul => { fregs[ins.r0] = fregs[ins.r1] * fregs[ins.r2]; },
                I64MulConst => { fregs[ins.r0] = fregs[ins.r1] * consts[ins.imm]; },
                I64XorMulConst => {
                    let ci = ins.imm as! u8;
                    fregs[ins.r0] = (fregs[ins.r1] ^ fregs[ins.r2]) * c256[ci];
                },
                I64DivS => {
                    let sa = fregs[ins.r1] as! i64;
                    let sb = fregs[ins.r2] as! i64;
                    if sb == 0 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerDivideByZero, RUN_TRAP; }
                    if sa == (-9223372036854775807 - 1) && sb == -1 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerOverflow, RUN_TRAP; }
                    let q, _ = wasm_div_rem_i64_s(sa, sb);
                    fregs[ins.r0] = q as! u64;
                },
                I64DivU => {
                    let ua = fregs[ins.r1];
                    let ub = fregs[ins.r2];
                    if ub == 0 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerDivideByZero, RUN_TRAP; }
                    fregs[ins.r0] = ua / ub;
                },
                I64RemS => {
                    let sa = fregs[ins.r1] as! i64;
                    let sb = fregs[ins.r2] as! i64;
                    if sb == 0 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerDivideByZero, RUN_TRAP; }
                    if sa == (-9223372036854775807 - 1) && sb == -1 {
                        fregs[ins.r0] = 0;
                    } else {
                        let _, rem = wasm_div_rem_i64_s(sa, sb);
                        fregs[ins.r0] = rem as! u64;
                    }
                },
                I64RemU => {
                    let ua = fregs[ins.r1];
                    let ub = fregs[ins.r2];
                    if ub == 0 { pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; } return TrapCode.IntegerDivideByZero, RUN_TRAP; }
                    fregs[ins.r0] = ua % ub;
                },
                I64And => { fregs[ins.r0] = fregs[ins.r1] & fregs[ins.r2]; },
                I64Or => { fregs[ins.r0] = fregs[ins.r1] | fregs[ins.r2]; },
                I64Xor => { fregs[ins.r0] = fregs[ins.r1] ^ fregs[ins.r2]; },
                I64Shl => { fregs[ins.r0] = fregs[ins.r1] << ((fregs[ins.r2] & 63) as! u32); },
                I64ShrS => { fregs[ins.r0] = ((fregs[ins.r1] as! i64) >> ((fregs[ins.r2] & 63) as! u32)) as! u64; },
                I64ShrU => { fregs[ins.r0] = fregs[ins.r1] >> ((fregs[ins.r2] & 63) as! u32); },
                I64ShrUImm => { fregs[ins.r0] = fregs[ins.r1] >> ins.imm; },
                I64Rotl => { fregs[ins.r0] = core::rotl64(fregs[ins.r1], (fregs[ins.r2] & 63) as! u32); },
                I64Rotr => { fregs[ins.r0] = core::rotr64(fregs[ins.r1], (fregs[ins.r2] & 63) as! u32); },
                I64Eqz => { fregs[ins.r0] = if fregs[ins.r1] == 0 { 1 } else { 0 }; },
                I64Clz => { fregs[ins.r0] = clz(fregs[ins.r1]) as! u64; },
                I64Ctz => { fregs[ins.r0] = ctz(fregs[ins.r1]) as! u64; },
                I64Popcnt => { fregs[ins.r0] = popcount(fregs[ins.r1]) as! u64; },
                I64Eq => { fregs[ins.r0] = if fregs[ins.r1] == fregs[ins.r2] { 1 } else { 0 }; },
                I64Ne => { fregs[ins.r0] = if fregs[ins.r1] != fregs[ins.r2] { 1 } else { 0 }; },
                I64LtS => { fregs[ins.r0] = if (fregs[ins.r1] as! i64) < (fregs[ins.r2] as! i64) { 1 } else { 0 }; },
                I64LtU => { fregs[ins.r0] = if fregs[ins.r1] < fregs[ins.r2] { 1 } else { 0 }; },
                I64GtS => { fregs[ins.r0] = if (fregs[ins.r1] as! i64) > (fregs[ins.r2] as! i64) { 1 } else { 0 }; },
                I64GtU => { fregs[ins.r0] = if fregs[ins.r1] > fregs[ins.r2] { 1 } else { 0 }; },
                I64LeS => { fregs[ins.r0] = if (fregs[ins.r1] as! i64) <= (fregs[ins.r2] as! i64) { 1 } else { 0 }; },
                I64LeU => { fregs[ins.r0] = if fregs[ins.r1] <= fregs[ins.r2] { 1 } else { 0 }; },
                I64GeS => { fregs[ins.r0] = if (fregs[ins.r1] as! i64) >= (fregs[ins.r2] as! i64) { 1 } else { 0 }; },
                I64GeU => { fregs[ins.r0] = if fregs[ins.r1] >= fregs[ins.r2] { 1 } else { 0 }; },

                // ---- f32 & f64 arithmetic (inline 0-cycle register bitcasts) ---
                F32Add => {
                    let a = binary::f32_of_bits(fregs[ins.r1] as! u32);
                    let b = binary::f32_of_bits(fregs[ins.r2] as! u32);
                    fregs[ins.r0] = binary::bits_of_f32(a + b);
                },
                F32Sub => {
                    let a = binary::f32_of_bits(fregs[ins.r1] as! u32);
                    let b = binary::f32_of_bits(fregs[ins.r2] as! u32);
                    fregs[ins.r0] = binary::bits_of_f32(a - b);
                },
                F32Mul => {
                    let a = binary::f32_of_bits(fregs[ins.r1] as! u32);
                    let b = binary::f32_of_bits(fregs[ins.r2] as! u32);
                    fregs[ins.r0] = binary::bits_of_f32(a * b);
                },
                F32Div => {
                    let a = binary::f32_of_bits(fregs[ins.r1] as! u32);
                    let b = binary::f32_of_bits(fregs[ins.r2] as! u32);
                    fregs[ins.r0] = binary::bits_of_f32(a / b);
                },
                F32Cmp => {
                    let a = binary::f32_of_bits(fregs[ins.r1] as! u32);
                    let b = binary::f32_of_bits(fregs[ins.r2] as! u32);
                    let r = if ins.imm == FCMP_EQ { a == b }
                        else if ins.imm == FCMP_NE { a != b }
                        else if ins.imm == FCMP_LT { a < b }
                        else if ins.imm == FCMP_GT { a > b }
                        else if ins.imm == FCMP_LE { a <= b }
                        else { a >= b };
                    fregs[ins.r0] = if r { 1 } else { 0 };
                },
                F64Add => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(fregs[ins.r2]);
                    fregs[ins.r0] = binary::bits_of_f64(a + b);
                },
                F64Sub => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(fregs[ins.r2]);
                    fregs[ins.r0] = binary::bits_of_f64(a - b);
                },
                F64Mul => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(fregs[ins.r2]);
                    fregs[ins.r0] = binary::bits_of_f64(a * b);
                },
                F64Div => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(fregs[ins.r2]);
                    fregs[ins.r0] = binary::bits_of_f64(a / b);
                },
                F64AddConst => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(consts[ins.imm]);
                    fregs[ins.r0] = binary::bits_of_f64(a + b);
                },
                F64SubConst => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(consts[ins.imm]);
                    fregs[ins.r0] = binary::bits_of_f64(a - b);
                },
                F64MulConst => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(consts[ins.imm]);
                    fregs[ins.r0] = binary::bits_of_f64(a * b);
                },
                F64MulAdd => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(fregs[ins.r2]);
                    let r3 = ins.imm as! u8;
                    let c = binary::f64_of_bits(fregs[r3]);
                    fregs[ins.r0] = binary::bits_of_f64((a * b) + c);
                },
                F64SubAdd => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(fregs[ins.r2]);
                    let r3 = ins.imm as! u8;
                    let c = binary::f64_of_bits(fregs[r3]);
                    fregs[ins.r0] = binary::bits_of_f64((a - b) + c);
                },
                F64Cmp => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(fregs[ins.r2]);
                    let r = if ins.imm == FCMP_EQ { a == b }
                        else if ins.imm == FCMP_NE { a != b }
                        else if ins.imm == FCMP_LT { a < b }
                        else if ins.imm == FCMP_GT { a > b }
                        else if ins.imm == FCMP_LE { a <= b }
                        else { a >= b };
                    fregs[ins.r0] = if r { 1 } else { 0 };
                },
                F64CmpConst => {
                    let a = binary::f64_of_bits(fregs[ins.r1]);
                    let b = binary::f64_of_bits(consts[ins.imm]);
                    let sub_c: u32 = ins.r2;
                    let r = if sub_c == FCMP_EQ { a == b }
                        else if sub_c == FCMP_NE { a != b }
                        else if sub_c == FCMP_LT { a < b }
                        else if sub_c == FCMP_GT { a > b }
                        else if sub_c == FCMP_LE { a <= b }
                        else { a >= b };
                    fregs[ins.r0] = if r { 1 } else { 0 };
                },

                // ---- Fast inline conversions -----------------------------------
                I32WrapI64 => { fregs[ins.r0] = fregs[ins.r1] as! u32; },
                I64ExtendI32S => { let s: i64 = (fregs[ins.r1] as! u32) as! i32; fregs[ins.r0] = s as! u64; },
                I64ExtendI32U => { fregs[ins.r0] = fregs[ins.r1] as! u32; },
                F64ConvertI32S => { fregs[ins.r0] = binary::bits_of_f64((fregs[ins.r1] as! u32) as! i32); },
                F64ConvertI32U => { fregs[ins.r0] = binary::bits_of_f64(fregs[ins.r1] as! u32); },
                F32ConvertI32S => { fregs[ins.r0] = binary::bits_of_f32((fregs[ins.r1] as! u32) as! i32); },
                F32ConvertI32U => { fregs[ins.r0] = binary::bits_of_f32(fregs[ins.r1] as! u32); },
                F64PromoteF32 => { fregs[ins.r0] = binary::bits_of_f64(binary::f32_of_bits(fregs[ins.r1] as! u32)); },
                F32DemoteF64 => { fregs[ins.r0] = binary::bits_of_f32(binary::f64_of_bits(fregs[ins.r1]) as! f32); },
                I32Extend8S => { let s: i32 = ((fregs[ins.r1] & 0xFF) as! u8) as! i8; fregs[ins.r0] = s as! u32; },
                I32Extend16S => { let s: i32 = ((fregs[ins.r1] & 0xFFFF) as! u16) as! i16; fregs[ins.r0] = s as! u32; },
                I64Extend8S => { let s: i64 = ((fregs[ins.r1] & 0xFF) as! u8) as! i8; fregs[ins.r0] = s as! u64; },
                I64Extend16S => { let s: i64 = ((fregs[ins.r1] & 0xFFFF) as! u16) as! i16; fregs[ins.r0] = s as! u64; },
                I64Extend32S => { let s: i64 = (fregs[ins.r1] as! u32) as! i32; fregs[ins.r0] = s as! u64; },

                // ---- Cold instructions: return to outer trampoline -------------
                _ => {
                    pc = lpc - 1; fp = cur_fp; csp = lcsp; if fuel_on { fuel = lfuel; }
                    return TrapCode.None, RUN_COLD;
                },
            }
        }
        if lpc < 0 || lpc >= ir.len { break; }
    }
    pc = lpc; fp = lfp; csp = lcsp; if fuel_on { fuel = lfuel; }
    return TrapCode.None, RUN_DONE;
}

// Dispatches an imported WASI Preview 1 host function directly from/to register slots.
fn dispatch_import_regs(inst: Instance&, mod: const Module&, imp_idx: u32, base: i64) -> TrapCode {
    guard imp_idx < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
    let imp = mod.import_funcs[imp_idx as i64];
    guard imp.module_name[..] == "wasi_snapshot_preview1" else { return TrapCode.HostTrap; }
    guard base >= 0 && base <= inst.regs.len - 6 else { return TrapCode.ValueStackExhausted; }
    let r = inst.regs[base..base + 6];

    let name = imp.field_name[..];
    if name == "fd_write" {
        let ret = wasi_fd_write(
            inst.wasi, inst.mem,
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
            (r[2] as! u32) as! i32,
            (r[3] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "proc_exit" {
        wasi_proc_exit(inst.wasi, (r[0] as! u32) as! i32);
        return TrapCode.WasiExit;
    }
    if name == "clock_time_get" {
        let ret = wasi_clock_time_get(
            inst.mem,
            (r[0] as! u32) as! i32,
            r[1] as! i64,
            (r[2] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "random_get" {
        let ret = wasi_random_get(
            inst.wasi, inst.mem,
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "environ_sizes_get" {
        let ret = wasi_environ_sizes_get(
            inst.wasi, inst.mem,
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "environ_get" {
        let ret = wasi_environ_get(
            inst.wasi, inst.mem,
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "args_sizes_get" {
        let ret = wasi_args_sizes_get(
            inst.wasi, inst.mem,
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "args_get" {
        let ret = wasi_args_get(
            inst.wasi, inst.mem,
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "fd_fdstat_get" {
        let ret = wasi_fd_fdstat_get(
            inst.mem,
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "fd_read" {
        let ret = wasi_fd_read(
            inst.wasi, inst.mem,
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
            (r[2] as! u32) as! i32,
            (r[3] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "fd_close" {
        r[0] = wasi_fd_close((r[0] as! u32) as! i32) as! u32;
        return TrapCode.None;
    }
    if name == "fd_seek" {
        let ret = wasi_fd_seek(
            (r[0] as! u32) as! i32,
            r[1] as! i64,
            (r[2] as! u32) as! i32,
            (r[3] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "poll_oneoff" {
        let ret = wasi_poll_oneoff(
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
            (r[2] as! u32) as! i32,
            (r[3] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "sock_recv" {
        let ret = wasi_sock_recv(
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
            (r[2] as! u32) as! i32,
            (r[3] as! u32) as! i32,
            (r[4] as! u32) as! i32,
            (r[5] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "sock_send" {
        let ret = wasi_sock_send(
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
            (r[2] as! u32) as! i32,
            (r[3] as! u32) as! i32,
            (r[4] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    if name == "sock_shutdown" {
        let ret = wasi_sock_shutdown(
            (r[0] as! u32) as! i32,
            (r[1] as! u32) as! i32,
        );
        r[0] = ret as! u32;
        return TrapCode.None;
    }
    return TrapCode.HostTrap;
}

fn init_ref_locals_for_fn(inst: Instance&, mod: const Module&, fn_body: const FunctionBody&, fp: i64) {
    var cur = fp + fn_body.param_count;
    let l_start = fn_body.local_start as i64;
    let l_len = fn_body.local_decl_len as i64;
    guard l_start >= 0 && l_len >= 0 && l_start <= mod.local_decls.len - l_len else { return; }
    let decls = mod.local_decls[l_start..l_start + l_len];
    for g in l_len {
        let grp = decls[g];
        let def_bits: u64 = if grp.val_type == ValType.FuncRef || grp.val_type == ValType.ExternRef {
            REF_NULL_BITS
        } else {
            0
        };
        for _ in grp.count as i64 {
            guard cur >= 0 && cur < inst.regs.len else { return; }
            inst.regs[cur] = def_bits;
            if mod.uses_v128 && cur < inst.v128_hi.len { inst.v128_hi[cur] = 0; }
            cur += 1;
        }
    }
}

fn v128_i8x16_splat(val: i32) -> u64, u64 {
    let b = ((val as! u32) & 0xFF) as u64;
    let word = b | (b << 8) | (b << 16) | (b << 24) | (b << 32) | (b << 40) | (b << 48) | (b << 56);
    return word, word;
}

fn v128_i8x16_eq(lo1: u64, hi1: u64, lo2: u64, hi2: u64) -> u64, u64 {
    var res_lo: u64 = 0;
    var res_hi: u64 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        if ((lo1 >> sh) & 0xFF) == ((lo2 >> sh) & 0xFF) { res_lo |= (0xFF as u64) << sh; }
        if ((hi1 >> sh) & 0xFF) == ((hi2 >> sh) & 0xFF) { res_hi |= (0xFF as u64) << sh; }
    }
    return res_lo, res_hi;
}

fn v128_i8x16_add_sub(lo1: u64, hi1: u64, lo2: u64, hi2: u64, is_sub: bool) -> u64, u64 {
    var res_lo: u64 = 0;
    var res_hi: u64 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        let a_lo = ((lo1 >> sh) & 0xFF) as! u8;
        let b_lo = ((lo2 >> sh) & 0xFF) as! u8;
        let c_lo = if is_sub { a_lo - b_lo } else { a_lo + b_lo };
        res_lo |= (c_lo as u64) << sh;

        let a_hi = ((hi1 >> sh) & 0xFF) as! u8;
        let b_hi = ((hi2 >> sh) & 0xFF) as! u8;
        let c_hi = if is_sub { a_hi - b_hi } else { a_hi + b_hi };
        res_hi |= (c_hi as u64) << sh;
    }
    return res_lo, res_hi;
}

fn v128_i8x16_bitmask(lo: u64, hi: u64) -> u32 {
    var mask: u32 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        if (((lo >> sh) & 0x80) != 0) { mask |= (1 as u32) << (i as! u32); }
        if (((hi >> sh) & 0x80) != 0) { mask |= (1 as u32) << ((i + 8) as! u32); }
    }
    return mask;
}

fn v128_i32x4_add_sub(lo1: u64, hi1: u64, lo2: u64, hi2: u64, is_sub: bool) -> u64, u64 {
    let a0 = lo1 as! u32; let b0 = lo2 as! u32;
    let a1 = (lo1 >> 32) as! u32; let b1 = (lo2 >> 32) as! u32;
    let a2 = hi1 as! u32; let b2 = hi2 as! u32;
    let a3 = (hi1 >> 32) as! u32; let b3 = (hi2 >> 32) as! u32;
    let w0 = (if is_sub { a0 - b0 } else { a0 + b0 }) as u64;
    let w1 = (if is_sub { a1 - b1 } else { a1 + b1 }) as u64;
    let w2 = (if is_sub { a2 - b2 } else { a2 + b2 }) as u64;
    let w3 = (if is_sub { a3 - b3 } else { a3 + b3 }) as u64;
    return w0 | (w1 << 32), w2 | (w3 << 32);
}

fn exec_cold_conv(regs: u64[:], fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = regs[fp..fp + MAX_FRAME_SLOTS];
    let src = fregs[ins.r1];
    let sub = ins.imm;

    if sub >= 200 {
        let fc = sub - 200;
        if fc == OP_FC_I32_TRUNC_SAT_F32_S { fregs[ins.r0] = native_trunc_sat_f32_s(binary::f32_of_bits(src as! u32)) as! u32; return TrapCode.None; }
        if fc == OP_FC_I32_TRUNC_SAT_F32_U { fregs[ins.r0] = native_trunc_sat_f32_u(binary::f32_of_bits(src as! u32)); return TrapCode.None; }
        if fc == OP_FC_I32_TRUNC_SAT_F64_S { fregs[ins.r0] = native_trunc_sat_f64_s(binary::f64_of_bits(src)) as! u32; return TrapCode.None; }
        if fc == OP_FC_I32_TRUNC_SAT_F64_U { fregs[ins.r0] = native_trunc_sat_f64_u(binary::f64_of_bits(src)); return TrapCode.None; }
        if fc == OP_FC_I64_TRUNC_SAT_F32_S { fregs[ins.r0] = native_trunc_sat_f32_s64(binary::f32_of_bits(src as! u32)) as! u64; return TrapCode.None; }
        if fc == OP_FC_I64_TRUNC_SAT_F32_U { fregs[ins.r0] = native_trunc_sat_f32_u64(binary::f32_of_bits(src as! u32)); return TrapCode.None; }
        if fc == OP_FC_I64_TRUNC_SAT_F64_S { fregs[ins.r0] = native_trunc_sat_f64_s64(binary::f64_of_bits(src)) as! u64; return TrapCode.None; }
        if fc == OP_FC_I64_TRUNC_SAT_F64_U { fregs[ins.r0] = native_trunc_sat_f64_u64(binary::f64_of_bits(src)); return TrapCode.None; }
        return TrapCode.UnsupportedOpcode;
    }

    if sub == OP_I32_TRUNC_F32_S {
        var out: i32 = 0; let rc = native_trunc_f32_s(binary::f32_of_bits(src as! u32), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        fregs[ins.r0] = out as! u32; return TrapCode.None;
    }
    if sub == OP_I32_TRUNC_F32_U {
        var out: u32 = 0; let rc = native_trunc_f32_u(binary::f32_of_bits(src as! u32), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        fregs[ins.r0] = out; return TrapCode.None;
    }
    if sub == OP_I32_TRUNC_F64_S {
        var out: i32 = 0; let rc = native_trunc_f64_s(binary::f64_of_bits(src), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        fregs[ins.r0] = out as! u32; return TrapCode.None;
    }
    if sub == OP_I32_TRUNC_F64_U {
        var out: u32 = 0; let rc = native_trunc_f64_u(binary::f64_of_bits(src), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        fregs[ins.r0] = out; return TrapCode.None;
    }
    if sub == OP_I64_TRUNC_F32_S {
        var out: i64 = 0; let rc = native_trunc_f32_s64(binary::f32_of_bits(src as! u32), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        fregs[ins.r0] = out as! u64; return TrapCode.None;
    }
    if sub == OP_I64_TRUNC_F32_U {
        var out: u64 = 0; let rc = native_trunc_f32_u64(binary::f32_of_bits(src as! u32), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        fregs[ins.r0] = out; return TrapCode.None;
    }
    if sub == OP_I64_TRUNC_F64_S {
        var out: i64 = 0; let rc = native_trunc_f64_s64(binary::f64_of_bits(src), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        fregs[ins.r0] = out as! u64; return TrapCode.None;
    }
    if sub == OP_I64_TRUNC_F64_U {
        var out: u64 = 0; let rc = native_trunc_f64_u64(binary::f64_of_bits(src), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        fregs[ins.r0] = out; return TrapCode.None;
    }
    if sub == OP_F32_CONVERT_I64_S { fregs[ins.r0] = binary::bits_of_f32(src as! i64); return TrapCode.None; }
    if sub == OP_F32_CONVERT_I64_U { fregs[ins.r0] = binary::bits_of_f32(src); return TrapCode.None; }
    if sub == OP_F64_CONVERT_I64_S { fregs[ins.r0] = binary::bits_of_f64(src as! i64); return TrapCode.None; }
    if sub == OP_F64_CONVERT_I64_U { fregs[ins.r0] = binary::bits_of_f64(src); return TrapCode.None; }
    return TrapCode.UnsupportedOpcode;
}

fn exec_cold_simd(inst: Instance&, mod: const Module&, fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    guard fp <= inst.v128_hi.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
    let fhi = inst.v128_hi[fp..fp + MAX_FRAME_SLOTS];

    if ins.op == IrOp.V128Load {
        let base_u: u64 = fregs[ins.r1] as! u32;
        let eff = base_u + ins.imm;
        guard check_bounds(inst.mem, eff, 16) else { return TrapCode.MemoryOutOfBounds; }
        fregs[ins.r0] = core::read_le_u64(inst.mem.bytes[..], eff as! i64);
        fhi[ins.r0] = core::read_le_u64(inst.mem.bytes[..], (eff + 8) as! i64);
        return TrapCode.None;
    }
    if ins.op == IrOp.V128Store {
        let base_u: u64 = fregs[ins.r1] as! u32;
        let eff = base_u + ins.imm;
        guard check_bounds(inst.mem, eff, 16) else { return TrapCode.MemoryOutOfBounds; }
        core::write_le_u64_at(inst.mem.bytes[..], eff as! i64, fregs[ins.r2]);
        core::write_le_u64_at(inst.mem.bytes[..], (eff + 8) as! i64, fhi[ins.r2]);
        return TrapCode.None;
    }
    if ins.op == IrOp.V128Const {
        let ci: i64 = ins.imm;
        guard ci >= 0 && ci <= mod.const64.len - 2 else { return TrapCode.UnsupportedOpcode; }
        fregs[ins.r0] = mod.const64[ci];
        fhi[ins.r0] = mod.const64[ci + 1];
        return TrapCode.None;
    }

    let sub = ins.imm;
    if sub == OP_SIMD_I8X16_SPLAT {
        let lo, hi = v128_i8x16_splat((fregs[ins.r1] as! u32) as! i32);
        fregs[ins.r0] = lo; fhi[ins.r0] = hi; return TrapCode.None;
    }
    if sub == OP_SIMD_I16X8_SPLAT {
        let w16 = fregs[ins.r1] & 0xFFFF;
        let w = w16 | (w16 << 16) | (w16 << 32) | (w16 << 48);
        fregs[ins.r0] = w; fhi[ins.r0] = w; return TrapCode.None;
    }
    if sub == OP_SIMD_I32X4_SPLAT {
        let u: u64 = fregs[ins.r1] as! u32;
        let w32 = u | (u << 32);
        fregs[ins.r0] = w32; fhi[ins.r0] = w32; return TrapCode.None;
    }
    if sub == OP_SIMD_I64X2_SPLAT {
        let u = fregs[ins.r1];
        fregs[ins.r0] = u; fhi[ins.r0] = u; return TrapCode.None;
    }
    if sub == OP_SIMD_V128_NOT {
        fregs[ins.r0] = ~fregs[ins.r1]; fhi[ins.r0] = ~fhi[ins.r1]; return TrapCode.None;
    }
    if sub == OP_SIMD_I8X16_BITMASK {
        fregs[ins.r0] = v128_i8x16_bitmask(fregs[ins.r1], fhi[ins.r1]);
        return TrapCode.None;
    }

    let alo = fregs[ins.r1]; let ahi = fhi[ins.r1];
    let blo = fregs[ins.r2]; let bhi = fhi[ins.r2];
    if sub == OP_SIMD_I8X16_EQ {
        let lo, hi = v128_i8x16_eq(alo, ahi, blo, bhi);
        fregs[ins.r0] = lo; fhi[ins.r0] = hi; return TrapCode.None;
    }
    if sub == OP_SIMD_I8X16_NE {
        let lo, hi = v128_i8x16_eq(alo, ahi, blo, bhi);
        fregs[ins.r0] = ~lo; fhi[ins.r0] = ~hi; return TrapCode.None;
    }
    if sub == OP_SIMD_V128_AND { fregs[ins.r0] = alo & blo; fhi[ins.r0] = ahi & bhi; return TrapCode.None; }
    if sub == OP_SIMD_V128_ANDNOT { fregs[ins.r0] = alo & (~blo); fhi[ins.r0] = ahi & (~bhi); return TrapCode.None; }
    if sub == OP_SIMD_V128_OR { fregs[ins.r0] = alo | blo; fhi[ins.r0] = ahi | bhi; return TrapCode.None; }
    if sub == OP_SIMD_V128_XOR { fregs[ins.r0] = alo ^ blo; fhi[ins.r0] = ahi ^ bhi; return TrapCode.None; }
    if sub == OP_SIMD_I8X16_ADD || sub == OP_SIMD_I8X16_SUB {
        let lo, hi = v128_i8x16_add_sub(alo, ahi, blo, bhi, sub == OP_SIMD_I8X16_SUB);
        fregs[ins.r0] = lo; fhi[ins.r0] = hi; return TrapCode.None;
    }
    if sub == OP_SIMD_I32X4_ADD || sub == OP_SIMD_I32X4_SUB {
        let lo, hi = v128_i32x4_add_sub(alo, ahi, blo, bhi, sub == OP_SIMD_I32X4_SUB);
        fregs[ins.r0] = lo; fhi[ins.r0] = hi; return TrapCode.None;
    }
    if sub == OP_SIMD_I64X2_ADD { fregs[ins.r0] = alo + blo; fhi[ins.r0] = ahi + bhi; return TrapCode.None; }
    if sub == OP_SIMD_I64X2_SUB { fregs[ins.r0] = alo - blo; fhi[ins.r0] = ahi - bhi; return TrapCode.None; }
    return TrapCode.UnsupportedOpcode;
}

fn exec_cold_bulk(inst: Instance&, mod: const Module&, fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
    let sub = ins.imm >> 24;
    let seg_idx = ins.imm & 0x00FFFFFF;

    if sub == OP_FC_MEMORY_INIT {
        let dst = fregs[ins.r0] as! u32;
        let src_offset = fregs[ins.r1] as! u32;
        let count = fregs[ins.r2] as! u32;
        guard seg_idx < mod.data_segments.len && seg_idx < inst.data_dropped.len else {
            return TrapCode.MemoryOutOfBounds;
        }
        if inst.data_dropped[seg_idx] {
            guard count == 0 && src_offset == 0 && check_bounds(inst.mem, dst, 0) else {
                return TrapCode.MemoryOutOfBounds;
            }
            return TrapCode.None;
        }
        let seg_bytes = data_segment_slice(mod, mod.data_segments[seg_idx]);
        let src_u: u64 = src_offset;
        let src_end = src_u + count;
        guard src_end <= (seg_bytes.len as! u64) && check_bounds(inst.mem, dst, count) else {
            return TrapCode.MemoryOutOfBounds;
        }
        if count > 0 {
            let so_i: i64 = src_offset;
            let se_i: i64 = src_end as! i64;
            guard so_i >= 0 && so_i <= se_i && se_i <= seg_bytes.len else {
                return TrapCode.MemoryOutOfBounds;
            }
            let slice = seg_bytes[so_i..se_i];
            gosling_mem_init(inst.mem.bytes[..], dst, slice, count);
        }
        return TrapCode.None;
    }
    if sub == OP_FC_DATA_DROP {
        guard seg_idx < inst.data_dropped.len else { return TrapCode.MemoryOutOfBounds; }
        inst.data_dropped[seg_idx] = true;
        return TrapCode.None;
    }
    if sub == OP_FC_MEMORY_COPY {
        return memory_copy(inst.mem, fregs[ins.r0] as! u32, fregs[ins.r1] as! u32, fregs[ins.r2] as! u32);
    }
    if sub == OP_FC_MEMORY_FILL {
        return memory_fill(inst.mem, fregs[ins.r0] as! u32, (fregs[ins.r1] & 0xFF) as! u8, fregs[ins.r2] as! u32);
    }
    if sub == OP_FC_TABLE_INIT {
        let dst = fregs[ins.r0] as! u32;
        let src_offset = fregs[ins.r1] as! u32;
        let count = fregs[ins.r2] as! u32;
        guard seg_idx < mod.elem_segments.len && seg_idx < inst.elem_dropped.len else {
            return TrapCode.TableOutOfBounds;
        }
        if inst.elem_dropped[seg_idx] {
            guard count == 0 && src_offset == 0 && dst <= table_size(inst.tbl) else {
                return TrapCode.TableOutOfBounds;
            }
            return TrapCode.None;
        }
        let seg = mod.elem_segments[seg_idx];
        let src_u: u64 = src_offset;
        let dst_u: u64 = dst;
        let src_end = src_u + count;
        let dst_end = dst_u + count;
        guard src_end <= seg.elem_len && dst_end <= table_size(inst.tbl) else { return TrapCode.TableOutOfBounds; }
        let es_i: i64 = seg.elem_start;
        let so_i: i64 = src_offset;
        let base = es_i + so_i;
        let cnt_i: i64 = count;
        guard base >= 0 && cnt_i >= 0 && base <= mod.elem_funcs.len - cnt_i else {
            return TrapCode.TableOutOfBounds;
        }
        let ef_slice = mod.elem_funcs[base..base + cnt_i];
        for i in cnt_i {
            let t_set = table_set(inst.tbl, dst + (i as! u32), ef_slice[i]);
            guard t_set == TrapCode.None else { return t_set; }
        }
        return TrapCode.None;
    }
    if sub == OP_FC_ELEM_DROP {
        guard seg_idx < inst.elem_dropped.len else { return TrapCode.TableOutOfBounds; }
        inst.elem_dropped[seg_idx] = true;
        return TrapCode.None;
    }
    if sub == OP_FC_TABLE_COPY {
        return table_copy(inst.tbl, fregs[ins.r0] as! u32, fregs[ins.r1] as! u32, fregs[ins.r2] as! u32);
    }
    if sub == OP_FC_TABLE_GROW {
        let prev = table_grow(inst.tbl, fregs[ins.r2] as! u32, fregs[ins.r1] as! u32);
        fregs[ins.r0] = prev as! u32;
        return TrapCode.None;
    }
    if sub == OP_FC_TABLE_SIZE {
        fregs[ins.r0] = table_size(inst.tbl);
        return TrapCode.None;
    }
    if sub == OP_FC_TABLE_FILL {
        return table_fill(inst.tbl, fregs[ins.r0] as! u32, fregs[ins.r1] as! u32, fregs[ins.r2] as! u32);
    }
    return TrapCode.UnsupportedOpcode;
}

fn exec_cold_float(regs: u64[:], fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = regs[fp..fp + MAX_FRAME_SLOTS];
    match ins.op {
        F32Unary => {
            let x = binary::f32_of_bits(fregs[ins.r1] as! u32);
            let r = if ins.imm == FOP_ABS { native_f32_abs(x) }
                else if ins.imm == FOP_NEG { native_f32_neg(x) }
                else if ins.imm == FOP_CEIL { native_f32_ceil(x) }
                else if ins.imm == FOP_FLOOR { native_f32_floor(x) }
                else if ins.imm == FOP_TRUNC { native_f32_trunc(x) }
                else if ins.imm == FOP_NEAREST { native_f32_nearest(x) }
                else { native_f32_sqrt(x) };
            fregs[ins.r0] = binary::bits_of_f32(r);
        },
        F32MinMax => {
            let a = binary::f32_of_bits(fregs[ins.r1] as! u32);
            let b = binary::f32_of_bits(fregs[ins.r2] as! u32);
            let r = if ins.imm == FMM_MIN { native_f32_min(a, b) }
                else if ins.imm == FMM_MAX { native_f32_max(a, b) }
                else { native_f32_copysign(a, b) };
            fregs[ins.r0] = binary::bits_of_f32(r);
        },
        F64Unary => {
            let x = binary::f64_of_bits(fregs[ins.r1]);
            let r = if ins.imm == FOP_ABS { native_f64_abs(x) }
                else if ins.imm == FOP_NEG { native_f64_neg(x) }
                else if ins.imm == FOP_CEIL { native_f64_ceil(x) }
                else if ins.imm == FOP_FLOOR { native_f64_floor(x) }
                else if ins.imm == FOP_TRUNC { native_f64_trunc(x) }
                else if ins.imm == FOP_NEAREST { native_f64_nearest(x) }
                else { native_f64_sqrt(x) };
            fregs[ins.r0] = binary::bits_of_f64(r);
        },
        F64MinMax => {
            let a = binary::f64_of_bits(fregs[ins.r1]);
            let b = binary::f64_of_bits(fregs[ins.r2]);
            let r = if ins.imm == FMM_MIN { native_f64_min(a, b) }
                else if ins.imm == FMM_MAX { native_f64_max(a, b) }
                else { native_f64_copysign(a, b) };
            fregs[ins.r0] = binary::bits_of_f64(r);
        },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
    return TrapCode.None;
}

fn ensure_reg_capacity(inst: Instance&, mod: const Module&, logical_needed: i64, frame_base: i64) -> TrapCode {
    let max_regs = inst.limits.max_total_locals + inst.limits.max_value_stack;
    guard logical_needed <= max_regs else { return TrapCode.ValueStackExhausted; }
    let req_len = max(logical_needed, frame_base + MAX_FRAME_SLOTS + 8);
    if req_len > inst.regs.len {
        let next_cap = max(max(inst.regs.len * 2, req_len), 512);
        inst.regs.resize(next_cap, 0);
        if mod.uses_v128 {
            inst.v128_hi.resize(next_cap, 0);
        }
    }
    return TrapCode.None;
}

// Executes a validated Wasm function whose arguments are already placed in `inst.regs[0..param_count-1]`.
// Places return values in `inst.regs[0..result_count-1]` (and `inst.v128_hi` if v128).
fn execute_ir_entry(inst: Instance&, mod: const Module&, raw_func_idx: u32) -> TrapCode {
    if raw_func_idx < mod.import_func_count {
        return dispatch_import_regs(inst, mod, raw_func_idx, 0);
    }
    let internal_idx: i64 = raw_func_idx - mod.import_func_count;
    guard internal_idx >= 0 && internal_idx < mod.funcs.len else {
        return TrapCode.InvalidFunctionIndex;
    }
    let entry_fn = mod.funcs[internal_idx];
    let tr_cap = ensure_reg_capacity(inst, mod, entry_fn.frame_slots, 0);
    guard tr_cap == TrapCode.None else { return tr_cap; }
    if inst.fast_frames.len < inst.limits.max_call_depth {
        inst.fast_frames.resize(inst.limits.max_call_depth, FastCallFrame { .. });
    }

    if entry_fn.non_param_locals > 0 {
        if entry_fn.has_ref_locals {
            init_ref_locals_for_fn(inst, mod, entry_fn, 0);
        } else {
            let lb: i64 = entry_fn.param_count;
            let lc: i64 = entry_fn.non_param_locals;
            for i in lc {
                inst.regs[lb + i] = 0;
            }
        }
    }

    var pc:   i64 = entry_fn.ir_start;
    var fp:   i64 = 0;
    var csp:  i64 = 0;
    var fuel: u64 = inst.fuel_remaining;
    let fuel_on = inst.fuel_enabled;

    let zero_consts = default<u64[256]>();
    let consts_slice: const u64[:] = if mod.const64.len >= 256 { mod.const64[..] } else { zero_consts[..] };

    while true {
        let trap, status = run_ir_loop(
            mod.ir[..], consts_slice, mod.funcs[..], mod.br_tables[..], mod.br_targets[..],
            inst.regs[..], inst.fast_frames[..], inst.globals[..],
            inst.mem.bytes[..],
            pc, fp, csp, fuel, fuel_on,
        );
        inst.fuel_remaining = fuel;
        if status == RUN_DONE { return TrapCode.None; }
        if status == RUN_TRAP { return trap; }

        if status == RUN_GROW_REGS {
            guard pc >= 0 && pc < mod.ir.len else { return TrapCode.InvalidCodeBody; }
            let call_ins = mod.ir[pc];
            guard call_ins.imm < mod.funcs.len else { return TrapCode.InvalidFunctionIndex; }
            let callee = mod.funcs[call_ins.imm];
            let r0_i: i64 = call_ins.r0;
            let new_fp = fp + r0_i;
            let fs_i: i64 = callee.frame_slots;
            let tr_g = ensure_reg_capacity(inst, mod, new_fp + fs_i, new_fp);
            guard tr_g == TrapCode.None else { return tr_g; }
            continue;
        }
        if status == RUN_INIT_REF_LOCALS {
            guard csp > 0 && csp <= inst.fast_frames.len else { return TrapCode.CallStackExhausted; }
            let rpc: i64 = inst.fast_frames[csp - 1].return_pc;
            guard rpc > 0 && rpc <= mod.ir.len else { return TrapCode.InvalidCodeBody; }
            let cidx = mod.ir[rpc - 1].imm;
            guard cidx < mod.funcs.len else { return TrapCode.InvalidFunctionIndex; }
            let callee = mod.funcs[cidx];
            init_ref_locals_for_fn(inst, mod, callee, fp);
            continue;
        }

        // RUN_COLD: execute cold instruction at `pc` and advance `pc`
        guard pc >= 0 && pc < mod.ir.len else { return TrapCode.InvalidCodeBody; }
        let ins = mod.ir[pc];
        pc += 1;
        let r0_i: i64 = ins.r0;

        match ins.op {
            MovV128 => {
                guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS && fp <= inst.v128_hi.len - MAX_FRAME_SLOTS else {
                    return TrapCode.ValueStackExhausted;
                }
                let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
                let fhi = inst.v128_hi[fp..fp + MAX_FRAME_SLOTS];
                fregs[ins.r0] = fregs[ins.r1];
                fhi[ins.r0] = fhi[ins.r1];
            },
            CallImport => {
                if !charge_fuel(fuel, ins.r1, fuel_on) {
                    inst.fuel_remaining = 0;
                    return TrapCode.OutOfFuel;
                }
                inst.fuel_remaining = fuel;
                let tr_i = dispatch_import_regs(inst, mod, ins.imm, fp + r0_i);
                guard tr_i == TrapCode.None else { return tr_i; }
            },
            CallIndirect => {
                if !charge_fuel(fuel, ins.r2, fuel_on) {
                    inst.fuel_remaining = 0;
                    return TrapCode.OutOfFuel;
                }
                guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
                let elem_idx = inst.regs[fp..fp + MAX_FRAME_SLOTS][ins.r1] as! u32;
                let target_func, t_get = table_get(inst.tbl, elem_idx);
                guard t_get == TrapCode.None else { return t_get; }
                guard ins.imm < mod.types.len else { return TrapCode.InvalidTypeIndex; }
                let expected_type = mod.types[ins.imm];
                let actual_tidx = if target_func < mod.import_func_count {
                    guard target_func < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
                    mod.import_funcs[target_func].type_idx
                } else {
                    let fidx = target_func - mod.import_func_count;
                    guard fidx < mod.funcs.len else { return TrapCode.InvalidFunctionIndex; }
                    mod.funcs[fidx].type_idx
                };
                guard actual_tidx < mod.types.len else { return TrapCode.InvalidTypeIndex; }
                let actual_type = mod.types[actual_tidx];
                guard func_type_equals(mod.type_vals[..], expected_type, actual_type) else {
                    return TrapCode.IndirectCallTypeMismatch;
                }
                let new_fp = fp + r0_i;
                if target_func < mod.import_func_count {
                    inst.fuel_remaining = fuel;
                    let tr_i = dispatch_import_regs(inst, mod, target_func, new_fp);
                    guard tr_i == TrapCode.None else { return tr_i; }
                } else {
                    guard csp >= 0 && csp < inst.fast_frames.len else { return TrapCode.CallStackExhausted; }
                    let fidx = target_func - mod.import_func_count;
                    guard fidx < mod.funcs.len else { return TrapCode.InvalidFunctionIndex; }
                    let callee = mod.funcs[fidx];
                    let fs_i: i64 = callee.frame_slots;
                    let tr_c = ensure_reg_capacity(inst, mod, new_fp + fs_i, new_fp);
                    guard tr_c == TrapCode.None else { return tr_c; }
                    inst.fast_frames[csp] = FastCallFrame {
                        return_pc: pc as! u32, prev_fp: fp as! u32, ret_slot: ins.r0,
                    };
                    csp += 1;
                    fp = new_fp;
                    pc = callee.ir_start;
                    if callee.non_param_locals > 0 {
                        if callee.has_ref_locals {
                            init_ref_locals_for_fn(inst, mod, callee, fp);
                        } else {
                            let l_base: i64 = callee.param_count;
                            let l_end = l_base + callee.non_param_locals;
                            if fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS && l_base >= 0 && l_end <= MAX_FRAME_SLOTS {
                                let cfregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
                                for idx in l_base..l_end { cfregs[idx] = 0; }
                            }
                        }
                    }
                }
            },
            MemoryGrow => {
                guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
                let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
                let delta = fregs[ins.r1] as! u32;
                let prev = memory_grow(inst.mem, delta);
                fregs[ins.r0] = prev as! u32;
            },
            TableGet => {
                guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
                let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
                let raw_ref, t_g = table_get_raw(inst.tbl, fregs[ins.r1] as! u32);
                guard t_g == TrapCode.None else { return t_g; }
                fregs[ins.r0] = raw_ref;
            },
            TableSet => {
                guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
                let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
                let t_s = table_set(inst.tbl, fregs[ins.r1] as! u32, fregs[ins.r2] as! u32);
                guard t_s == TrapCode.None else { return t_s; }
            },
            F32Unary => {
                let tr_f = exec_cold_float(inst.regs[..], fp, ins);
                guard tr_f == TrapCode.None else { return tr_f; }
            },
            F32MinMax => {
                let tr_f = exec_cold_float(inst.regs[..], fp, ins);
                guard tr_f == TrapCode.None else { return tr_f; }
            },
            F64Unary => {
                let tr_f = exec_cold_float(inst.regs[..], fp, ins);
                guard tr_f == TrapCode.None else { return tr_f; }
            },
            F64MinMax => {
                let tr_f = exec_cold_float(inst.regs[..], fp, ins);
                guard tr_f == TrapCode.None else { return tr_f; }
            },
            ConvCold => {
                let tr_c = exec_cold_conv(inst.regs[..], fp, ins);
                guard tr_c == TrapCode.None else { return tr_c; }
            },
            BulkOp => {
                let tr_b = exec_cold_bulk(inst, mod, fp, ins);
                guard tr_b == TrapCode.None else { return tr_b; }
            },
            V128Load => {
                let tr_s = exec_cold_simd(inst, mod, fp, ins);
                guard tr_s == TrapCode.None else { return tr_s; }
            },
            V128Store => {
                let tr_s = exec_cold_simd(inst, mod, fp, ins);
                guard tr_s == TrapCode.None else { return tr_s; }
            },
            V128Const => {
                let tr_s = exec_cold_simd(inst, mod, fp, ins);
                guard tr_s == TrapCode.None else { return tr_s; }
            },
            SimdOp => {
                let tr_s = exec_cold_simd(inst, mod, fp, ins);
                guard tr_s == TrapCode.None else { return tr_s; }
            },
            _ => { return TrapCode.UnsupportedOpcode; },
        }
    }
    return TrapCode.None;
}

// Stack-bridge entrypoint executing a function with arguments/results passed on `inst.vs`.
fn execute_function(inst: Instance&, mod: const Module&, raw_func_idx: u32) -> TrapCode {
    let type_idx = if raw_func_idx < mod.import_func_count {
        guard raw_func_idx < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
        mod.import_funcs[raw_func_idx].type_idx
    } else {
        let ii: i64 = raw_func_idx - mod.import_func_count;
        guard ii >= 0 && ii < mod.funcs.len else { return TrapCode.InvalidFunctionIndex; }
        mod.funcs[ii].type_idx
    };
    let ft = mod.types[type_idx];
    let p_cnt: i64 = ft.param_len;
    let r_cnt: i64 = ft.result_len;

    let tr_cap = ensure_reg_capacity(inst, mod, max(max(p_cnt, r_cnt), 16), 0);
    guard tr_cap == TrapCode.None else { return tr_cap; }

    var p = p_cnt - 1;
    while p >= 0 {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        inst.regs[p] = v.bits;
        if mod.uses_v128 { inst.v128_hi[p] = v.bits_hi; }
        p -= 1;
    }

    let tr = execute_ir_entry(inst, mod, raw_func_idx);
    guard tr == TrapCode.None else { return tr; }

    let rs_i: i64 = ft.result_start;
    for i in r_cnt {
        let vt = mod.type_vals[rs_i + i];
        let hi = if vt == ValType.V128 && mod.uses_v128 { inst.v128_hi[i] } else { 0 };
        let tp = push(inst.vs, Val { kind: vt, bits: inst.regs[i], bits_hi: hi });
        guard tp == TrapCode.None else { return tp; }
    }
    return TrapCode.None;
}

// ---- Direct ValueStack numeric evaluator (used by scalar conformance unit tests) ----

fn execute_float_op(inst: Instance&, op: u8) -> TrapCode {
    if op >= OP_F32_EQ && op <= OP_F32_GE {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fa = as_f32(a); let fb = as_f32(b);
        let res = match op {
            OP_F32_EQ => fa == fb, OP_F32_NE => fa != fb, OP_F32_LT => fa < fb,
            OP_F32_GT => fa > fb, OP_F32_LE => fa <= fb, OP_F32_GE => fa >= fb, _ => false,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_F64_EQ && op <= OP_F64_GE {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fa = as_f64(a); let fb = as_f64(b);
        let res = match op {
            OP_F64_EQ => fa == fb, OP_F64_NE => fa != fb, OP_F64_LT => fa < fb,
            OP_F64_GT => fa > fb, OP_F64_LE => fa <= fb, OP_F64_GE => fa >= fb, _ => false,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_F32_ABS && op <= OP_F32_SQRT {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let x = as_f32(a);
        let res = match op {
            OP_F32_ABS => native_f32_abs(x), OP_F32_NEG => native_f32_neg(x),
            OP_F32_CEIL => native_f32_ceil(x), OP_F32_FLOOR => native_f32_floor(x),
            OP_F32_TRUNC => native_f32_trunc(x), OP_F32_NEAREST => native_f32_nearest(x),
            OP_F32_SQRT => native_f32_sqrt(x), _ => x,
        };
        return push(inst.vs, val_f32(res));
    }
    if op >= OP_F32_ADD && op <= OP_F32_COPYSIGN {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fa = as_f32(a); let fb = as_f32(b);
        let res = match op {
            OP_F32_ADD => fa + fb, OP_F32_SUB => fa - fb, OP_F32_MUL => fa * fb, OP_F32_DIV => fa / fb,
            OP_F32_MIN => native_f32_min(fa, fb), OP_F32_MAX => native_f32_max(fa, fb),
            OP_F32_COPYSIGN => native_f32_copysign(fa, fb), _ => fa,
        };
        return push(inst.vs, val_f32(res));
    }
    if op >= OP_F64_ABS && op <= OP_F64_SQRT {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let x = as_f64(a);
        let res = match op {
            OP_F64_ABS => native_f64_abs(x), OP_F64_NEG => native_f64_neg(x),
            OP_F64_CEIL => native_f64_ceil(x), OP_F64_FLOOR => native_f64_floor(x),
            OP_F64_TRUNC => native_f64_trunc(x), OP_F64_NEAREST => native_f64_nearest(x),
            OP_F64_SQRT => native_f64_sqrt(x), _ => x,
        };
        return push(inst.vs, val_f64(res));
    }
    if op >= OP_F64_ADD && op <= OP_F64_COPYSIGN {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fa = as_f64(a); let fb = as_f64(b);
        let res = match op {
            OP_F64_ADD => fa + fb, OP_F64_SUB => fa - fb, OP_F64_MUL => fa * fb, OP_F64_DIV => fa / fb,
            OP_F64_MIN => native_f64_min(fa, fb), OP_F64_MAX => native_f64_max(fa, fb),
            OP_F64_COPYSIGN => native_f64_copysign(fa, fb), _ => fa,
        };
        return push(inst.vs, val_f64(res));
    }
    return TrapCode.UnsupportedOpcode;
}

fn execute_conversion_op(inst: Instance&, op: u8) -> TrapCode {
    let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
    if op == OP_I32_WRAP_I64 { return push(inst.vs, val_u32(as_u64(v) as! u32)); }
    if op == OP_I32_TRUNC_F32_S {
        var out: i32 = 0; let rc = native_trunc_f32_s(as_f32(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_i32(out));
    }
    if op == OP_I32_TRUNC_F32_U {
        var out: u32 = 0; let rc = native_trunc_f32_u(as_f32(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_u32(out));
    }
    if op == OP_I32_TRUNC_F64_S {
        var out: i32 = 0; let rc = native_trunc_f64_s(as_f64(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_i32(out));
    }
    if op == OP_I32_TRUNC_F64_U {
        var out: u32 = 0; let rc = native_trunc_f64_u(as_f64(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_u32(out));
    }
    if op == OP_I64_EXTEND_I32_S { return push(inst.vs, val_i64(as_i32(v))); }
    if op == OP_I64_EXTEND_I32_U { return push(inst.vs, val_u64(as_u32(v))); }
    if op == OP_I64_TRUNC_F32_S {
        var out: i64 = 0; let rc = native_trunc_f32_s64(as_f32(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_i64(out));
    }
    if op == OP_I64_TRUNC_F32_U {
        var out: u64 = 0; let rc = native_trunc_f32_u64(as_f32(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_u64(out));
    }
    if op == OP_I64_TRUNC_F64_S {
        var out: i64 = 0; let rc = native_trunc_f64_s64(as_f64(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_i64(out));
    }
    if op == OP_I64_TRUNC_F64_U {
        var out: u64 = 0; let rc = native_trunc_f64_u64(as_f64(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_u64(out));
    }
    if op == OP_F32_CONVERT_I32_S { return push(inst.vs, val_f32(as_i32(v))); }
    if op == OP_F32_CONVERT_I32_U { return push(inst.vs, val_f32(as_u32(v))); }
    if op == OP_F32_CONVERT_I64_S { return push(inst.vs, val_f32(as_i64(v))); }
    if op == OP_F32_CONVERT_I64_U { return push(inst.vs, val_f32(as_u64(v))); }
    if op == OP_F32_DEMOTE_F64 { return push(inst.vs, val_f32(as_f64(v) as! f32)); }
    if op == OP_F64_CONVERT_I32_S { return push(inst.vs, val_f64(as_i32(v))); }
    if op == OP_F64_CONVERT_I32_U { return push(inst.vs, val_f64(as_u32(v))); }
    if op == OP_F64_CONVERT_I64_S { return push(inst.vs, val_f64(as_i64(v))); }
    if op == OP_F64_CONVERT_I64_U { return push(inst.vs, val_f64(as_u64(v))); }
    if op == OP_F64_PROMOTE_F32 { return push(inst.vs, val_f64(as_f32(v))); }
    if op == OP_I32_REINTERPRET_F32 { return push(inst.vs, val_u32(as_u32(v))); }
    if op == OP_I64_REINTERPRET_F64 { return push(inst.vs, val_u64(as_u64(v))); }
    if op == OP_F32_REINTERPRET_I32 { return push(inst.vs, Val { kind: ValType.F32, bits: as_u32(v) }); }
    if op == OP_F64_REINTERPRET_I64 { return push(inst.vs, Val { kind: ValType.F64, bits: as_u64(v) }); }
    if op == OP_I32_EXTEND8_S { return push(inst.vs, val_i32(((as_u32(v) & 0xFF) as! u8) as! i8)); }
    if op == OP_I32_EXTEND16_S { return push(inst.vs, val_i32(((as_u32(v) & 0xFFFF) as! u16) as! i16)); }
    if op == OP_I64_EXTEND8_S { return push(inst.vs, val_i64(((as_u64(v) & 0xFF) as! u8) as! i8)); }
    if op == OP_I64_EXTEND16_S { return push(inst.vs, val_i64(((as_u64(v) & 0xFFFF) as! u16) as! i16)); }
    if op == OP_I64_EXTEND32_S { return push(inst.vs, val_i64(((as_u64(v) & 0xFFFFFFFF) as! u32) as! i32)); }
    return TrapCode.UnsupportedOpcode;
}

fn execute_numeric_op(inst: Instance&, op: u8) -> TrapCode {
    if (op >= OP_F32_EQ && op <= OP_F64_GE) || (op >= OP_F32_ABS && op <= OP_F64_COPYSIGN) {
        return execute_float_op(inst, op);
    }
    if op >= OP_I32_WRAP_I64 && op <= OP_I64_EXTEND32_S {
        return execute_conversion_op(inst, op);
    }
    if op == OP_I32_EQZ { let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }; return push(inst.vs, val_i32(if as_i32(a) == 0 { 1 } else { 0 })); }
    if op == OP_I64_EQZ { let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }; return push(inst.vs, val_i32(if as_i64(a) == 0 { 1 } else { 0 })); }
    if op == OP_I32_CLZ { let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }; let u = as_u32(a); return push(inst.vs, val_u32(if u == 0 { 32 } else { (clz(u) - 32) as! u32 })); }
    if op == OP_I32_CTZ { let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }; let u = as_u32(a); return push(inst.vs, val_u32(if u == 0 { 32 } else { ctz(u) as! u32 })); }
    if op == OP_I32_POPCNT { let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }; return push(inst.vs, val_u32(popcount(as_u32(a)) as! u32)); }
    if op == OP_I64_CLZ { let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }; return push(inst.vs, val_u64(clz(as_u64(a)) as! u64)); }
    if op == OP_I64_CTZ { let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }; return push(inst.vs, val_u64(ctz(as_u64(a)) as! u64)); }
    if op == OP_I64_POPCNT { let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }; return push(inst.vs, val_u64(popcount(as_u64(a)) as! u64)); }

    if op >= OP_I32_EQ && op <= OP_I32_GE_U {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i32(a); let s_b = as_i32(b); let u_a = as_u32(a); let u_b = as_u32(b);
        let res = match op {
            OP_I32_EQ => s_a == s_b, OP_I32_NE => s_a != s_b,
            OP_I32_LT_S => s_a < s_b, OP_I32_LT_U => u_a < u_b,
            OP_I32_GT_S => s_a > s_b, OP_I32_GT_U => u_a > u_b,
            OP_I32_LE_S => s_a <= s_b, OP_I32_LE_U => u_a <= u_b,
            OP_I32_GE_S => s_a >= s_b, OP_I32_GE_U => u_a >= u_b, _ => false,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_I64_EQ && op <= OP_I64_GE_U {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i64(a); let s_b = as_i64(b); let u_a = as_u64(a); let u_b = as_u64(b);
        let res = match op {
            OP_I64_EQ => s_a == s_b, OP_I64_NE => s_a != s_b,
            OP_I64_LT_S => s_a < s_b, OP_I64_LT_U => u_a < u_b,
            OP_I64_GT_S => s_a > s_b, OP_I64_GT_U => u_a > u_b,
            OP_I64_LE_S => s_a <= s_b, OP_I64_LE_U => u_a <= u_b,
            OP_I64_GE_S => s_a >= s_b, OP_I64_GE_U => u_a >= u_b, _ => false,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_I32_ADD && op <= OP_I32_ROTR {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i32(a); let s_b = as_i32(b); let u_a = as_u32(a); let u_b = as_u32(b);
        if op == OP_I32_ADD { return push(inst.vs, val_u32(u_a + u_b)); }
        if op == OP_I32_SUB { return push(inst.vs, val_u32(u_a - u_b)); }
        if op == OP_I32_MUL { return push(inst.vs, val_u32(u_a * u_b)); }
        if op == OP_I32_DIV_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            guard !(s_a == (-2147483647 - 1) && s_b == -1) else { return TrapCode.IntegerOverflow; }
            let q, _ = wasm_div_rem_i32_s(s_a, s_b);
            return push(inst.vs, val_i32(q));
        }
        if op == OP_I32_DIV_U { guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }; return push(inst.vs, val_u32(u_a / u_b)); }
        if op == OP_I32_REM_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            if s_a == (-2147483647 - 1) && s_b == -1 { return push(inst.vs, val_i32(0)); }
            let _, rem = wasm_div_rem_i32_s(s_a, s_b);
            return push(inst.vs, val_i32(rem));
        }
        if op == OP_I32_REM_U { guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }; return push(inst.vs, val_u32(u_a % u_b)); }
        if op == OP_I32_AND { return push(inst.vs, val_u32(u_a & u_b)); }
        if op == OP_I32_OR { return push(inst.vs, val_u32(u_a | u_b)); }
        if op == OP_I32_XOR { return push(inst.vs, val_u32(u_a ^ u_b)); }
        if op == OP_I32_SHL { return push(inst.vs, val_u32(u_a << (u_b & 31))); }
        if op == OP_I32_SHR_S { return push(inst.vs, val_i32(s_a >> (u_b & 31))); }
        if op == OP_I32_SHR_U { return push(inst.vs, val_u32(u_a >> (u_b & 31))); }
        if op == OP_I32_ROTL { return push(inst.vs, val_u32(core::rotl32(u_a, u_b))); }
        if op == OP_I32_ROTR { return push(inst.vs, val_u32(core::rotr32(u_a, u_b))); }
    }
    if op >= OP_I64_ADD && op <= OP_I64_ROTR {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i64(a); let s_b = as_i64(b); let u_a = as_u64(a); let u_b = as_u64(b);
        if op == OP_I64_ADD { return push(inst.vs, val_u64(u_a + u_b)); }
        if op == OP_I64_SUB { return push(inst.vs, val_u64(u_a - u_b)); }
        if op == OP_I64_MUL { return push(inst.vs, val_u64(u_a * u_b)); }
        if op == OP_I64_DIV_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            guard !(s_a == (-9223372036854775807 - 1) && s_b == -1) else { return TrapCode.IntegerOverflow; }
            let q, _ = wasm_div_rem_i64_s(s_a, s_b);
            return push(inst.vs, val_i64(q));
        }
        if op == OP_I64_DIV_U { guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }; return push(inst.vs, val_u64(u_a / u_b)); }
        if op == OP_I64_REM_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            if s_a == (-9223372036854775807 - 1) && s_b == -1 { return push(inst.vs, val_i64(0)); }
            let _, rem = wasm_div_rem_i64_s(s_a, s_b);
            return push(inst.vs, val_i64(rem));
        }
        if op == OP_I64_REM_U { guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }; return push(inst.vs, val_u64(u_a % u_b)); }
        if op == OP_I64_AND { return push(inst.vs, val_u64(u_a & u_b)); }
        if op == OP_I64_OR { return push(inst.vs, val_u64(u_a | u_b)); }
        if op == OP_I64_XOR { return push(inst.vs, val_u64(u_a ^ u_b)); }
        let sh = (u_b & 63) as! u32;
        if op == OP_I64_SHL { return push(inst.vs, val_u64(u_a << sh)); }
        if op == OP_I64_SHR_S { return push(inst.vs, val_i64(s_a >> sh)); }
        if op == OP_I64_SHR_U { return push(inst.vs, val_u64(u_a >> sh)); }
        if op == OP_I64_ROTL { return push(inst.vs, val_u64(core::rotl64(u_a, sh))); }
        if op == OP_I64_ROTR { return push(inst.vs, val_u64(core::rotr64(u_a, sh))); }
    }
    return TrapCode.UnsupportedOpcode;
}
