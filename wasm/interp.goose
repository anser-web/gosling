// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly Register-Machine IR hot interpreter loop and entry dispatch.
// Implements W3C WebAssembly 1.0/2.0 with block fuel metering, unboxed u64 register frames,
// and u64 effective memory bounds checks.
namespace gosling;

import std;
import binary;
import core;
import .types;
import .opcodes;
import .ir;
import .memory;
import .table;
import .stack;
import .module;
import .state;
import .interp_cold;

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
