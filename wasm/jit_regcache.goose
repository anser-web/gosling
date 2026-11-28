// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Linear-time O(1)-per-op basic-block + inner-loop GPR & XMM register cache for gosling JIT.
// Caches virtual Wasm frame slots (`r12 + vreg*8`) in 6 GPRs (`rsi, rdi, r8..r11`) and
// 6 XMMs (`xmm2..xmm7`). Every cache op emits only MOV/MOVSD/MOVSS, preserving all scratch
// registers (`rax, rcx, rdx, xmm0, xmm1`) and CPU EFLAGS.
namespace gosling;

import std;
import .jit_x64;

const RC_GPR_COUNT:  i64 = 6;
const RC_XMM_COUNT:  i64 = 6;
const RC_NO_PROTECT: u8  = 0xFF;

// Fixed-size register cache (zero data stacks; lives on host stack).
// Invariant: any virtual register `vreg` resides in at most ONE cache (GPR or XMM, never both).
struct RegCache {
    g_vreg:   u8[6]   = [0, 0, 0, 0, 0, 0],
    g_valid:  bool[6] = [false, false, false, false, false, false],
    g_dirty:  bool[6] = [false, false, false, false, false, false],
    g_pinned: bool[6] = [false, false, false, false, false, false],
    g_age:    u32[6]  = [0, 0, 0, 0, 0, 0],
    x_vreg:   u8[6]   = [0, 0, 0, 0, 0, 0],
    x_valid:  bool[6] = [false, false, false, false, false, false],
    x_dirty:  bool[6] = [false, false, false, false, false, false],
    x_pinned: bool[6] = [false, false, false, false, false, false],
    x_is_f64: bool[6] = [false, false, false, false, false, false],
    x_age:    u32[6]  = [0, 0, 0, 0, 0, 0],
    clock:    u32     = 0,
}

inline fn rc_reg_off(vreg: u8) -> i32 {
    return (vreg as i32) * 8;
}

inline fn rc_gpr_phys(slot: i64) -> u8 {
    return match slot {
        0 => RSI,
        1 => RDI,
        2 => R8,
        3 => R9,
        4 => R10,
        _ => R11,
    };
}

inline fn rc_xmm_phys(slot: i64) -> u8 {
    return (slot + 2) as! u8;
}

inline fn rc_store_xmm(c: u8[>..]&, vreg: u8, xmm: u8, is_f64: bool) {
    let off = rc_reg_off(vreg);
    if !is_f64 {
        x64_store_imm_disp(c, true, R12, off, 0);
    }
    x64_xmm_store_disp(c, is_f64, R12, off, xmm);
}

fn rc_find_gpr(rc: const RegCache&, vreg: u8) -> i64 {
    for i in RC_GPR_COUNT {
        if rc.g_valid[i] && rc.g_vreg[i] == vreg { return i; }
    }
    return -1;
}

fn rc_find_xmm(rc: const RegCache&, vreg: u8) -> i64 {
    for i in RC_XMM_COUNT {
        if rc.x_valid[i] && rc.x_vreg[i] == vreg { return i; }
    }
    return -1;
}

fn rc_evict_gpr_vreg(c: u8[>..]&, rc: RegCache&, vreg: u8) {
    let s = rc_find_gpr(rc, vreg);
    if s >= 0 && s < RC_GPR_COUNT {
        if rc.g_dirty[s] {
            x64_store_disp(c, true, R12, rc_reg_off(vreg), rc_gpr_phys(s));
        }
        rc.g_valid[s] = false;
        rc.g_dirty[s] = false;
        rc.g_pinned[s] = false;
    }
}

fn rc_evict_xmm_vreg(c: u8[>..]&, rc: RegCache&, vreg: u8) {
    let s = rc_find_xmm(rc, vreg);
    if s >= 0 && s < RC_XMM_COUNT {
        if rc.x_dirty[s] {
            rc_store_xmm(c, vreg, rc_xmm_phys(s), rc.x_is_f64[s]);
        }
        rc.x_valid[s] = false;
        rc.x_dirty[s] = false;
        rc.x_pinned[s] = false;
    }
}

fn rc_mark_gpr_dirty(rc: RegCache&, vreg: u8) {
    let s = rc_find_gpr(rc, vreg);
    if s >= 0 && s < RC_GPR_COUNT {
        rc.g_dirty[s] = true;
        rc.clock += 1;
        rc.g_age[s] = rc.clock;
    }
}

fn rc_pick_gpr_slot(rc: const RegCache&, prot1: u8, prot2: u8) -> i64 {
    for i in RC_GPR_COUNT {
        let p = rc_gpr_phys(i);
        if !rc.g_valid[i] && !rc.g_pinned[i] && p != prot1 && p != prot2 { return i; }
    }
    var best:     i64 = -1;
    var best_age: u32 = 0xFFFFFFFF;
    for i in RC_GPR_COUNT {
        let p = rc_gpr_phys(i);
        if rc.g_pinned[i] || p == prot1 || p == prot2 { continue; }
        if rc.g_age[i] < best_age {
            best_age = rc.g_age[i];
            best = i;
        }
    }
    if best >= 0 { return best; }
    for i in RC_GPR_COUNT {
        let p = rc_gpr_phys(i);
        if p != prot1 && p != prot2 { return i; }
    }
    return 0;
}

fn rc_pick_xmm_slot(rc: const RegCache&, prot1: u8, prot2: u8) -> i64 {
    for i in RC_XMM_COUNT {
        let p = rc_xmm_phys(i);
        if !rc.x_valid[i] && !rc.x_pinned[i] && p != prot1 && p != prot2 { return i; }
    }
    var best:     i64 = -1;
    var best_age: u32 = 0xFFFFFFFF;
    for i in RC_XMM_COUNT {
        let p = rc_xmm_phys(i);
        if rc.x_pinned[i] || p == prot1 || p == prot2 { continue; }
        if rc.x_age[i] < best_age {
            best_age = rc.x_age[i];
            best = i;
        }
    }
    if best >= 0 { return best; }
    for i in RC_XMM_COUNT {
        let p = rc_xmm_phys(i);
        if p != prot1 && p != prot2 { return i; }
    }
    return 0;
}

// Loads `vreg` into a cached GPR (64-bit load) if absent and returns its physical GPR id.
fn rc_get_gpr(c: u8[>..]&, rc: RegCache&, vreg: u8, prot1: u8 = RC_NO_PROTECT, prot2: u8 = RC_NO_PROTECT) -> u8 {
    let hit = rc_find_gpr(rc, vreg);
    if hit >= 0 && hit < RC_GPR_COUNT {
        rc.clock += 1;
        rc.g_age[hit] = rc.clock;
        return rc_gpr_phys(hit);
    }
    rc_evict_xmm_vreg(c, rc, vreg);
    let slot = rc_pick_gpr_slot(rc, prot1, prot2);
    guard slot >= 0 && slot < RC_GPR_COUNT else { return RSI; }
    let phys = rc_gpr_phys(slot);
    if rc.g_valid[slot] && rc.g_dirty[slot] {
        x64_store_disp(c, true, R12, rc_reg_off(rc.g_vreg[slot]), phys);
    }
    x64_load_disp(c, true, phys, R12, rc_reg_off(vreg));
    rc.clock += 1;
    rc.g_vreg[slot] = vreg;
    rc.g_valid[slot] = true;
    rc.g_dirty[slot] = false;
    rc.g_pinned[slot] = false;
    rc.g_age[slot] = rc.clock;
    return phys;
}

// Allocates a dirty destination GPR for `vreg` (drops any stale XMM copy without flushing).
fn rc_alloc_gpr_dst(
    c:     u8[>..]&,
    rc:    RegCache&,
    vreg:  u8,
    prot1: u8 = RC_NO_PROTECT,
    prot2: u8 = RC_NO_PROTECT,
) -> u8 {
    let xs = rc_find_xmm(rc, vreg);
    if xs >= 0 && xs < RC_XMM_COUNT {
        rc.x_valid[xs] = false;
        rc.x_dirty[xs] = false;
        rc.x_pinned[xs] = false;
    }
    let hit = rc_find_gpr(rc, vreg);
    if hit >= 0 && hit < RC_GPR_COUNT {
        rc.clock += 1;
        rc.g_dirty[hit] = true;
        rc.g_age[hit] = rc.clock;
        return rc_gpr_phys(hit);
    }
    let slot = rc_pick_gpr_slot(rc, prot1, prot2);
    guard slot >= 0 && slot < RC_GPR_COUNT else { return RSI; }
    let phys = rc_gpr_phys(slot);
    if rc.g_valid[slot] && rc.g_dirty[slot] {
        x64_store_disp(c, true, R12, rc_reg_off(rc.g_vreg[slot]), phys);
    }
    rc.clock += 1;
    rc.g_vreg[slot] = vreg;
    rc.g_valid[slot] = true;
    rc.g_dirty[slot] = true;
    rc.g_pinned[slot] = false;
    rc.g_age[slot] = rc.clock;
    return phys;
}

// Loads `vreg` into a cached XMM register (`f64` or `f32`) if absent and returns its XMM id.
fn rc_get_xmm(
    c:      u8[>..]&,
    rc:     RegCache&,
    vreg:   u8,
    is_f64: bool,
    prot1:  u8 = RC_NO_PROTECT,
    prot2:  u8 = RC_NO_PROTECT,
) -> u8 {
    let hit = rc_find_xmm(rc, vreg);
    if hit >= 0 && hit < RC_XMM_COUNT {
        if rc.x_is_f64[hit] == is_f64 {
            rc.clock += 1;
            rc.x_age[hit] = rc.clock;
            return rc_xmm_phys(hit);
        }
        rc_evict_xmm_vreg(c, rc, vreg);
    }
    rc_evict_gpr_vreg(c, rc, vreg);
    let slot = rc_pick_xmm_slot(rc, prot1, prot2);
    guard slot >= 0 && slot < RC_XMM_COUNT else { return 2; }
    let phys = rc_xmm_phys(slot);
    if rc.x_valid[slot] && rc.x_dirty[slot] {
        rc_store_xmm(c, rc.x_vreg[slot], phys, rc.x_is_f64[slot]);
    }
    x64_xmm_load_disp(c, is_f64, phys, R12, rc_reg_off(vreg));
    rc.clock += 1;
    rc.x_vreg[slot] = vreg;
    rc.x_valid[slot] = true;
    rc.x_dirty[slot] = false;
    rc.x_pinned[slot] = false;
    rc.x_is_f64[slot] = is_f64;
    rc.x_age[slot] = rc.clock;
    return phys;
}

// Allocates a dirty destination XMM for `vreg` (drops any stale GPR copy without flushing).
fn rc_alloc_xmm_dst(
    c:      u8[>..]&,
    rc:     RegCache&,
    vreg:   u8,
    is_f64: bool,
    prot1:  u8 = RC_NO_PROTECT,
    prot2:  u8 = RC_NO_PROTECT,
) -> u8 {
    let gs = rc_find_gpr(rc, vreg);
    if gs >= 0 && gs < RC_GPR_COUNT {
        rc.g_valid[gs] = false;
        rc.g_dirty[gs] = false;
        rc.g_pinned[gs] = false;
    }
    let hit = rc_find_xmm(rc, vreg);
    if hit >= 0 && hit < RC_XMM_COUNT {
        rc.clock += 1;
        rc.x_dirty[hit] = true;
        rc.x_is_f64[hit] = is_f64;
        rc.x_age[hit] = rc.clock;
        return rc_xmm_phys(hit);
    }
    let slot = rc_pick_xmm_slot(rc, prot1, prot2);
    guard slot >= 0 && slot < RC_XMM_COUNT else { return 2; }
    let phys = rc_xmm_phys(slot);
    if rc.x_valid[slot] && rc.x_dirty[slot] {
        rc_store_xmm(c, rc.x_vreg[slot], phys, rc.x_is_f64[slot]);
    }
    rc.clock += 1;
    rc.x_vreg[slot] = vreg;
    rc.x_valid[slot] = true;
    rc.x_dirty[slot] = true;
    rc.x_pinned[slot] = false;
    rc.x_is_f64[slot] = is_f64;
    rc.x_age[slot] = rc.clock;
    return phys;
}

// Emits stores for all dirty cached registers without clearing cache state (taken branch path).
fn rc_flush_dirty_keep(c: u8[>..]&, rc: const RegCache&) {
    for i in RC_GPR_COUNT {
        if rc.g_valid[i] && rc.g_dirty[i] {
            x64_store_disp(c, true, R12, rc_reg_off(rc.g_vreg[i]), rc_gpr_phys(i));
        }
    }
    for i in RC_XMM_COUNT {
        if rc.x_valid[i] && rc.x_dirty[i] {
            rc_store_xmm(c, rc.x_vreg[i], rc_xmm_phys(i), rc.x_is_f64[i]);
        }
    }
}

// Flushes only dirty unpinned slots (used on promoted inner-loop back-edges).
fn rc_flush_unpinned_dirty_keep(c: u8[>..]&, rc: const RegCache&) {
    for i in RC_GPR_COUNT {
        if rc.g_valid[i] && rc.g_dirty[i] && !rc.g_pinned[i] {
            x64_store_disp(c, true, R12, rc_reg_off(rc.g_vreg[i]), rc_gpr_phys(i));
        }
    }
    for i in RC_XMM_COUNT {
        if rc.x_valid[i] && rc.x_dirty[i] && !rc.x_pinned[i] {
            rc_store_xmm(c, rc.x_vreg[i], rc_xmm_phys(i), rc.x_is_f64[i]);
        }
    }
}

// Emits stores for all dirty cached registers and invalidates the entire cache (unpinning all).
fn rc_flush_all_and_clear(c: u8[>..]&, rc: RegCache&) {
    rc_flush_dirty_keep(c, rc);
    for i in RC_GPR_COUNT {
        rc.g_valid[i] = false;
        rc.g_dirty[i] = false;
        rc.g_pinned[i] = false;
    }
    for i in RC_XMM_COUNT {
        rc.x_valid[i] = false;
        rc.x_dirty[i] = false;
        rc.x_pinned[i] = false;
    }
}
