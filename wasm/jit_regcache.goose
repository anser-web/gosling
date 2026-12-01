// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// O(1) bitmask + direct-mapped (`u8[256]`) basic-block & inner-loop GPR/XMM register cache.
// Also tracks basic-block linear-memory bounds checks (`mchk_*`) and loop-pinned `CTX_CONSTS`
// GPR (`consts_gpr`) with 100% compile-time BCE elision (`0` kept checks).
namespace gosling;

import std;
import .jit_x64;

const RC_GPR_COUNT:  i64 = 6;
const RC_XMM_COUNT:  i64 = 8;
const RC_GPR_MASK:   u8  = 0x3F;
const RC_XMM_MASK:   u8  = 0xFF;
const RC_NO_SLOT:    u8  = 0;    // 0 = absent, 1..N = slot (val - 1); zero-init is already empty
const RC_NO_PROTECT: u8  = 0xFF;

// Fixed-size register cache (zero data stacks; lives on host stack).
// Invariant: any virtual register `vreg` resides in at most ONE cache (GPR or XMM, never both).
struct RegCache {
    g_vreg:            u8[6]   = [0, 0, 0, 0, 0, 0],
    g_age:             u32[6]  = [0, 0, 0, 0, 0, 0],
    x_vreg:            u8[8]   = [0, 0, 0, 0, 0, 0, 0, 0],
    x_age:             u32[8]  = [0, 0, 0, 0, 0, 0, 0, 0],
    g_slot:            u8[256] = default<u8[256]>(),
    x_slot:            u8[256] = default<u8[256]>(),
    g_valid:           u8      = 0,
    g_dirty:           u8      = 0,
    g_pinned:          u8      = 0,
    x_valid:           u8      = 0,
    x_dirty:           u8      = 0,
    x_pinned:          u8      = 0,
    x_is_f64:          u8      = 0,
    consts_gpr:        u8      = RC_NO_PROTECT,
    mchk_hoist_active: bool    = false,
    mchk_hoist_vreg:   u8      = 0,
    mchk_valid:        bool    = false,
    mchk_wrap32:       bool    = false,
    mchk_vreg:         u8      = 0,
    mchk_width:        u8      = 0,
    mchk_off:          u32     = 0,
    clock:             u32     = 0,
}

inline fn rc_reg_off(vreg: u8) -> i32 {
    return (vreg as i32) * 8;
}

inline fn rc_bit(slot: i64) -> u8 {
    return ((1 as u32) << ((slot & 7) as! u32)) as! u8;
}

checkfree inline fn rc_ctz_slot(mask: u8) -> i64 {
    return ctz(mask) & 7;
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

inline fn rc_gpr_prot_bit(phys: u8) -> u8 {
    return match phys {
        RSI => 1,
        RDI => 2,
        R8 => 4,
        R9 => 8,
        R10 => 16,
        R11 => 32,
        _ => 0,
    };
}

inline fn rc_xmm_phys(slot: i64) -> u8 {
    return (slot + 2) as! u8;
}

inline fn rc_xmm_prot_bit(phys: u8) -> u8 {
    if phys >= 2 && phys < 10 {
        return ((1 as u32) << (phys - 2)) as! u8;
    }
    return 0;
}

inline fn rc_xmm_is_f64(rc: const RegCache&, slot: i64) -> bool {
    return (rc.x_is_f64 & rc_bit(slot)) != 0;
}

inline fn rc_store_xmm(c: u8[>..]&, vreg: u8, xmm: u8, is_f64: bool) {
    let off = rc_reg_off(vreg);
    if !is_f64 {
        x64_store_imm_disp(c, true, R12, off, 0);
    }
    x64_xmm_store_disp(c, is_f64, R12, off, xmm);
}

inline fn rc_find_gpr(rc: const RegCache&, vreg: u8) -> i64 {
    let raw: i64 = rc.g_slot[vreg];
    return if raw > 0 && raw <= RC_GPR_COUNT { raw - 1 } else { -1 };
}

inline fn rc_find_xmm(rc: const RegCache&, vreg: u8) -> i64 {
    let raw: i64 = rc.x_slot[vreg];
    return if raw > 0 && raw <= RC_XMM_COUNT { raw - 1 } else { -1 };
}

inline fn rc_invalidate_mchk(rc: RegCache&, vreg: u8) {
    if rc.mchk_valid && rc.mchk_vreg == vreg {
        rc.mchk_valid = false;
    }
}

fn rc_evict_gpr_vreg(c: u8[>..]&, rc: RegCache&, vreg: u8) {
    let raw: i64 = rc.g_slot[vreg];
    guard raw > 0 && raw <= RC_GPR_COUNT else { return; }
    let s = raw - 1;
    let bit = rc_bit(s);
    if (rc.g_dirty & bit) != 0 {
        x64_store_disp(c, true, R12, rc_reg_off(vreg), rc_gpr_phys(s));
    }
    rc.g_slot[vreg] = RC_NO_SLOT;
    rc.g_valid &= ~bit;
    rc.g_dirty &= ~bit;
    rc.g_pinned &= ~bit;
}

fn rc_evict_xmm_vreg(c: u8[>..]&, rc: RegCache&, vreg: u8) {
    let raw: i64 = rc.x_slot[vreg];
    guard raw > 0 && raw <= RC_XMM_COUNT else { return; }
    let s = raw - 1;
    let bit = rc_bit(s);
    if (rc.x_dirty & bit) != 0 {
        rc_store_xmm(c, vreg, rc_xmm_phys(s), (rc.x_is_f64 & bit) != 0);
    }
    rc.x_slot[vreg] = RC_NO_SLOT;
    rc.x_valid &= ~bit;
    rc.x_dirty &= ~bit;
    rc.x_pinned &= ~bit;
}

inline fn rc_mark_gpr_dirty(rc: RegCache&, vreg: u8) {
    rc_invalidate_mchk(rc, vreg);
    let raw: i64 = rc.g_slot[vreg];
    if raw > 0 && raw <= RC_GPR_COUNT {
        let s = raw - 1;
        rc.g_dirty |= rc_bit(s);
        rc.clock += 1;
        rc.g_age[s] = rc.clock;
    }
}

checkfree fn rc_pick_slot(valid: u8, pinned: u8, prot_mask: u8, slot_mask: u8, ages: const u32[:]) -> i64 {
    let free = (~(valid | pinned | prot_mask)) & slot_mask;
    if free != 0 {
        return rc_ctz_slot(free);
    }
    var cand = (~(pinned | prot_mask)) & slot_mask;
    if cand == 0 {
        cand = (~prot_mask) & slot_mask;
    }
    guard cand != 0 else { return 0; }
    var best = rc_ctz_slot(cand);
    var best_age: u32 = if best >= 0 && best < ages.len { ages[best] } else { 0xFFFFFFFF };
    cand &= cand - 1;
    while cand != 0 {
        let s = rc_ctz_slot(cand);
        if s >= 0 && s < ages.len {
            let age = ages[s];
            if age < best_age {
                best_age = age;
                best = s;
            }
        }
        cand &= cand - 1;
    }
    return best;
}

// Loads `vreg` into a cached GPR (64-bit load) if absent and returns its physical GPR id.
fn rc_get_gpr(c: u8[>..]&, rc: RegCache&, vreg: u8, prot1: u8 = RC_NO_PROTECT, prot2: u8 = RC_NO_PROTECT) -> u8 {
    let raw: i64 = rc.g_slot[vreg];
    if raw > 0 && raw <= RC_GPR_COUNT {
        let hit = raw - 1;
        rc.clock += 1;
        rc.g_age[hit] = rc.clock;
        return rc_gpr_phys(hit);
    }
    if rc.x_slot[vreg] != RC_NO_SLOT {
        rc_evict_xmm_vreg(c, rc, vreg);
    }
    let pm = rc_gpr_prot_bit(prot1) | rc_gpr_prot_bit(prot2) | rc_gpr_prot_bit(rc.consts_gpr);
    let slot = rc_pick_slot(rc.g_valid, rc.g_pinned, pm, RC_GPR_MASK, rc.g_age[..]);
    guard slot >= 0 && slot < RC_GPR_COUNT else { return RSI; }
    let bit = rc_bit(slot);
    let phys = rc_gpr_phys(slot);
    if (rc.g_valid & bit) != 0 {
        let old_v = rc.g_vreg[slot];
        if (rc.g_dirty & bit) != 0 {
            x64_store_disp(c, true, R12, rc_reg_off(old_v), phys);
        }
        rc.g_slot[old_v] = RC_NO_SLOT;
    }
    x64_load_disp(c, true, phys, R12, rc_reg_off(vreg));
    rc.clock += 1;
    rc.g_vreg[slot] = vreg;
    rc.g_slot[vreg] = (slot + 1) as! u8;
    rc.g_valid |= bit;
    rc.g_dirty &= ~bit;
    rc.g_pinned &= ~bit;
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
    rc_invalidate_mchk(rc, vreg);
    let xraw: i64 = rc.x_slot[vreg];
    if xraw > 0 && xraw <= RC_XMM_COUNT {
        let xb = rc_bit(xraw - 1);
        rc.x_slot[vreg] = RC_NO_SLOT;
        rc.x_valid &= ~xb;
        rc.x_dirty &= ~xb;
        rc.x_pinned &= ~xb;
    }
    let raw: i64 = rc.g_slot[vreg];
    if raw > 0 && raw <= RC_GPR_COUNT {
        let hit = raw - 1;
        rc.clock += 1;
        rc.g_dirty |= rc_bit(hit);
        rc.g_age[hit] = rc.clock;
        return rc_gpr_phys(hit);
    }
    let pm = rc_gpr_prot_bit(prot1) | rc_gpr_prot_bit(prot2) | rc_gpr_prot_bit(rc.consts_gpr);
    let slot = rc_pick_slot(rc.g_valid, rc.g_pinned, pm, RC_GPR_MASK, rc.g_age[..]);
    guard slot >= 0 && slot < RC_GPR_COUNT else { return RSI; }
    let bit = rc_bit(slot);
    let phys = rc_gpr_phys(slot);
    if (rc.g_valid & bit) != 0 {
        let old_v = rc.g_vreg[slot];
        if (rc.g_dirty & bit) != 0 {
            x64_store_disp(c, true, R12, rc_reg_off(old_v), phys);
        }
        rc.g_slot[old_v] = RC_NO_SLOT;
    }
    rc.clock += 1;
    rc.g_vreg[slot] = vreg;
    rc.g_slot[vreg] = (slot + 1) as! u8;
    rc.g_valid |= bit;
    rc.g_dirty |= bit;
    rc.g_pinned &= ~bit;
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
    let raw: i64 = rc.x_slot[vreg];
    if raw > 0 && raw <= RC_XMM_COUNT {
        let hit = raw - 1;
        if rc_xmm_is_f64(rc, hit) == is_f64 {
            rc.clock += 1;
            rc.x_age[hit] = rc.clock;
            return rc_xmm_phys(hit);
        }
        rc_evict_xmm_vreg(c, rc, vreg);
    }
    if rc.g_slot[vreg] != RC_NO_SLOT {
        rc_evict_gpr_vreg(c, rc, vreg);
    }
    let pm = rc_xmm_prot_bit(prot1) | rc_xmm_prot_bit(prot2);
    let slot = rc_pick_slot(rc.x_valid, rc.x_pinned, pm, RC_XMM_MASK, rc.x_age[..]);
    guard slot >= 0 && slot < RC_XMM_COUNT else { return 2; }
    let bit = rc_bit(slot);
    let phys = rc_xmm_phys(slot);
    if (rc.x_valid & bit) != 0 {
        let old_v = rc.x_vreg[slot];
        if (rc.x_dirty & bit) != 0 {
            rc_store_xmm(c, old_v, phys, (rc.x_is_f64 & bit) != 0);
        }
        rc.x_slot[old_v] = RC_NO_SLOT;
    }
    x64_xmm_load_disp(c, is_f64, phys, R12, rc_reg_off(vreg));
    rc.clock += 1;
    rc.x_vreg[slot] = vreg;
    rc.x_slot[vreg] = (slot + 1) as! u8;
    rc.x_valid |= bit;
    rc.x_dirty &= ~bit;
    rc.x_pinned &= ~bit;
    if is_f64 { rc.x_is_f64 |= bit; } else { rc.x_is_f64 &= ~bit; }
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
    rc_invalidate_mchk(rc, vreg);
    let graw: i64 = rc.g_slot[vreg];
    if graw > 0 && graw <= RC_GPR_COUNT {
        let gb = rc_bit(graw - 1);
        rc.g_slot[vreg] = RC_NO_SLOT;
        rc.g_valid &= ~gb;
        rc.g_dirty &= ~gb;
        rc.g_pinned &= ~gb;
    }
    let raw: i64 = rc.x_slot[vreg];
    if raw > 0 && raw <= RC_XMM_COUNT {
        let hit = raw - 1;
        let hb = rc_bit(hit);
        rc.clock += 1;
        rc.x_dirty |= hb;
        if is_f64 { rc.x_is_f64 |= hb; } else { rc.x_is_f64 &= ~hb; }
        rc.x_age[hit] = rc.clock;
        return rc_xmm_phys(hit);
    }
    let pm = rc_xmm_prot_bit(prot1) | rc_xmm_prot_bit(prot2);
    let slot = rc_pick_slot(rc.x_valid, rc.x_pinned, pm, RC_XMM_MASK, rc.x_age[..]);
    guard slot >= 0 && slot < RC_XMM_COUNT else { return 2; }
    let bit = rc_bit(slot);
    let phys = rc_xmm_phys(slot);
    if (rc.x_valid & bit) != 0 {
        let old_v = rc.x_vreg[slot];
        if (rc.x_dirty & bit) != 0 {
            rc_store_xmm(c, old_v, phys, (rc.x_is_f64 & bit) != 0);
        }
        rc.x_slot[old_v] = RC_NO_SLOT;
    }
    rc.clock += 1;
    rc.x_vreg[slot] = vreg;
    rc.x_slot[vreg] = (slot + 1) as! u8;
    rc.x_valid |= bit;
    rc.x_dirty |= bit;
    rc.x_pinned &= ~bit;
    if is_f64 { rc.x_is_f64 |= bit; } else { rc.x_is_f64 &= ~bit; }
    rc.x_age[slot] = rc.clock;
    return phys;
}

// Pins a preloaded GPR slot for a promoted inner loop.
inline fn rc_pin_gpr(rc: RegCache&, slot: i64, vreg: u8, dirty: bool) {
    guard slot >= 0 && slot < RC_GPR_COUNT else { return; }
    let bit = rc_bit(slot);
    rc.g_vreg[slot] = vreg;
    rc.g_slot[vreg] = (slot + 1) as! u8;
    rc.g_valid |= bit;
    if dirty { rc.g_dirty |= bit; } else { rc.g_dirty &= ~bit; }
    rc.g_pinned |= bit;
    rc.clock += 1;
    rc.g_age[slot] = rc.clock;
}

// Pins a preloaded XMM slot for a promoted inner loop.
inline fn rc_pin_xmm(rc: RegCache&, slot: i64, vreg: u8, dirty: bool, is_f64: bool) {
    guard slot >= 0 && slot < RC_XMM_COUNT else { return; }
    let bit = rc_bit(slot);
    rc.x_vreg[slot] = vreg;
    rc.x_slot[vreg] = (slot + 1) as! u8;
    rc.x_valid |= bit;
    if dirty { rc.x_dirty |= bit; } else { rc.x_dirty &= ~bit; }
    rc.x_pinned |= bit;
    if is_f64 { rc.x_is_f64 |= bit; } else { rc.x_is_f64 &= ~bit; }
    rc.clock += 1;
    rc.x_age[slot] = rc.clock;
}

// Emits stores for dirty slots matching `gm`/`xm` bitmasks (O(popcount) with zero work when empty).
inline fn rc_flush_masks(c: u8[>..]&, rc: const RegCache&, gm_in: u8, xm_in: u8) {
    var gm = gm_in;
    while gm != 0 {
        let s = rc_ctz_slot(gm);
        if s >= 0 && s < RC_GPR_COUNT {
            x64_store_disp(c, true, R12, rc_reg_off(rc.g_vreg[s]), rc_gpr_phys(s));
        }
        gm &= gm - 1;
    }
    var xm = xm_in;
    while xm != 0 {
        let s = rc_ctz_slot(xm);
        if s >= 0 && s < RC_XMM_COUNT {
            rc_store_xmm(c, rc.x_vreg[s], rc_xmm_phys(s), rc_xmm_is_f64(rc, s));
        }
        xm &= xm - 1;
    }
}

// Emits stores for all dirty cached registers without clearing cache state (taken branch path).
inline fn rc_flush_dirty_keep(c: u8[>..]&, rc: const RegCache&) {
    rc_flush_masks(c, rc, rc.g_valid & rc.g_dirty, rc.x_valid & rc.x_dirty);
}

// Flushes only dirty unpinned slots (used on promoted inner-loop back-edges).
inline fn rc_flush_unpinned_dirty_keep(c: u8[>..]&, rc: const RegCache&) {
    rc_flush_masks(
        c, rc,
        rc.g_valid & rc.g_dirty & (~rc.g_pinned),
        rc.x_valid & rc.x_dirty & (~rc.x_pinned),
    );
}

// Clears all cache metadata without emitting memory stores (used on dead-frame function returns).
fn rc_clear_no_flush(rc: RegCache&) {
    rc.consts_gpr = RC_NO_PROTECT;
    rc.mchk_hoist_active = false;
    rc.mchk_hoist_vreg = 0;
    rc.mchk_valid = false;
    if (rc.g_valid | rc.x_valid) == 0 { return; }
    var gv = rc.g_valid;
    while gv != 0 {
        let s = rc_ctz_slot(gv);
        if s >= 0 && s < RC_GPR_COUNT { rc.g_slot[rc.g_vreg[s]] = RC_NO_SLOT; }
        gv &= gv - 1;
    }
    var xv = rc.x_valid;
    while xv != 0 {
        let s = rc_ctz_slot(xv);
        if s >= 0 && s < RC_XMM_COUNT { rc.x_slot[rc.x_vreg[s]] = RC_NO_SLOT; }
        xv &= xv - 1;
    }
    rc.g_valid = 0;
    rc.g_dirty = 0;
    rc.g_pinned = 0;
    rc.x_valid = 0;
    rc.x_dirty = 0;
    rc.x_pinned = 0;
}

// Emits stores for all dirty cached registers and invalidates the entire cache (unpinning all).
fn rc_flush_all_and_clear(c: u8[>..]&, rc: RegCache&) {
    rc.consts_gpr = RC_NO_PROTECT;
    rc.mchk_hoist_active = false;
    rc.mchk_hoist_vreg = 0;
    rc.mchk_valid = false;
    if (rc.g_valid | rc.x_valid) == 0 { return; }
    rc_flush_dirty_keep(c, rc);
    rc_clear_no_flush(rc);
}
