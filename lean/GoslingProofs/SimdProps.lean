-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.SimdExec

namespace GoslingProofs.SimdProps

open GoslingProofs.Gen.SimdExec
open GoslingProofs.BitLemmas

-- Helper bitvector views for v128 lane extraction & insertion

private theorem v128_get_byte_bv (lo hi : UInt64) (idx : UInt32) :
    (v128_get_byte lo hi idx).toBitVec =
      if idx < 8 then
        ((lo.toBitVec >>> (((idx.toBitVec.setWidth 64) * 8) % 64)) &&& 0xFF).setWidth 8
      else
        ((hi.toBitVec >>> ((((idx - 8).toBitVec.setWidth 64) * 8) % 64)) &&& 0xFF).setWidth 8 := by
  unfold v128_get_byte
  simp only [Id.run, pure]
  by_cases h : idx < 8
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Hiss.cast_u64_u8_eq, UInt8.toBitVec_ofBitVec, UInt64.toBitVec_and,
      shr_u64_u64_bv, UInt64.toBitVec_mul, Hiss.cast_u32_u64_eq, UInt64.toBitVec_ofNat,
      BitVec.ofNat_eq_ofNat]
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [Hiss.cast_u64_u8_eq, UInt8.toBitVec_ofBitVec, UInt64.toBitVec_and,
      shr_u64_u64_bv, UInt64.toBitVec_mul, Hiss.cast_u32_u64_eq, UInt64.toBitVec_ofNat,
      BitVec.ofNat_eq_ofNat]

private theorem v128_get_u16_bv (lo hi : UInt64) (lane : UInt32) :
    (v128_get_u16 lo hi lane).toBitVec =
      if lane < 4 then
        ((lo.toBitVec >>> (((lane.toBitVec.setWidth 64) * 16) % 64)) &&& 0xFFFF).setWidth 16
      else
        ((hi.toBitVec >>> ((((lane - 4).toBitVec.setWidth 64) * 16) % 64)) &&& 0xFFFF).setWidth 16 := by
  unfold v128_get_u16
  simp only [Id.run, pure]
  by_cases h : lane < 4
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Hiss.cast_u64_u16_eq, UInt16.toBitVec_ofBitVec, UInt64.toBitVec_and,
      shr_u64_u64_bv, UInt64.toBitVec_mul, Hiss.cast_u32_u64_eq, UInt64.toBitVec_ofNat,
      BitVec.ofNat_eq_ofNat]
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [Hiss.cast_u64_u16_eq, UInt16.toBitVec_ofBitVec, UInt64.toBitVec_and,
      shr_u64_u64_bv, UInt64.toBitVec_mul, Hiss.cast_u32_u64_eq, UInt64.toBitVec_ofNat,
      BitVec.ofNat_eq_ofNat]

private theorem v128_get_u32_bv (lo hi : UInt64) (lane : UInt32) :
    (v128_get_u32 lo hi lane).toBitVec =
      if lane < 2 then
        ((lo.toBitVec >>> (((lane.toBitVec.setWidth 64) * 32) % 64)) &&& 0xFFFFFFFF).setWidth 32
      else
        ((hi.toBitVec >>> ((((lane - 2).toBitVec.setWidth 64) * 32) % 64)) &&& 0xFFFFFFFF).setWidth 32 := by
  unfold v128_get_u32
  simp only [Id.run, pure]
  by_cases h : lane < 2
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Hiss.cast_u64_u32_eq, UInt32.toBitVec_ofBitVec, UInt64.toBitVec_and,
      shr_u64_u64_bv, UInt64.toBitVec_mul, Hiss.cast_u32_u64_eq, UInt64.toBitVec_ofNat,
      BitVec.ofNat_eq_ofNat]
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [Hiss.cast_u64_u32_eq, UInt32.toBitVec_ofBitVec, UInt64.toBitVec_and,
      shr_u64_u64_bv, UInt64.toBitVec_mul, Hiss.cast_u32_u64_eq, UInt64.toBitVec_ofNat,
      BitVec.ofNat_eq_ofNat]

-- Lane packing and get/set lens laws

theorem pack_u32_pair_lo (w0 w1 : UInt32) :
    v128_get_u32 (pack_u32_pair w0 w1) 0 0 = w0 := by
  apply uint32_ext_toBitVec
  rw [v128_get_u32_bv, ite_eq_left (by decide : (0 : UInt32) < 2)]
  unfold pack_u32_pair
  simp only [Id.run, pure, UInt64.toBitVec_or, Hiss.cast_u32_u64_eq,
    shl_u64_nat_bv]
  bv_decide

theorem pack_u32_pair_hi (w0 w1 : UInt32) :
    v128_get_u32 (pack_u32_pair w0 w1) 0 1 = w1 := by
  apply uint32_ext_toBitVec
  rw [v128_get_u32_bv, ite_eq_left (by decide : (1 : UInt32) < 2)]
  unfold pack_u32_pair
  simp only [Id.run, pure, UInt64.toBitVec_or, Hiss.cast_u32_u64_eq,
    shl_u64_nat_bv]
  bv_decide

theorem v128_get_set_byte_same (lo hi : UInt64) (lane : UInt32) (val : UInt8)
    (hl : lane.toNat < 16) :
    let (lo', hi') := v128_set_byte lo hi lane val
    v128_get_byte lo' hi' lane = val := by
  unfold v128_set_byte
  simp only [Id.run, pure]
  by_cases h8 : lane < 8
  · rw [ite_eq_left h8]
    apply uint8_ext_toBitVec
    rw [v128_get_byte_bv, ite_eq_left h8]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      shl_u64_u64_bv, Hiss.cast_u32_u64_eq, Hiss.cast_u8_u64_eq,
      UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]
    have hlt : lane.toBitVec.ult 8 = true := BitVec.ult_iff_toNat_lt.mpr (UInt32.lt_iff_toNat_lt.mp h8)
    bv_decide
  · rw [ite_eq_right h8]
    apply uint8_ext_toBitVec
    rw [v128_get_byte_bv, ite_eq_right h8]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      shl_u64_u64_bv, Hiss.cast_u32_u64_eq, Hiss.cast_u8_u64_eq,
      UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]
    have hge : 8 ≤ lane.toNat := by
      have : ¬ lane.toNat < 8 := fun lt => h8 (UInt32.lt_iff_toNat_lt.mpr lt); omega
    have hlt : (lane - 8).toBitVec.ult 8 = true := by
      rw [BitVec.ult_iff_toNat_lt]; change (lane - 8).toNat < 8
      rw [UInt32.toNat_sub_of_le _ _ ((UInt32.le_iff_toNat_le (a := 8) (b := lane)).mpr hge)]
      change lane.toNat - 8 < 8; omega
    bv_decide

theorem v128_get_set_byte_other (lo hi : UInt64) (lane idx : UInt32) (val : UInt8)
    (hl : lane.toNat < 16) (hi_idx : idx.toNat < 16) (hne : lane ≠ idx) :
    let (lo', hi') := v128_set_byte lo hi lane val
    v128_get_byte lo' hi' idx = v128_get_byte lo hi idx := by
  unfold v128_set_byte
  simp only [Id.run, pure]
  by_cases h1 : lane < 8 <;> by_cases h2 : idx < 8
  · rw [ite_eq_left h1]; apply uint8_ext_toBitVec
    rw [v128_get_byte_bv, v128_get_byte_bv, ite_eq_left h2, ite_eq_left h2]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      shl_u64_u64_bv, Hiss.cast_u32_u64_eq, Hiss.cast_u8_u64_eq,
      UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]
    have ha : lane.toBitVec.ult 8 = true := BitVec.ult_iff_toNat_lt.mpr (UInt32.lt_iff_toNat_lt.mp h1)
    have hb : idx.toBitVec.ult 8 = true := BitVec.ult_iff_toNat_lt.mpr (UInt32.lt_iff_toNat_lt.mp h2)
    have hc : lane.toBitVec ≠ idx.toBitVec := fun e => hne (uint32_ext_toBitVec e)
    bv_decide
  · rw [ite_eq_left h1]; apply uint8_ext_toBitVec
    rw [v128_get_byte_bv, v128_get_byte_bv, ite_eq_right h2, ite_eq_right h2]
  · rw [ite_eq_right h1]; apply uint8_ext_toBitVec
    rw [v128_get_byte_bv, v128_get_byte_bv, ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h1]; apply uint8_ext_toBitVec
    rw [v128_get_byte_bv, v128_get_byte_bv, ite_eq_right h2, ite_eq_right h2]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      shl_u64_u64_bv, Hiss.cast_u32_u64_eq, Hiss.cast_u8_u64_eq,
      UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]
    have hg1 : 8 ≤ lane.toNat := by have : ¬ lane.toNat < 8 := fun lt => h1 (UInt32.lt_iff_toNat_lt.mpr lt); omega
    have hg2 : 8 ≤ idx.toNat := by have : ¬ idx.toNat < 8 := fun lt => h2 (UInt32.lt_iff_toNat_lt.mpr lt); omega
    have ha : (lane - 8).toBitVec.ult 8 = true := by
      rw [BitVec.ult_iff_toNat_lt]; change (lane - 8).toNat < 8
      rw [UInt32.toNat_sub_of_le _ _ ((UInt32.le_iff_toNat_le (a := 8) (b := lane)).mpr hg1)]
      change lane.toNat - 8 < 8; omega
    have hb : (idx - 8).toBitVec.ult 8 = true := by
      rw [BitVec.ult_iff_toNat_lt]; change (idx - 8).toNat < 8
      rw [UInt32.toNat_sub_of_le _ _ ((UInt32.le_iff_toNat_le (a := 8) (b := idx)).mpr hg2)]
      change idx.toNat - 8 < 8; omega
    have hc : (lane - 8).toBitVec ≠ (idx - 8).toBitVec := by
      intro e; apply hne; apply uint32_ext_toNat
      have := congrArg BitVec.toNat e
      change (lane - 8).toNat = (idx - 8).toNat at this
      rw [UInt32.toNat_sub_of_le _ _ ((UInt32.le_iff_toNat_le (a := 8) (b := lane)).mpr hg1),
          UInt32.toNat_sub_of_le _ _ ((UInt32.le_iff_toNat_le (a := 8) (b := idx)).mpr hg2)] at this
      change lane.toNat - 8 = idx.toNat - 8 at this
      omega
    bv_decide

theorem v128_get_set_u16_same (lo hi : UInt64) (lane : UInt32) (val : UInt16)
    (hl : lane.toNat < 8) :
    let (lo', hi') := v128_set_u16 lo hi lane val
    v128_get_u16 lo' hi' lane = val := by
  unfold v128_set_u16; simp only [Id.run, pure]
  by_cases h4 : lane < 4
  · rw [ite_eq_left h4]; apply uint16_ext_toBitVec
    rw [v128_get_u16_bv, ite_eq_left h4]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      shl_u64_u64_bv, Hiss.cast_u32_u64_eq, Hiss.cast_u16_u64_eq,
      UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]
    have hlt : lane.toBitVec.ult 4 = true := BitVec.ult_iff_toNat_lt.mpr (UInt32.lt_iff_toNat_lt.mp h4)
    bv_decide
  · rw [ite_eq_right h4]; apply uint16_ext_toBitVec
    rw [v128_get_u16_bv, ite_eq_right h4]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      shl_u64_u64_bv, Hiss.cast_u32_u64_eq, Hiss.cast_u16_u64_eq,
      UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]
    have hg : 4 ≤ lane.toNat := by have : ¬ lane.toNat < 4 := fun lt => h4 (UInt32.lt_iff_toNat_lt.mpr lt); omega
    have hlt : (lane - 4).toBitVec.ult 4 = true := by
      rw [BitVec.ult_iff_toNat_lt]; change (lane - 4).toNat < 4
      rw [UInt32.toNat_sub_of_le _ _ ((UInt32.le_iff_toNat_le (a := 4) (b := lane)).mpr hg)]
      change lane.toNat - 4 < 4; omega
    bv_decide

theorem v128_get_set_u32_same (lo hi : UInt64) (lane : UInt32) (val : UInt32)
    (hl : lane.toNat < 4) :
    let (lo', hi') := v128_set_u32 lo hi lane val
    v128_get_u32 lo' hi' lane = val := by
  unfold v128_set_u32; simp only [Id.run, pure]
  by_cases h2 : lane < 2
  · rw [ite_eq_left h2]; apply uint32_ext_toBitVec
    rw [v128_get_u32_bv, ite_eq_left h2]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      shl_u64_u64_bv, Hiss.cast_u32_u64_eq,
      UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]
    have hlt : lane.toBitVec.ult 2 = true := BitVec.ult_iff_toNat_lt.mpr (UInt32.lt_iff_toNat_lt.mp h2)
    bv_decide
  · rw [ite_eq_right h2]; apply uint32_ext_toBitVec
    rw [v128_get_u32_bv, ite_eq_right h2]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      shl_u64_u64_bv, Hiss.cast_u32_u64_eq,
      UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]
    have hg : 2 ≤ lane.toNat := by have : ¬ lane.toNat < 2 := fun lt => h2 (UInt32.lt_iff_toNat_lt.mpr lt); omega
    have hlt : (lane - 2).toBitVec.ult 2 = true := by
      rw [BitVec.ult_iff_toNat_lt]; change (lane - 2).toNat < 2
      rw [UInt32.toNat_sub_of_le _ _ ((UInt32.le_iff_toNat_le (a := 2) (b := lane)).mpr hg)]
      change lane.toNat - 2 < 2; omega
    bv_decide

-- Narrowing saturation helpers

theorem sat_i8_spec (v : Int32) :
    (Int8.ofBitVec (sat_i8 v).toBitVec).toInt =
      if v.toInt < -128 then -128 else if 127 < v.toInt then 127 else v.toInt := by
  unfold sat_i8; simp only [Id.run, pure]
  by_cases h1 : v < (-128 : Int32)
  · rw [ite_eq_left h1, ite_eq_left (by simpa using Int32.lt_iff_toInt_lt.mp h1)]; decide
  · have hn1 : ¬ v.toInt < -128 := fun h => h1 (Int32.lt_iff_toInt_lt.mpr h)
    rw [ite_eq_right h1, ite_eq_right hn1]
    by_cases h2 : v > (127 : Int32)
    · rw [ite_eq_left h2, ite_eq_left (by simpa using Int32.lt_iff_toInt_lt.mp h2)]; decide
    · have hn2 : ¬ 127 < v.toInt := fun h => h2 (Int32.lt_iff_toInt_lt.mpr h)
      rw [ite_eq_right h2, ite_eq_right hn2]
      change (BitVec.ofInt 8 (BitVec.ofInt 8 v.toInt).toInt).toInt = v.toInt
      rw [BitVec.ofInt_toInt, BitVec.toInt_ofInt, Int.bmod]; dsimp only; split <;> omega

theorem sat_u8_spec (v : Int32) :
    (sat_u8 v).toNat =
      if v.toInt < 0 then 0 else if 255 < v.toInt then 255 else v.toInt.toNat := by
  unfold sat_u8; simp only [Id.run, pure]
  by_cases h1 : v < 0
  · rw [ite_eq_left h1, ite_eq_left (by simpa using Int32.lt_iff_toInt_lt.mp h1)]; rfl
  · have hn1 : ¬ v.toInt < 0 := fun h => h1 (Int32.lt_iff_toInt_lt.mpr h)
    rw [ite_eq_right h1, ite_eq_right hn1]
    by_cases h2 : v > (255 : Int32)
    · rw [ite_eq_left h2, ite_eq_left (by simpa using Int32.lt_iff_toInt_lt.mp h2)]; rfl
    · have hn2 : ¬ 255 < v.toInt := fun h => h2 (Int32.lt_iff_toInt_lt.mpr h)
      rw [ite_eq_right h2, ite_eq_right hn2]
      change (BitVec.ofInt 8 v.toInt).toNat = v.toInt.toNat
      rw [BitVec.toNat_ofInt]; omega

theorem sat_i16_spec (v : Int32) :
    (Int16.ofBitVec (sat_i16 v).toBitVec).toInt =
      if v.toInt < -32768 then -32768 else if 32767 < v.toInt then 32767 else v.toInt := by
  unfold sat_i16; simp only [Id.run, pure]
  by_cases h1 : v < (-32768 : Int32)
  · rw [ite_eq_left h1, ite_eq_left (by simpa using Int32.lt_iff_toInt_lt.mp h1)]; decide
  · have hn1 : ¬ v.toInt < -32768 := fun h => h1 (Int32.lt_iff_toInt_lt.mpr h)
    rw [ite_eq_right h1, ite_eq_right hn1]
    by_cases h2 : v > (32767 : Int32)
    · rw [ite_eq_left h2, ite_eq_left (by simpa using Int32.lt_iff_toInt_lt.mp h2)]; decide
    · have hn2 : ¬ 32767 < v.toInt := fun h => h2 (Int32.lt_iff_toInt_lt.mpr h)
      rw [ite_eq_right h2, ite_eq_right hn2]
      change (BitVec.ofInt 16 (BitVec.ofInt 16 v.toInt).toInt).toInt = v.toInt
      rw [BitVec.ofInt_toInt, BitVec.toInt_ofInt, Int.bmod]; dsimp only; split <;> omega

theorem sat_u16_spec (v : Int32) :
    (sat_u16 v).toNat =
      if v.toInt < 0 then 0 else if 65535 < v.toInt then 65535 else v.toInt.toNat := by
  unfold sat_u16; simp only [Id.run, pure]
  by_cases h1 : v < 0
  · rw [ite_eq_left h1, ite_eq_left (by simpa using Int32.lt_iff_toInt_lt.mp h1)]; rfl
  · have hn1 : ¬ v.toInt < 0 := fun h => h1 (Int32.lt_iff_toInt_lt.mpr h)
    rw [ite_eq_right h1, ite_eq_right hn1]
    by_cases h2 : v > (65535 : Int32)
    · rw [ite_eq_left h2, ite_eq_left (by simpa using Int32.lt_iff_toInt_lt.mp h2)]; rfl
    · have hn2 : ¬ 65535 < v.toInt := fun h => h2 (Int32.lt_iff_toInt_lt.mpr h)
      rw [ite_eq_right h2, ite_eq_right hn2]
      change (BitVec.ofInt 16 v.toInt).toNat = v.toInt.toNat
      rw [BitVec.toNat_ofInt]; omega

-- SWAR exactness across all 2^128 inputs (factored per lane for fast verification)

private theorem lane8_eq_bv (a b : UInt64) :
    (lane8_eq a b).toBitVec =
      let x := a.toBitVec ^^^ b.toBitVec
      let t := (x &&& 0x7F7F7F7F7F7F7F7F) + 0x7F7F7F7F7F7F7F7F
      let z := ~~~((t ||| x) ||| 0x7F7F7F7F7F7F7F7F)
      (z >>> 7) * 0xFF := by
  unfold lane8_eq SWAR_LOW7_MASK
  simp only [Id.run, pure, UInt64.toBitVec_mul, shr_u64_nat_bv, UInt64.toBitVec_not,
    UInt64.toBitVec_or, UInt64.toBitVec_add, UInt64.toBitVec_and, UInt64.toBitVec_xor,
    UInt64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat, show (7 % 64) = 7 by omega]

private theorem swar_eq_lane_bv (x : BitVec 64) (sh : Nat)
    (hsh : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24 ∨ sh = 32 ∨ sh = 40 ∨ sh = 48 ∨ sh = 56) :
    let t := (x &&& 0x7F7F7F7F7F7F7F7F) + 0x7F7F7F7F7F7F7F7F
    let z := ~~~((t ||| x) ||| 0x7F7F7F7F7F7F7F7F)
    ((((z >>> 7) * 0xFF) >>> sh) &&& 0xFF).setWidth 8 =
      if ((x >>> sh) &&& 0xFF).setWidth 8 == 0 then (0xFF : BitVec 8) else 0 := by
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; bv_decide)

theorem lane8_eq_byte_exact (a b : UInt64) (k : UInt32) (hk : k.toNat < 8) :
    v128_get_byte (lane8_eq a b) 0 k =
      if v128_get_byte a 0 k == v128_get_byte b 0 k then 0xFF else 0 := by
  have hbyte_eq : ∀ (k0 : UInt32) (sh : Nat),
      k0 < 8 → ((k0.toBitVec.setWidth 64) * 8) % 64 = BitVec.ofNat 64 sh →
      (sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24 ∨ sh = 32 ∨ sh = 40 ∨ sh = 48 ∨ sh = 56) →
      v128_get_byte (lane8_eq a b) 0 k0 =
        if v128_get_byte a 0 k0 == v128_get_byte b 0 k0 then 0xFF else 0 := by
    intro k0 sh hlt hmul hsh
    have hsw := swar_eq_lane_bv (a.toBitVec ^^^ b.toBitVec) sh hsh
    dsimp only at hsw
    have hxor_z : (((a.toBitVec ^^^ b.toBitVec) >>> sh) &&& 0xFF).setWidth 8 == 0 ↔
        ((a.toBitVec >>> sh) &&& 0xFF).setWidth 8 == ((b.toBitVec >>> sh) &&& 0xFF).setWidth 8 := by
      constructor <;> intro h <;> bv_decide
    apply uint8_ext_toBitVec
    rw [v128_get_byte_bv, ite_eq_left hlt, hmul, lane8_eq_bv]
    dsimp only
    have hsh_lt : sh < 64 := by rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hsh_eq : ∀ y : BitVec 64, y >>> BitVec.ofNat 64 sh = y >>> sh := fun y => by
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hsh_eq, hsw]
    by_cases hc : v128_get_byte a 0 k0 = v128_get_byte b 0 k0
    · rw [beq_iff_eq.mpr hc, ite_eq_left rfl]
      have hbc : ((a.toBitVec >>> sh) &&& 0xFF).setWidth 8 = ((b.toBitVec >>> sh) &&& 0xFF).setWidth 8 := by
        have := congrArg UInt8.toBitVec hc
        rwa [v128_get_byte_bv, v128_get_byte_bv, ite_eq_left hlt, ite_eq_left hlt, hmul,
          hsh_eq, hsh_eq] at this
      rw [ite_eq_left (hxor_z.mpr (beq_iff_eq.mpr hbc))]; rfl
    · have hbf : (v128_get_byte a 0 k0 == v128_get_byte b 0 k0) = false := beq_eq_false_iff_ne.mpr hc
      rw [hbf, ite_eq_right Bool.false_ne_true]
      have hnb : ¬ ((((a.toBitVec ^^^ b.toBitVec) >>> sh) &&& 0xFF).setWidth 8 == 0) = true := by
        intro h; apply hc; apply uint8_ext_toBitVec
        rw [v128_get_byte_bv, v128_get_byte_bv, ite_eq_left hlt, ite_eq_left hlt, hmul,
          hsh_eq, hsh_eq]
        exact eq_of_beq (hxor_z.mp h)
      rw [ite_eq_right hnb]; rfl
  have hvals : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨
      k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
  rcases hvals with h | h | h | h | h | h | h | h
  · rw [uint32_ext_toNat (b := 0) h]; exact hbyte_eq 0 0 (by decide) (by decide) (by simp)
  · rw [uint32_ext_toNat (b := 1) h]; exact hbyte_eq 1 8 (by decide) (by decide) (by simp)
  · rw [uint32_ext_toNat (b := 2) h]; exact hbyte_eq 2 16 (by decide) (by decide) (by simp)
  · rw [uint32_ext_toNat (b := 3) h]; exact hbyte_eq 3 24 (by decide) (by decide) (by simp)
  · rw [uint32_ext_toNat (b := 4) h]; exact hbyte_eq 4 32 (by decide) (by decide) (by simp)
  · rw [uint32_ext_toNat (b := 5) h]; exact hbyte_eq 5 40 (by decide) (by decide) (by simp)
  · rw [uint32_ext_toNat (b := 6) h]; exact hbyte_eq 6 48 (by decide) (by decide) (by simp)
  · rw [uint32_ext_toNat (b := 7) h]; exact hbyte_eq 7 56 (by decide) (by decide) (by simp)

theorem lane8_add_byte_exact (a b : UInt64) (k : UInt32) (hk : k.toNat < 8) :
    v128_get_byte (lane8_add_sub a b false) 0 k =
      v128_get_byte a 0 k + v128_get_byte b 0 k := by
  have hlt : k < 8 := UInt32.lt_iff_toNat_lt.mpr hk
  apply uint8_ext_toBitVec
  rw [v128_get_byte_bv, ite_eq_left hlt, UInt8.toBitVec_add,
      v128_get_byte_bv, ite_eq_left hlt, v128_get_byte_bv, ite_eq_left hlt]
  unfold lane8_add_sub SWAR_LOW7_MASK SWAR_HI_BYTES
  simp only [Id.run, pure, Bool.false_eq_true, ↓reduceIte,
    UInt64.toBitVec_xor, UInt64.toBitVec_add, UInt64.toBitVec_and, UInt64.toBitVec_ofNat]
  have hlt_bv : k.toBitVec.ult 8 = true := BitVec.ult_iff_toNat_lt.mpr hk
  bv_decide

theorem lane8_sub_byte_exact (a b : UInt64) (k : UInt32) (hk : k.toNat < 8) :
    v128_get_byte (lane8_add_sub a b true) 0 k =
      v128_get_byte a 0 k - v128_get_byte b 0 k := by
  have hlt : k < 8 := UInt32.lt_iff_toNat_lt.mpr hk
  apply uint8_ext_toBitVec
  rw [v128_get_byte_bv, ite_eq_left hlt, UInt8.toBitVec_sub,
      v128_get_byte_bv, ite_eq_left hlt, v128_get_byte_bv, ite_eq_left hlt]
  unfold lane8_add_sub SWAR_LOW7_MASK SWAR_HI_BYTES
  simp only [Id.run, pure, ↓reduceIte,
    UInt64.toBitVec_xor, UInt64.toBitVec_sub, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_ofNat]
  have hlt_bv : k.toBitVec.ult 8 = true := BitVec.ult_iff_toNat_lt.mpr hk
  bv_decide

theorem v128_i8x16_all_true_spec (lo hi : UInt64) :
    v128_i8x16_all_true lo hi = 1 ↔
      ∀ k : UInt32, k.toNat < 16 → v128_get_byte lo hi k ≠ 0 := by
  have hword : ∀ w : BitVec 64,
      (((w - 0x0101010101010101) &&& ~~~w) &&& 0x8080808080808080) = 0 ↔
        (w &&& 0xFF ≠ 0) ∧ ((w >>> 8) &&& 0xFF ≠ 0) ∧
        ((w >>> 16) &&& 0xFF ≠ 0) ∧ ((w >>> 24) &&& 0xFF ≠ 0) ∧
        ((w >>> 32) &&& 0xFF ≠ 0) ∧ ((w >>> 40) &&& 0xFF ≠ 0) ∧
        ((w >>> 48) &&& 0xFF ≠ 0) ∧ ((w >>> 56) &&& 0xFF ≠ 0) := by
    intro w
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> bv_decide
  have hsplit : (((lo.toBitVec - 0x0101010101010101) &&& ~~~lo.toBitVec) |||
        ((hi.toBitVec - 0x0101010101010101) &&& ~~~hi.toBitVec)) &&& 0x8080808080808080 = 0 ↔
      (((lo.toBitVec - 0x0101010101010101) &&& ~~~lo.toBitVec) &&& 0x8080808080808080 = 0) ∧
      (((hi.toBitVec - 0x0101010101010101) &&& ~~~hi.toBitVec) &&& 0x8080808080808080 = 0) := by
    constructor <;> intro h <;> bv_decide
  unfold v128_i8x16_all_true SWAR_LO_BYTES SWAR_HI_BYTES
  simp only [Id.run, pure]
  have hiff : (if ((((lo - 0x0101010101010101) &&& ~~~lo) |||
        ((hi - 0x0101010101010101) &&& ~~~hi)) &&& 0x8080808080808080) == 0
      then (1 : UInt32) else 0) = 1 ↔
      (((lo.toBitVec - 0x0101010101010101) &&& ~~~lo.toBitVec) |||
        ((hi.toBitVec - 0x0101010101010101) &&& ~~~hi.toBitVec)) &&& 0x8080808080808080 = 0 := by
    by_cases hc : ((((lo - 0x0101010101010101) &&& ~~~lo) |||
        ((hi - 0x0101010101010101) &&& ~~~hi)) &&& 0x8080808080808080) = 0
    · rw [beq_iff_eq.mpr hc]; simp only [↓reduceIte, true_iff]
      simpa only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_sub,
        UInt64.toBitVec_not, UInt64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]
        using congrArg UInt64.toBitVec hc
    · have hbf : ((((lo - 0x0101010101010101) &&& ~~~lo) |||
          ((hi - 0x0101010101010101) &&& ~~~hi)) &&& 0x8080808080808080 == 0) = false :=
        beq_eq_false_iff_ne.mpr hc
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, show ((0 : UInt32) = 1) ↔ False by decide, false_iff]
      intro hb; exact hc (uint64_ext_toBitVec hb)
  rw [hiff, hsplit, hword lo.toBitVec, hword hi.toBitVec]
  constructor
  · rintro ⟨hlo, hhi⟩ k hk
    have hvals : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨
        k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨
        k.toNat = 8 ∨ k.toNat = 9 ∨ k.toNat = 10 ∨ k.toNat = 11 ∨
        k.toNat = 12 ∨ k.toNat = 13 ∨ k.toNat = 14 ∨ k.toNat = 15 := by omega
    intro hz
    have hbz := congrArg UInt8.toBitVec hz
    rw [v128_get_byte_bv] at hbz
    rcases hvals with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [uint32_ext_toNat (b := 0) h] at hbz; simp only [ite_eq_left (by decide : (0 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 1) h] at hbz; simp only [ite_eq_left (by decide : (1 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 2) h] at hbz; simp only [ite_eq_left (by decide : (2 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 3) h] at hbz; simp only [ite_eq_left (by decide : (3 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 4) h] at hbz; simp only [ite_eq_left (by decide : (4 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 5) h] at hbz; simp only [ite_eq_left (by decide : (5 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 6) h] at hbz; simp only [ite_eq_left (by decide : (6 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 7) h] at hbz; simp only [ite_eq_left (by decide : (7 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 8) h] at hbz; simp only [ite_eq_right (by decide : ¬ (8 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 9) h] at hbz; simp only [ite_eq_right (by decide : ¬ (9 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 10) h] at hbz; simp only [ite_eq_right (by decide : ¬ (10 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 11) h] at hbz; simp only [ite_eq_right (by decide : ¬ (11 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 12) h] at hbz; simp only [ite_eq_right (by decide : ¬ (12 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 13) h] at hbz; simp only [ite_eq_right (by decide : ¬ (13 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 14) h] at hbz; simp only [ite_eq_right (by decide : ¬ (14 : UInt32) < 8)] at hbz; bv_decide
    · rw [uint32_ext_toNat (b := 15) h] at hbz; simp only [ite_eq_right (by decide : ¬ (15 : UInt32) < 8)] at hbz; bv_decide
  · intro hall
    have hget : ∀ j : UInt32, j.toNat < 16 → (v128_get_byte lo hi j).toBitVec ≠ 0 :=
      fun j hj he => hall j hj (uint8_ext_toBitVec he)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have := hget 0 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 1 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 2 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 3 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 4 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 5 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 6 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 7 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 8 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 9 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 10 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 11 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 12 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 13 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 14 (by decide); rw [v128_get_byte_bv] at this; bv_decide
    · have := hget 15 (by decide); rw [v128_get_byte_bv] at this; bv_decide

theorem v128_i8x16_bitmask_lt (lo hi : UInt64) :
    (v128_i8x16_bitmask lo hi).toNat < 65536 := by
  unfold v128_i8x16_bitmask SWAR_HI_BYTES SWAR_PACK_MSB
  simp only [Id.run, pure, Hiss.cast_u64_u32_eq]
  have hml : (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat < 256 := by
    rw [show ∀ x : UInt64, (Hiss.shr x 56).toNat = x.toBitVec.toNat / 2 ^ 56 from fun x => by
      change (Hiss.shr x 56).toBitVec.toNat = _; rw [shr_u64_nat_bv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]]
    have := (((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080).toBitVec).isLt; omega
  have hmh : (Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat < 256 := by
    rw [show ∀ x : UInt64, (Hiss.shr x 56).toNat = x.toBitVec.toNat / 2 ^ 56 from fun x => by
      change (Hiss.shr x 56).toBitVec.toNat = _; rw [shr_u64_nat_bv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]]
    have := (((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080).toBitVec).isLt; omega
  change ((UInt32.ofBitVec ((Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.setWidth 32)).toBitVec |||
    (Hiss.shl (UInt32.ofBitVec ((Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.setWidth 32)) 8).toBitVec).toNat < 65536
  rw [shl_u32_nat_bv, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  change (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.toNat % 2 ^ 32 |||
    (((Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.toNat % 2 ^ 32) <<< (8 % 32)) % 2 ^ 32 < 65536
  have h1 : (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.toNat % 2 ^ 32 < 2 ^ 16 := by
    change (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat % 2 ^ 32 < 2 ^ 16; omega
  have h2 : (((Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.toNat % 2 ^ 32) <<< (8 % 32)) % 2 ^ 32 < 2 ^ 16 := by
    change (((Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat % 2 ^ 32) <<< (8 % 32)) % 2 ^ 32 < 2 ^ 16
    rw [show 8 % 32 = 8 by omega, Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow h1 h2

theorem v128_i8x16_bitmask_bit (lo hi : UInt64) (k : Fin 16) :
    (v128_i8x16_bitmask lo hi).toNat.testBit k.val =
      (v128_get_byte lo hi (UInt32.ofNat k.val)).toNat.testBit 7 := by
  have hpack8 : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 1),
      ((((b0.setWidth 64) ||| (b1.setWidth 64 <<< 8) ||| (b2.setWidth 64 <<< 16) |||
         (b3.setWidth 64 <<< 24) ||| (b4.setWidth 64 <<< 32) ||| (b5.setWidth 64 <<< 40) |||
         (b6.setWidth 64 <<< 48) ||| (b7.setWidth 64 <<< 56)) * 0x0102040810204080) >>> 56) =
      (b0.setWidth 64) ||| (b1.setWidth 64 <<< 1) ||| (b2.setWidth 64 <<< 2) |||
      (b3.setWidth 64 <<< 3) ||| (b4.setWidth 64 <<< 4) ||| (b5.setWidth 64 <<< 5) |||
      (b6.setWidth 64 <<< 6) ||| (b7.setWidth 64 <<< 7) := by
    bv_decide
  have hpack : ∀ w : UInt64, ∀ j : Fin 8,
      (Hiss.shr ((Hiss.shr (w &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat.testBit j.val =
        w.toNat.testBit (j.val * 8 + 7) := by
    intro w j
    have hshift : ((Hiss.shr (w &&& 0x8080808080808080) 7) * 0x0102040810204080).toBitVec >>> 56 =
        (w.toBitVec.extractLsb' 7 1).setWidth 64 |||
        ((w.toBitVec.extractLsb' 15 1).setWidth 64 <<< 1) |||
        ((w.toBitVec.extractLsb' 23 1).setWidth 64 <<< 2) |||
        ((w.toBitVec.extractLsb' 31 1).setWidth 64 <<< 3) |||
        ((w.toBitVec.extractLsb' 39 1).setWidth 64 <<< 4) |||
        ((w.toBitVec.extractLsb' 47 1).setWidth 64 <<< 5) |||
        ((w.toBitVec.extractLsb' 55 1).setWidth 64 <<< 6) |||
        ((w.toBitVec.extractLsb' 63 1).setWidth 64 <<< 7) := by
      have hd : ∀ x : BitVec 64,
          (x &&& 0x8080808080808080) >>> 7 =
            (x.extractLsb' 7 1).setWidth 64 |||
            ((x.extractLsb' 15 1).setWidth 64 <<< 8) |||
            ((x.extractLsb' 23 1).setWidth 64 <<< 16) |||
            ((x.extractLsb' 31 1).setWidth 64 <<< 24) |||
            ((x.extractLsb' 39 1).setWidth 64 <<< 32) |||
            ((x.extractLsb' 47 1).setWidth 64 <<< 40) |||
            ((x.extractLsb' 55 1).setWidth 64 <<< 48) |||
            ((x.extractLsb' 63 1).setWidth 64 <<< 56) := by
        bv_decide
      simp only [UInt64.toBitVec_mul, shr_u64_nat_bv, UInt64.toBitVec_and, UInt64.toBitVec_ofNat,
        show 7 % 64 = 7 by omega]
      change (((w.toBitVec &&& 0x8080808080808080) >>> 7) * 0x0102040810204080) >>> 56 = _
      rw [hd w.toBitVec]
      exact hpack8 _ _ _ _ _ _ _ _
    have htb : (Hiss.shr ((Hiss.shr (w &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.getLsbD j.val =
        w.toBitVec.getLsbD (j.val * 8 + 7) := by
      rw [shr_u64_nat_bv, show 56 % 64 = 56 by omega, hshift]
      match j with
      | ⟨0, _⟩ => bv_decide
      | ⟨1, _⟩ => bv_decide
      | ⟨2, _⟩ => bv_decide
      | ⟨3, _⟩ => bv_decide
      | ⟨4, _⟩ => bv_decide
      | ⟨5, _⟩ => bv_decide
      | ⟨6, _⟩ => bv_decide
      | ⟨7, _⟩ => bv_decide
    simpa only [BitVec.getLsbD, UInt64.toNat] using htb
  unfold v128_i8x16_bitmask SWAR_HI_BYTES SWAR_PACK_MSB
  simp only [Id.run, pure, Hiss.cast_u64_u32_eq]
  have hml : (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat < 256 := by
    rw [show ∀ x : UInt64, (Hiss.shr x 56).toNat = x.toBitVec.toNat / 2 ^ 56 from fun x => by
      change (Hiss.shr x 56).toBitVec.toNat = _; rw [shr_u64_nat_bv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]]
    have := (((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080).toBitVec).isLt; omega
  have hmh : (Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat < 256 := by
    rw [show ∀ x : UInt64, (Hiss.shr x 56).toNat = x.toBitVec.toNat / 2 ^ 56 from fun x => by
      change (Hiss.shr x 56).toBitVec.toNat = _; rw [shr_u64_nat_bv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]]
    have := (((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080).toBitVec).isLt; omega
  change ((UInt32.ofBitVec ((Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.setWidth 32)).toBitVec |||
    (Hiss.shl (UInt32.ofBitVec ((Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.setWidth 32)) 8).toBitVec).toNat.testBit k.val = _
  rw [shl_u32_nat_bv, BitVec.toNat_or, Nat.testBit_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  change (((Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.toNat % 2 ^ 32).testBit k.val ||
    ((((Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.toNat % 2 ^ 32) <<< (8 % 32)) % 2 ^ 32).testBit k.val) = _
  rw [show 8 % 32 = 8 by omega,
    Nat.mod_eq_of_lt (show (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.toNat < 2 ^ 32 by
      change (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat < 2 ^ 32; omega),
    Nat.mod_eq_of_lt (show (Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toBitVec.toNat < 2 ^ 32 by
      change (Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat < 2 ^ 32; omega),
    Nat.mod_eq_of_lt (by
      rw [Nat.shiftLeft_eq]
      change (Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat * 2 ^ 8 < 2 ^ 32
      omega),
    Nat.testBit_shiftLeft]
  by_cases h8 : k.val < 8
  · rw [decide_eq_false (by omega : ¬ 8 ≤ k.val), Bool.false_and, Bool.or_false]
    change (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat.testBit k.val = _
    rw [hpack lo ⟨k.val, h8⟩]
    change lo.toNat.testBit (k.val * 8 + 7) =
      (v128_get_byte lo hi (UInt32.ofNat k.val)).toBitVec.toNat.testBit 7
    rw [v128_get_byte_bv, ite_eq_left (by rw [UInt32.lt_iff_toNat_lt]; change k.val % 2 ^ 32 < 8; omega)]
    have : (((UInt32.ofNat k.val).toBitVec.setWidth 64 * 8) % 64).toNat = k.val * 8 := by
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 32)]; omega
    have hmod_bit : ∀ q : Nat, q / 128 % 2 = q % 256 / 128 % 2 := fun q => by omega
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.ushiftRight_eq', this,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, show (2 ^ 8 : Nat) = 256 by decide,
        show (2 ^ 7 : Nat) = 128 by decide, show lo.toBitVec.toNat = lo.toNat from rfl,
        Nat.mod_eq_of_lt (by omega : lo.toNat / 2 ^ (k.val * 8) % 256 < 256), hmod_bit]
  · have hlo_f : (Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat.testBit k.val = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hml (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ k.val)))
    change ((Hiss.shr ((Hiss.shr (lo &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat.testBit k.val ||
      (decide (8 ≤ k.val) && (Hiss.shr ((Hiss.shr (hi &&& 0x8080808080808080) 7) * 0x0102040810204080) 56).toNat.testBit (k.val - 8))) = _
    rw [hlo_f, decide_eq_true (by omega : 8 ≤ k.val), Bool.true_and, Bool.false_or,
        hpack hi ⟨k.val - 8, by omega⟩]
    change hi.toNat.testBit ((k.val - 8) * 8 + 7) =
      (v128_get_byte lo hi (UInt32.ofNat k.val)).toBitVec.toNat.testBit 7
    rw [v128_get_byte_bv, ite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; change ¬ k.val % 2 ^ 32 < 8; omega)]
    have hsub : (UInt32.ofNat k.val - 8).toNat = k.val - 8 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; change 8 ≤ k.val % 2 ^ 32; omega)]
      change k.val % 2 ^ 32 - 8 = k.val - 8; omega
    have : ((((UInt32.ofNat k.val - 8).toBitVec.setWidth 64) * 8) % 64).toNat = (k.val - 8) * 8 := by
      rw [BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_setWidth]
      have hsub' : (UInt32.ofNat k.val - 8).toBitVec.toNat = k.val - 8 := hsub
      rw [hsub']
      change ((k.val - 8) % 2 ^ 64 * 8) % 2 ^ 64 % 64 = (k.val - 8) * 8
      omega
    have hmod_bit : ∀ q : Nat, q / 128 % 2 = q % 256 / 128 % 2 := fun q => by omega
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.ushiftRight_eq', this,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, show (2 ^ 8 : Nat) = 256 by decide,
        show (2 ^ 7 : Nat) = 128 by decide, show hi.toBitVec.toNat = hi.toNat from rfl,
        Nat.mod_eq_of_lt (by omega : hi.toNat / 2 ^ ((k.val - 8) * 8) % 256 < 256), hmod_bit]

theorem v128_i32x4_all_true_spec (lo hi : UInt64) :
    v128_i32x4_all_true lo hi = 1 ↔
      ∀ k : UInt32, k.toNat < 4 → v128_get_u32 lo hi k ≠ 0 := by
  unfold v128_i32x4_all_true
  simp only [Id.run, pure, Hiss.cast_u64_u32_eq]
  have h0 : v128_get_u32 lo hi 0 = UInt32.ofBitVec (lo.toBitVec.setWidth 32) := by
    apply uint32_ext_toBitVec; rw [v128_get_u32_bv, ite_eq_left (by decide)]; bv_decide
  have h1 : v128_get_u32 lo hi 1 = UInt32.ofBitVec ((Hiss.shr lo 32).toBitVec.setWidth 32) := by
    apply uint32_ext_toBitVec; rw [v128_get_u32_bv, ite_eq_left (by decide), shr_u64_nat_bv]; bv_decide
  have h2 : v128_get_u32 lo hi 2 = UInt32.ofBitVec (hi.toBitVec.setWidth 32) := by
    apply uint32_ext_toBitVec; rw [v128_get_u32_bv, ite_eq_right (by decide)]; bv_decide
  have h3 : v128_get_u32 lo hi 3 = UInt32.ofBitVec ((Hiss.shr hi 32).toBitVec.setWidth 32) := by
    apply uint32_ext_toBitVec; rw [v128_get_u32_bv, ite_eq_right (by decide), shr_u64_nat_bv]; bv_decide
  constructor
  · intro hone k hk
    have hall : (UInt32.ofBitVec (lo.toBitVec.setWidth 32) ≠ 0) ∧
        (UInt32.ofBitVec ((Hiss.shr lo 32).toBitVec.setWidth 32) ≠ 0) ∧
        (UInt32.ofBitVec (hi.toBitVec.setWidth 32) ≠ 0) ∧
        (UInt32.ofBitVec ((Hiss.shr hi 32).toBitVec.setWidth 32) ≠ 0) := by
      split at hone
      · exact absurd hone (by decide)
      · rename_i hneg; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hneg
        exact ⟨hneg.1.1.1, hneg.1.1.2, hneg.1.2, hneg.2⟩
    have hv : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
    rcases hv with h | h | h | h
    · rw [uint32_ext_toNat (b := 0) h, h0]; exact hall.1
    · rw [uint32_ext_toNat (b := 1) h, h1]; exact hall.2.1
    · rw [uint32_ext_toNat (b := 2) h, h2]; exact hall.2.2.1
    · rw [uint32_ext_toNat (b := 3) h, h3]; exact hall.2.2.2
  · intro hall
    have c0 : UInt32.ofBitVec (lo.toBitVec.setWidth 32) ≠ 0 := by rw [← h0]; exact hall 0 (by decide)
    have c1 : UInt32.ofBitVec ((Hiss.shr lo 32).toBitVec.setWidth 32) ≠ 0 := by rw [← h1]; exact hall 1 (by decide)
    have c2 : UInt32.ofBitVec (hi.toBitVec.setWidth 32) ≠ 0 := by rw [← h2]; exact hall 2 (by decide)
    have c3 : UInt32.ofBitVec ((Hiss.shr hi 32).toBitVec.setWidth 32) ≠ 0 := by rw [← h3]; exact hall 3 (by decide)
    have hcond : ((((UInt32.ofBitVec (lo.toBitVec.setWidth 32) == 0) ||
        (UInt32.ofBitVec ((Hiss.shr lo 32).toBitVec.setWidth 32) == 0)) ||
        (UInt32.ofBitVec (hi.toBitVec.setWidth 32) == 0)) ||
        (UInt32.ofBitVec ((Hiss.shr hi 32).toBitVec.setWidth 32) == 0)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩
    simp only [shr_u64_nat_bv, show (32 % 64) = 32 by omega] at hcond
    simp only [shr_u64_nat_bv, show (32 % 64) = 32 by omega, hcond, Bool.false_eq_true, ↓reduceIte]

theorem v128_i32x4_bitmask_lt (lo hi : UInt64) :
    (v128_i32x4_bitmask lo hi).toNat < 16 := by
  unfold v128_i32x4_bitmask
  simp only [Id.run, pure]
  by_cases a : ((Hiss.shr lo 31 &&& 1) != 0) = true <;>
  by_cases b : ((Hiss.shr lo 63 &&& 1) != 0) = true <;>
  by_cases c : ((Hiss.shr hi 31 &&& 1) != 0) = true <;>
  by_cases d : ((Hiss.shr hi 63 &&& 1) != 0) = true <;>
    simp only [a, b, c, d, ↓reduceIte, Bool.false_eq_true] <;> decide

-- W3C WebAssembly spec: v128.swizzle zeros any lane whose selector >= 16

private theorem forIn_range16_eq {α : Type} (init : α) (f : Nat → α → α) :
    (Id.run do
      let mut s := init
      for i in [0 : Hiss.rangeCount 0 16] do
        s := f i s
      return s) =
    f 15 (f 14 (f 13 (f 12 (f 11 (f 10 (f 9 (f 8 (f 7 (f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 init))))))))))))))) := by
  have hr : Hiss.rangeCount 0 16 = 16 := by decide
  rw [hr]
  dsimp only [Id.run, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private theorem v128_set_byte_zero (i : UInt32) : v128_set_byte 0 0 i 0 = (0, 0) := by
  unfold v128_set_byte; simp only [Id.run, pure, Hiss.cast_u8_u64_eq]
  split <;> (apply Prod.ext <;> apply uint64_ext_toBitVec <;> simp [shl_u64_u64_bv] <;> bv_decide)

private theorem v128_set_byte_step_oob (alo ahi blo bhi : UInt64) (i : Nat)
    (hsel : ¬ v128_get_byte blo bhi (Hiss.cast (0 + Int64.ofNat i) : UInt32) < 16) :
    v128_set_byte 0 0 (Hiss.cast (0 + Int64.ofNat i) : UInt32)
      (if v128_get_byte blo bhi (Hiss.cast (0 + Int64.ofNat i) : UInt32) < 16
       then v128_get_byte alo ahi (Hiss.cast (v128_get_byte blo bhi (Hiss.cast (0 + Int64.ofNat i) : UInt32)) : UInt32)
       else 0) = (0, 0) := by
  rw [ite_eq_right hsel, v128_set_byte_zero]

private def swizzle_step (alo ahi blo bhi : UInt64) (i : Nat) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  let sel := v128_get_byte blo bhi (Hiss.cast (0 + Int64.ofNat i) : UInt32)
  let b := if sel < 16 then v128_get_byte alo ahi (Hiss.cast sel : UInt32) else 0
  v128_set_byte s.1 s.2 (Hiss.cast (0 + Int64.ofNat i) : UInt32) b

private def shuffle_step (alo ahi blo bhi llo lhi : UInt64) (i : Nat) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  let sel := v128_get_byte llo lhi (Hiss.cast (0 + Int64.ofNat i) : UInt32)
  let b := if sel < 16 then v128_get_byte alo ahi (Hiss.cast sel : UInt32)
           else v128_get_byte blo bhi (Hiss.cast (sel - 16) : UInt32)
  v128_set_byte s.1 s.2 (Hiss.cast (0 + Int64.ofNat i) : UInt32) b

private theorem v128_swizzle_eq_fold (alo ahi blo bhi : UInt64) :
    let f := swizzle_step alo ahi blo bhi
    v128_swizzle alo ahi blo bhi =
      f 15 (f 14 (f 13 (f 12 (f 11 (f 10 (f 9 (f 8 (f 7 (f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 (0, 0)))))))))))))))) := by
  exact forIn_range16_eq (0, 0) (swizzle_step alo ahi blo bhi)

private theorem v128_shuffle_eq_fold (alo ahi blo bhi llo lhi : UInt64) :
    let f := shuffle_step alo ahi blo bhi llo lhi
    v128_shuffle alo ahi blo bhi llo lhi =
      f 15 (f 14 (f 13 (f 12 (f 11 (f 10 (f 9 (f 8 (f 7 (f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 (0, 0)))))))))))))))) := by
  exact forIn_range16_eq (0, 0) (shuffle_step alo ahi blo bhi llo lhi)

private theorem v128_swizzle_oob_aux (alo ahi blo bhi : UInt64)
    (h : ∀ i : Nat, i < 16 → ¬ v128_get_byte blo bhi (Hiss.cast (0 + Int64.ofNat i) : UInt32) < 16) :
    v128_swizzle alo ahi blo bhi = (0, 0) := by
  rw [v128_swizzle_eq_fold]
  dsimp only [swizzle_step]
  rw [v128_set_byte_step_oob _ _ _ _ 0 (h 0 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 1 (h 1 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 2 (h 2 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 3 (h 3 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 4 (h 4 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 5 (h 5 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 6 (h 6 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 7 (h 7 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 8 (h 8 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 9 (h 9 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 10 (h 10 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 11 (h 11 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 12 (h 12 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 13 (h 13 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 14 (h 14 (by omega)),
      v128_set_byte_step_oob _ _ _ _ 15 (h 15 (by omega))]

theorem v128_swizzle_oob_zero_lane (alo ahi : UInt64) :
    v128_swizzle alo ahi 0x1011121314151617 0x8090A0B0C0D0E0FF = (0, 0) :=
  v128_swizzle_oob_aux alo ahi _ _ (fun i hi => by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
    | n + 16 => omega)

theorem v128_swizzle_high_selector_zero (alo ahi : UInt64) :
    v128_swizzle alo ahi 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF = (0, 0) :=
  v128_swizzle_oob_aux alo ahi _ _ (fun i hi => by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
    | n + 16 => omega)

private theorem v128_put_lo_bv (acc a : UInt64) (i : UInt32) (sh : Nat)
    (hlt : i < 8) (hmul : (i.toBitVec.setWidth 64 * 8) % 64 = BitVec.ofNat 64 sh) (hsh : sh < 64) :
    (v128_set_byte acc 0 i (v128_get_byte a 0 i)).1.toBitVec =
      (acc.toBitVec &&& ~~~((0xFF : BitVec 64) <<< sh)) |||
        (((a.toBitVec >>> sh) &&& 0xFF) <<< sh) := by
  unfold v128_set_byte
  have hmul' : (BitVec.setWidth 64 i.toBitVec * 8#64 % 64#64) = BitVec.ofNat 64 sh := hmul
  simp only [Id.run, pure, ite_eq_left hlt, v128_get_byte_bv, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_not, shl_u64_u64_bv, Hiss.cast_u32_u64_eq,
    Hiss.cast_u8_u64_eq, UInt64.toBitVec_mul, UInt64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat, hmul']
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
  bv_decide

private theorem v128_put_hi_bv (acc a : UInt64) (i : UInt32) (sh : Nat)
    (hge : ¬ i < 8) (hmul : (((i - 8).toBitVec.setWidth 64) * 8) % 64 = BitVec.ofNat 64 sh) (hsh : sh < 64) :
    (v128_set_byte 0 acc i (v128_get_byte 0 a i)).2.toBitVec =
      (acc.toBitVec &&& ~~~((0xFF : BitVec 64) <<< sh)) |||
        (((a.toBitVec >>> sh) &&& 0xFF) <<< sh) := by
  unfold v128_set_byte
  have hmul' : (BitVec.setWidth 64 (i - 8).toBitVec * 8#64 % 64#64) = BitVec.ofNat 64 sh := hmul
  simp only [Id.run, pure, ite_eq_right hge, v128_get_byte_bv, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_not, shl_u64_u64_bv, Hiss.cast_u32_u64_eq,
    Hiss.cast_u8_u64_eq, UInt64.toBitVec_mul, UInt64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat, hmul']
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
  bv_decide

private theorem v128_byte_step_getLsbD (acc a : BitVec 64) (sh : Nat)
    (_hsh : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24 ∨ sh = 32 ∨ sh = 40 ∨ sh = 48 ∨ sh = 56)
    (i : Nat) (hi : i < 64) :
    ((acc &&& ~~~((0xFF : BitVec 64) <<< sh)) ||| (((a >>> sh) &&& 0xFF) <<< sh)).getLsbD i =
      if sh ≤ i ∧ i < sh + 8 then a.getLsbD i else acc.getLsbD i := by
  have hff : ∀ j, j < 8 → (255#64 : BitVec 64).getLsbD j = true := fun j hj => by
    change (255 : Nat).testBit j = true
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
  have hff_ge : ∀ j, 8 ≤ j → (255#64 : BitVec 64).getLsbD j = false := fun j hj => by
    change (255 : Nat).testBit j = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by omega) hj))
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases hrange : sh ≤ i ∧ i < sh + 8
  · have h1 : ¬ i < sh := by omega
    have h2 : i - sh < 8 := by omega
    have h3 : sh + (i - sh) = i := by omega
    simp [hrange, h1, hff (i - sh) h2, h3]
  · by_cases hlt : i < sh
    · simp [hrange, hlt]
    · have hge : 8 ≤ i - sh := by omega
      simp [hrange, hlt, hff_ge (i - sh) hge]

private theorem copy_bytes_lo (a : UInt64) :
    let w (acc : UInt64) (i : UInt32) := (v128_set_byte acc 0 i (v128_get_byte a 0 i)).1
    w (w (w (w (w (w (w (w 0 0) 1) 2) 3) 4) 5) 6) 7 = a := by
  apply uint64_ext_toBitVec; dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [v128_put_lo_bv _ a 7 56 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 56 (by simp) i hi,
      v128_put_lo_bv _ a 6 48 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 48 (by simp) i hi,
      v128_put_lo_bv _ a 5 40 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 40 (by simp) i hi,
      v128_put_lo_bv _ a 4 32 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 32 (by simp) i hi,
      v128_put_lo_bv _ a 3 24 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 24 (by simp) i hi,
      v128_put_lo_bv _ a 2 16 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 16 (by simp) i hi,
      v128_put_lo_bv _ a 1 8 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 8 (by simp) i hi,
      v128_put_lo_bv _ a 0 0 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 0 (by simp) i hi]
  by_cases c7 : 56 ≤ i
  · rw [ite_eq_left ⟨c7, hi⟩]
  · by_cases c6 : 48 ≤ i
    · rw [ite_eq_right (by omega), ite_eq_left ⟨c6, by omega⟩]
    · by_cases c5 : 40 ≤ i
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨c5, by omega⟩]
      · by_cases c4 : 32 ≤ i
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left ⟨c4, by omega⟩]
        · by_cases c3 : 24 ≤ i
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left ⟨c3, by omega⟩]
          · by_cases c2 : 16 ≤ i
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨c2, by omega⟩]
            · by_cases c1 : 8 ≤ i
              · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left ⟨c1, by omega⟩]
              · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]

private theorem copy_bytes_hi (a : UInt64) :
    let w (acc : UInt64) (i : UInt32) := (v128_set_byte 0 acc i (v128_get_byte 0 a i)).2
    w (w (w (w (w (w (w (w 0 8) 9) 10) 11) 12) 13) 14) 15 = a := by
  apply uint64_ext_toBitVec; dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [v128_put_hi_bv _ a 15 56 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 56 (by simp) i hi,
      v128_put_hi_bv _ a 14 48 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 48 (by simp) i hi,
      v128_put_hi_bv _ a 13 40 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 40 (by simp) i hi,
      v128_put_hi_bv _ a 12 32 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 32 (by simp) i hi,
      v128_put_hi_bv _ a 11 24 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 24 (by simp) i hi,
      v128_put_hi_bv _ a 10 16 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 16 (by simp) i hi,
      v128_put_hi_bv _ a 9 8 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 8 (by simp) i hi,
      v128_put_hi_bv _ a 8 0 (by decide) (by decide) (by omega), v128_byte_step_getLsbD _ _ 0 (by simp) i hi]
  by_cases c7 : 56 ≤ i
  · rw [ite_eq_left ⟨c7, hi⟩]
  · by_cases c6 : 48 ≤ i
    · rw [ite_eq_right (by omega), ite_eq_left ⟨c6, by omega⟩]
    · by_cases c5 : 40 ≤ i
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨c5, by omega⟩]
      · by_cases c4 : 32 ≤ i
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left ⟨c4, by omega⟩]
        · by_cases c3 : 24 ≤ i
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left ⟨c3, by omega⟩]
          · by_cases c2 : 16 ≤ i
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨c2, by omega⟩]
            · by_cases c1 : 8 ≤ i
              · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left ⟨c1, by omega⟩]
              · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]

private theorem copy_bytes_eq (alo ahi : UInt64) :
    let step (s : UInt64 × UInt64) (i : UInt32) := v128_set_byte s.1 s.2 i (v128_get_byte alo ahi i)
    step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (0, 0)
      0) 1) 2) 3) 4) 5) 6) 7) 8) 9) 10) 11) 12) 13) 14) 15 = (alo, ahi) := by
  have hfst : ∀ (l h : UInt64) (i : UInt32) (b : UInt8), i < 8 →
      v128_set_byte l h i b = ((v128_set_byte l 0 i b).1, h) := by
    intro l h i b hi; unfold v128_set_byte; simp [Id.run, pure, hi]
  have hsnd : ∀ (l h : UInt64) (i : UInt32) (b : UInt8), ¬ i < 8 →
      v128_set_byte l h i b = (l, (v128_set_byte 0 h i b).2) := by
    intro l h i b hi; unfold v128_set_byte; simp [Id.run, pure, hi]
  have hglo : ∀ (i : UInt32), i < 8 → v128_get_byte alo ahi i = v128_get_byte alo 0 i := by
    intro i hi; unfold v128_get_byte; simp [Id.run, pure, hi]
  have hghi : ∀ (i : UInt32), ¬ i < 8 → v128_get_byte alo ahi i = v128_get_byte 0 ahi i := by
    intro i hi; unfold v128_get_byte; simp [Id.run, pure, hi]
  dsimp only
  rw [hfst _ _ 0 _ (by decide), hfst _ _ 1 _ (by decide), hfst _ _ 2 _ (by decide),
    hfst _ _ 3 _ (by decide), hfst _ _ 4 _ (by decide), hfst _ _ 5 _ (by decide),
    hfst _ _ 6 _ (by decide), hfst _ _ 7 _ (by decide),
    hsnd _ _ 8 _ (by decide), hsnd _ _ 9 _ (by decide), hsnd _ _ 10 _ (by decide),
    hsnd _ _ 11 _ (by decide), hsnd _ _ 12 _ (by decide), hsnd _ _ 13 _ (by decide),
    hsnd _ _ 14 _ (by decide), hsnd _ _ 15 _ (by decide),
    hglo 0 (by decide), hglo 1 (by decide), hglo 2 (by decide), hglo 3 (by decide),
    hglo 4 (by decide), hglo 5 (by decide), hglo 6 (by decide), hglo 7 (by decide),
    hghi 8 (by decide), hghi 9 (by decide), hghi 10 (by decide), hghi 11 (by decide),
    hghi 12 (by decide), hghi 13 (by decide), hghi 14 (by decide), hghi 15 (by decide)]
  exact Prod.ext (copy_bytes_lo alo) (copy_bytes_hi ahi)

private theorem swizzle_step_eq (alo ahi blo bhi : UInt64) (i : Nat) (k : UInt32)
    (hi : (Hiss.cast (0 + Int64.ofNat i) : UInt32) = k)
    (hsel : v128_get_byte blo bhi k = (Hiss.cast k : UInt8)) (hk : k.toNat < 16) (lo hi_s : UInt64) :
    v128_set_byte lo hi_s (Hiss.cast (0 + Int64.ofNat i) : UInt32)
      (if v128_get_byte blo bhi (Hiss.cast (0 + Int64.ofNat i) : UInt32) < 16
       then v128_get_byte alo ahi (Hiss.cast (v128_get_byte blo bhi (Hiss.cast (0 + Int64.ofNat i) : UInt32)) : UInt32)
       else 0) = v128_set_byte lo hi_s k (v128_get_byte alo ahi k) := by
  have hk_cast : (Hiss.cast (Hiss.cast k : UInt8) : UInt32) = k := by
    apply uint32_ext_toBitVec
    simp only [Hiss.cast_u8_u32_eq, Hiss.cast_u32_u8_eq]
    have hlt : k.toBitVec.ult 16 = true := BitVec.ult_iff_toNat_lt.mpr hk
    bv_decide
  have hlt16 : (Hiss.cast k : UInt8) < 16 := by
    rw [UInt8.lt_iff_toNat_lt, Hiss.cast_u32_u8_eq]
    change (k.toBitVec.setWidth 8).toNat < 16
    rw [BitVec.toNat_setWidth]; change k.toNat % 256 < 16; omega
  rw [hi, hsel, ite_eq_left hlt16, hk_cast]

theorem v128_swizzle_identity (alo ahi : UInt64) :
    v128_swizzle alo ahi 0x0706050403020100 0x0F0E0D0C0B0A0908 = (alo, ahi) := by
  rw [v128_swizzle_eq_fold]
  dsimp only [swizzle_step]
  rw [swizzle_step_eq _ _ _ _ 0 0 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 1 1 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 2 2 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 3 3 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 4 4 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 5 5 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 6 6 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 7 7 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 8 8 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 9 9 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 10 10 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 11 11 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 12 12 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 13 13 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 14 14 (by decide) (by decide) (by decide),
      swizzle_step_eq _ _ _ _ 15 15 (by decide) (by decide) (by decide)]
  exact copy_bytes_eq alo ahi

private theorem shuffle_step_first_eq (alo ahi blo bhi llo lhi : UInt64) (i : Nat) (k : UInt32)
    (hi : (Hiss.cast (0 + Int64.ofNat i) : UInt32) = k)
    (hsel : v128_get_byte llo lhi k = (Hiss.cast k : UInt8)) (hk : k.toNat < 16) (lo hi_s : UInt64) :
    v128_set_byte lo hi_s (Hiss.cast (0 + Int64.ofNat i) : UInt32)
      (if v128_get_byte llo lhi (Hiss.cast (0 + Int64.ofNat i) : UInt32) < 16
       then v128_get_byte alo ahi (Hiss.cast (v128_get_byte llo lhi (Hiss.cast (0 + Int64.ofNat i) : UInt32)) : UInt32)
       else v128_get_byte blo bhi (Hiss.cast (v128_get_byte llo lhi (Hiss.cast (0 + Int64.ofNat i) : UInt32) - 16) : UInt32)) =
      v128_set_byte lo hi_s k (v128_get_byte alo ahi k) := by
  have hk_cast : (Hiss.cast (Hiss.cast k : UInt8) : UInt32) = k := by
    apply uint32_ext_toBitVec; simp only [Hiss.cast_u8_u32_eq, Hiss.cast_u32_u8_eq]
    have hlt : k.toBitVec.ult 16 = true := BitVec.ult_iff_toNat_lt.mpr hk
    bv_decide
  have hlt16 : (Hiss.cast k : UInt8) < 16 := by
    rw [UInt8.lt_iff_toNat_lt, Hiss.cast_u32_u8_eq]
    change (k.toBitVec.setWidth 8).toNat < 16
    rw [BitVec.toNat_setWidth]; change k.toNat % 256 < 16; omega
  rw [hi, hsel, ite_eq_left hlt16, hk_cast]

private theorem shuffle_step_second_eq (alo ahi blo bhi llo lhi : UInt64) (i : Nat) (k : UInt32)
    (hi : (Hiss.cast (0 + Int64.ofNat i) : UInt32) = k)
    (hsel : v128_get_byte llo lhi k = (Hiss.cast (k + 16) : UInt8)) (hk : k.toNat < 16) (lo hi_s : UInt64) :
    v128_set_byte lo hi_s (Hiss.cast (0 + Int64.ofNat i) : UInt32)
      (if v128_get_byte llo lhi (Hiss.cast (0 + Int64.ofNat i) : UInt32) < 16
       then v128_get_byte alo ahi (Hiss.cast (v128_get_byte llo lhi (Hiss.cast (0 + Int64.ofNat i) : UInt32)) : UInt32)
       else v128_get_byte blo bhi (Hiss.cast (v128_get_byte llo lhi (Hiss.cast (0 + Int64.ofNat i) : UInt32) - 16) : UInt32)) =
      v128_set_byte lo hi_s k (v128_get_byte blo bhi k) := by
  have hk_cast : (Hiss.cast ((Hiss.cast (k + 16) : UInt8) - 16) : UInt32) = k := by
    apply uint32_ext_toBitVec; simp only [Hiss.cast_u8_u32_eq, Hiss.cast_u32_u8_eq, UInt8.toBitVec_sub]
    have hlt : k.toBitVec.ult 16 = true := BitVec.ult_iff_toNat_lt.mpr hk
    bv_decide
  have hge16 : ¬ (Hiss.cast (k + 16) : UInt8) < 16 := by
    rw [UInt8.lt_iff_toNat_lt, Hiss.cast_u32_u8_eq]
    change ¬ ((k + 16).toBitVec.setWidth 8).toNat < 16
    change ¬ (k + 16).toNat % 2 ^ 8 < 16
    rw [UInt32.toNat_add, show (16 : UInt32).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega : k.toNat + 16 < 2 ^ 32)]
    change ¬ (k.toNat + 16) % 256 < 16; omega
  rw [hi, hsel, ite_eq_right hge16, hk_cast]

theorem v128_shuffle_identity_first (alo ahi blo bhi : UInt64) :
    v128_shuffle alo ahi blo bhi 0x0706050403020100 0x0F0E0D0C0B0A0908 = (alo, ahi) := by
  rw [v128_shuffle_eq_fold]
  dsimp only [shuffle_step]
  rw [shuffle_step_first_eq _ _ _ _ _ _ 0 0 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 1 1 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 2 2 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 3 3 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 4 4 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 5 5 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 6 6 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 7 7 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 8 8 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 9 9 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 10 10 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 11 11 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 12 12 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 13 13 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 14 14 (by decide) (by decide) (by decide),
      shuffle_step_first_eq _ _ _ _ _ _ 15 15 (by decide) (by decide) (by decide)]
  exact copy_bytes_eq alo ahi

theorem v128_shuffle_identity_second (alo ahi blo bhi : UInt64) :
    v128_shuffle alo ahi blo bhi 0x1716151413121110 0x1F1E1D1C1B1A1918 = (blo, bhi) := by
  rw [v128_shuffle_eq_fold]
  dsimp only [shuffle_step]
  rw [shuffle_step_second_eq _ _ _ _ _ _ 0 0 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 1 1 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 2 2 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 3 3 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 4 4 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 5 5 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 6 6 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 7 7 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 8 8 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 9 9 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 10 10 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 11 11 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 12 12 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 13 13 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 14 14 (by decide) (by decide) (by decide),
      shuffle_step_second_eq _ _ _ _ _ _ 15 15 (by decide) (by decide) (by decide)]
  exact copy_bytes_eq blo bhi

-- i16x8 unary abs/neg (including 0x8000 two's-complement wrap)

theorem eval_i16_lane_unary_abs (u : UInt16) :
    eval_i16_lane_unary u OP_SIMD_I16X8_ABS =
      if (u &&& 0x8000) != 0 then 0 - u else u := by
  simp [eval_i16_lane_unary, OP_SIMD_I16X8_ABS, Id.run, pure]

theorem eval_i16_lane_unary_abs_min :
    eval_i16_lane_unary 0x8000 OP_SIMD_I16X8_ABS = 0x8000 := by
  decide

theorem eval_i16_lane_unary_neg (u : UInt16) (sub : UInt32) (h : sub ≠ OP_SIMD_I16X8_ABS) :
    eval_i16_lane_unary u sub = 0 - u := by
  simp [eval_i16_lane_unary, Id.run, pure, h]

-- i8x16 unary & binary lane operations (unlocked in hiss v0.2.0)

theorem eval_i8_lane_unary_abs_min :
    eval_i8_lane_unary 0x80 OP_SIMD_I8X16_ABS = 0x80 := by
  decide

theorem eval_i8_lane_unary_neg_involutive (u : UInt8) :
    eval_i8_lane_unary (eval_i8_lane_unary u OP_SIMD_I8X16_NEG) OP_SIMD_I8X16_NEG = u := by
  unfold eval_i8_lane_unary
  simp only [Id.run, pure, OP_SIMD_I8X16_ABS, OP_SIMD_I8X16_NEG, beq_self_eq_true, ↓reduceIte,
    show ((0x61 : UInt32) == 0x60) = false by decide, Bool.false_eq_true]
  apply uint8_ext_toBitVec; bv_decide

theorem eval_i8_lane_unary_popcnt_le_8 (u : UInt8) (sub : UInt32)
    (h1 : sub ≠ OP_SIMD_I8X16_ABS) (h2 : sub ≠ OP_SIMD_I8X16_NEG) :
    eval_i8_lane_unary u sub ≤ 8 := by
  have hpop : ∀ b : UInt8, (Hiss.cast (Hiss.popcount (Hiss.cast b : UInt64)) : UInt8) ≤ 8 := by
    decide
  unfold eval_i8_lane_unary
  simp only [Id.run, pure, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
    Bool.false_eq_true, ↓reduceIte]
  exact hpop u

private theorem eval_i8_eq_sub_sat_u (a b : UInt8) :
    eval_i8_lane_binary a b OP_SIMD_I8X16_SUB_SAT_U =
      if a > b then a - b else 0 := by
  rfl

private theorem eval_i8_eq_add_sat_u (a b : UInt8) :
    eval_i8_lane_binary a b OP_SIMD_I8X16_ADD_SAT_U =
      sat_u8 ((Hiss.cast a : Int32) + (Hiss.cast b : Int32)) := by
  rfl

private theorem eval_i8_eq_min_u (a b : UInt8) :
    eval_i8_lane_binary a b OP_SIMD_I8X16_MIN_U = if a < b then a else b := by
  rfl

private theorem eval_i8_eq_max_u (a b : UInt8) :
    eval_i8_lane_binary a b OP_SIMD_I8X16_MAX_U = if a > b then a else b := by
  rfl

theorem eval_i8_lane_binary_sub_sat_u_spec (a b : UInt8) :
    eval_i8_lane_binary a b OP_SIMD_I8X16_SUB_SAT_U =
      if a > b then a - b else 0 :=
  eval_i8_eq_sub_sat_u a b

theorem eval_i8_lane_binary_add_sat_u_comm (a b : UInt8) :
    eval_i8_lane_binary a b OP_SIMD_I8X16_ADD_SAT_U =
      eval_i8_lane_binary b a OP_SIMD_I8X16_ADD_SAT_U := by
  rw [eval_i8_eq_add_sat_u, eval_i8_eq_add_sat_u, Int32.add_comm]

theorem eval_i8_lane_binary_min_max_u_bounds (a b : UInt8) :
    eval_i8_lane_binary a b OP_SIMD_I8X16_MIN_U ≤ a ∧
    eval_i8_lane_binary a b OP_SIMD_I8X16_MIN_U ≤ b ∧
    a ≤ eval_i8_lane_binary a b OP_SIMD_I8X16_MAX_U ∧
    b ≤ eval_i8_lane_binary a b OP_SIMD_I8X16_MAX_U := by
  rw [eval_i8_eq_min_u, eval_i8_eq_max_u]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : a < b
    · rw [ite_eq_left h]; exact UInt8.le_iff_toNat_le.mpr (Nat.le_refl _)
    · rw [ite_eq_right h]; exact UInt8.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun lt => h (UInt8.lt_iff_toNat_lt.mpr lt)))
  · by_cases h : a < b
    · rw [ite_eq_left h]; exact UInt8.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt8.lt_iff_toNat_lt.mp h))
    · rw [ite_eq_right h]; exact UInt8.le_iff_toNat_le.mpr (Nat.le_refl _)
  · by_cases h : a > b
    · rw [ite_eq_left h]; exact UInt8.le_iff_toNat_le.mpr (Nat.le_refl _)
    · rw [ite_eq_right h]; exact UInt8.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun lt => h (UInt8.lt_iff_toNat_lt.mpr lt)))
  · by_cases h : a > b
    · rw [ite_eq_left h]; exact UInt8.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt8.lt_iff_toNat_lt.mp h))
    · rw [ite_eq_right h]; exact UInt8.le_iff_toNat_le.mpr (Nat.le_refl _)

-- i16x8 binary lane operations (unlocked in hiss v0.2.0)

private theorem eval_i16_eq_add (a b : UInt16) :
    eval_i16_lane_binary a b OP_SIMD_I16X8_ADD = a + b := by
  rfl

private theorem eval_i16_eq_sub (a b : UInt16) :
    eval_i16_lane_binary a b OP_SIMD_I16X8_SUB = a - b := by
  rfl

theorem eval_i16_lane_binary_q15mulr_min_min :
    eval_i16_lane_binary 0x8000 0x8000 OP_SIMD_I16X8_Q15MULR_SAT_S = 0x7FFF := by
  unfold eval_i16_lane_binary sat_i16
  dsimp only [Id.run, pure]
  repeat (rw [ite_eq_right (by decide)])
  rw [ite_eq_left (by decide)]
  simp only [Hiss.cast, Hiss.shr, Hiss.GooseInt.toInt, Hiss.GooseInt.ofIntWrap,
    Hiss.GooseInt.width]
  decide

theorem eval_i16_lane_binary_add_sub_comm_inv (a b : UInt16) :
    eval_i16_lane_binary (eval_i16_lane_binary a b OP_SIMD_I16X8_ADD) b OP_SIMD_I16X8_SUB = a := by
  rw [eval_i16_eq_add, eval_i16_eq_sub]
  apply uint16_ext_toBitVec; bv_decide

theorem eval_i16_lane_binary_eq_mask (a b : UInt16) :
    eval_i16_lane_binary a b OP_SIMD_I16X8_EQ = if a == b then 0xFFFF else 0 := by
  unfold eval_i16_lane_binary
  simp [Id.run, pure, OP_SIMD_I16X8_EQ]

end GoslingProofs.SimdProps
