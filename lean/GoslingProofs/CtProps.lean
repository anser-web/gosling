-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Ct

namespace GoslingProofs.CtProps

open GoslingProofs.Gen.Ct
open GoslingProofs.BitLemmas

theorem ct_is_zero_u32_spec (x : UInt32) :
    ct_is_zero_u32 x = if x == 0 then 1 else 0 := by
  apply uint32_ext_toBitVec
  unfold ct_is_zero_u32
  simp only [Id.run, pure, UInt32.toBitVec_xor, UInt32.toBitVec_and, shr_u32_31_bv,
    UInt32.toBitVec_or, UInt32.toBitVec_sub, UInt32.toBitVec_ofNat]
  by_cases h : x.toBitVec = 0
  · have hx : x = 0 := uint32_ext_toBitVec h
    simp [hx]
  · have hx : (x == 0) = false := beq_eq_false_iff_ne.mpr (fun e => h (congrArg UInt32.toBitVec e))
    rw [hx]; change _ = (0 : BitVec 32)
    bv_decide

theorem ct_is_zero_u64_spec (x : UInt64) :
    ct_is_zero_u64 x = if x == 0 then 1 else 0 := by
  apply uint64_ext_toBitVec
  unfold ct_is_zero_u64
  simp only [Id.run, pure, UInt64.toBitVec_xor, UInt64.toBitVec_and, shr_u64_63_bv,
    UInt64.toBitVec_or, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat]
  by_cases h : x.toBitVec = 0
  · have hx : x = 0 := uint64_ext_toBitVec h
    simp [hx]
  · have hx : (x == 0) = false := beq_eq_false_iff_ne.mpr (fun e => h (congrArg UInt64.toBitVec e))
    rw [hx]; change _ = (0 : BitVec 64)
    bv_decide

theorem ct_eq_u32_spec (a b : UInt32) :
    ct_eq_u32 a b = if a == b then 1 else 0 := by
  have heq : ct_eq_u32 a b = ct_is_zero_u32 (a ^^^ b) := rfl
  rw [heq, ct_is_zero_u32_spec]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a ^^^ b) ≠ 0 := fun hz => h (uint32_ext_toBitVec (by
      have := congrArg UInt32.toBitVec hz; bv_decide))
    simp [h, hne]

theorem ct_eq_u64_spec (a b : UInt64) :
    ct_eq_u64 a b = if a == b then 1 else 0 := by
  have heq : ct_eq_u64 a b = ct_is_zero_u64 (a ^^^ b) := rfl
  rw [heq, ct_is_zero_u64_spec]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a ^^^ b) ≠ 0 := fun hz => h (uint64_ext_toBitVec (by
      have := congrArg UInt64.toBitVec hz; bv_decide))
    simp [h, hne]

theorem ct_lt_u32_spec (a b : UInt32) :
    ct_lt_u32 a b = if a < b then 1 else 0 := by
  apply uint32_ext_toBitVec
  unfold ct_lt_u32
  simp only [Id.run, pure, UInt32.toBitVec_and, shr_u32_31_bv, UInt32.toBitVec_or,
    UInt32.toBitVec_xor, UInt32.toBitVec_not, UInt32.toBitVec_sub, UInt32.toBitVec_ofNat]
  by_cases h : a < b
  · rw [ite_eq_left h]
    have hlt : a.toBitVec.ult b.toBitVec = true :=
      BitVec.ult_iff_toNat_lt.mpr (UInt32.lt_iff_toNat_lt.mp h)
    bv_decide
  · rw [ite_eq_right h]
    have hge : a.toBitVec.ult b.toBitVec = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact h (UInt32.lt_iff_toNat_lt.mpr (BitVec.ult_iff_toNat_lt.mp ht))
    bv_decide

theorem ct_lt_u64_spec (a b : UInt64) :
    ct_lt_u64 a b = if a < b then 1 else 0 := by
  apply uint64_ext_toBitVec
  unfold ct_lt_u64
  simp only [Id.run, pure, UInt64.toBitVec_and, shr_u64_63_bv, UInt64.toBitVec_or,
    UInt64.toBitVec_xor, UInt64.toBitVec_not, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat]
  by_cases h : a < b
  · rw [ite_eq_left h]
    have hlt : a.toBitVec.ult b.toBitVec = true :=
      BitVec.ult_iff_toNat_lt.mpr (UInt64.lt_iff_toNat_lt.mp h)
    bv_decide
  · rw [ite_eq_right h]
    have hge : a.toBitVec.ult b.toBitVec = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact h (UInt64.lt_iff_toNat_lt.mpr (BitVec.ult_iff_toNat_lt.mp ht))
    bv_decide

theorem ct_gt_u32_spec (a b : UInt32) :
    ct_gt_u32 a b = if a > b then 1 else 0 := by
  unfold ct_gt_u32
  simp only [Id.run, pure, ct_lt_u32_spec]

theorem ct_gt_u64_spec (a b : UInt64) :
    ct_gt_u64 a b = if a > b then 1 else 0 := by
  unfold ct_gt_u64
  simp only [Id.run, pure, ct_lt_u64_spec]

theorem ct_mask_u32_spec (bit : UInt32) :
    ct_mask_u32 bit = if (bit &&& 1) == 1 then 0xFFFFFFFF else 0 := by
  apply uint32_ext_toBitVec
  unfold ct_mask_u32
  simp only [Id.run, pure]
  by_cases h : (bit &&& 1) == 1
  · rw [ite_eq_left h]
    have hb : (bit &&& 1) = 1 := eq_of_beq h
    rw [hb]; decide
  · rw [ite_eq_right h]
    have hne : (bit &&& 1) = 0 := by
      apply uint32_ext_toBitVec
      have hn : bit.toBitVec &&& 1 ≠ 1 := fun e => h (beq_iff_eq.mpr (uint32_ext_toBitVec e))
      bv_decide
    rw [hne]; decide

theorem ct_mask_u64_spec (bit : UInt64) :
    ct_mask_u64 bit = if (bit &&& 1) == 1 then 0xFFFFFFFFFFFFFFFF else 0 := by
  apply uint64_ext_toBitVec
  unfold ct_mask_u64
  simp only [Id.run, pure]
  by_cases h : (bit &&& 1) == 1
  · rw [ite_eq_left h]
    have hb : (bit &&& 1) = 1 := eq_of_beq h
    rw [hb]; decide
  · rw [ite_eq_right h]
    have hne : (bit &&& 1) = 0 := by
      apply uint64_ext_toBitVec
      have hn : bit.toBitVec &&& 1 ≠ 1 := fun e => h (beq_iff_eq.mpr (uint64_ext_toBitVec e))
      bv_decide
    rw [hne]; decide

theorem ct_select_u32_true (t f : UInt32) :
    ct_select_u32 0xFFFFFFFF t f = t := by
  unfold ct_select_u32; simp only [Id.run, pure]; bv_decide

theorem ct_select_u32_false (t f : UInt32) :
    ct_select_u32 0 t f = f := by
  unfold ct_select_u32; simp only [Id.run, pure]; bv_decide

theorem ct_select_u64_true (t f : UInt64) :
    ct_select_u64 0xFFFFFFFFFFFFFFFF t f = t := by
  unfold ct_select_u64; simp only [Id.run, pure]; bv_decide

theorem ct_select_u64_false (t f : UInt64) :
    ct_select_u64 0 t f = f := by
  unfold ct_select_u64; simp only [Id.run, pure]; bv_decide

theorem ct_min_u32_spec (a b : UInt32) :
    ct_min_u32 a b = if a < b then a else b := by
  unfold ct_min_u32
  simp only [Id.run, pure, ct_lt_u32_spec, ct_mask_u32_spec]
  by_cases h : a < b <;> simp [h, ct_select_u32_true, ct_select_u32_false]

theorem ct_max_u32_spec (a b : UInt32) :
    ct_max_u32 a b = if b < a then a else b := by
  unfold ct_max_u32
  simp only [Id.run, pure, ct_lt_u32_spec, ct_mask_u32_spec]
  by_cases h : b < a <;> simp [h, ct_select_u32_true, ct_select_u32_false]

theorem ct_min_u64_spec (a b : UInt64) :
    ct_min_u64 a b = if a < b then a else b := by
  unfold ct_min_u64
  simp only [Id.run, pure, ct_lt_u64_spec, ct_mask_u64_spec]
  by_cases h : a < b <;> simp [h, ct_select_u64_true, ct_select_u64_false]

theorem ct_max_u64_spec (a b : UInt64) :
    ct_max_u64 a b = if b < a then a else b := by
  unfold ct_max_u64
  simp only [Id.run, pure, ct_lt_u64_spec, ct_mask_u64_spec]
  by_cases h : b < a <;> simp [h, ct_select_u64_true, ct_select_u64_false]

theorem ct_min_i32_spec (a b : Int32) :
    ct_min_i32 a b = if a < b then a else b := by
  unfold ct_min_i32
  simp only [Id.run, pure, Hiss.cast_i32_u32_eq, Hiss.cast_u32_i32_eq]
  rw [← Int32.toBitVec_inj]
  have hsh : (Hiss.shr ((UInt32.ofBitVec a.toBitVec - UInt32.ofBitVec b.toBitVec) ^^^
      ((UInt32.ofBitVec a.toBitVec ^^^ UInt32.ofBitVec b.toBitVec) &&&
        ((UInt32.ofBitVec a.toBitVec - UInt32.ofBitVec b.toBitVec) ^^^ UInt32.ofBitVec a.toBitVec))) 31).toBitVec =
      ((a.toBitVec - b.toBitVec) ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& ((a.toBitVec - b.toBitVec) ^^^ a.toBitVec))) >>> 31 :=
    shr_u32_31_bv _
  have hbv : (Int32.ofBitVec
      ((UInt32.ofBitVec b.toBitVec &&& ~~~(0 - ((Hiss.shr ((UInt32.ofBitVec a.toBitVec - UInt32.ofBitVec b.toBitVec) ^^^
          ((UInt32.ofBitVec a.toBitVec ^^^ UInt32.ofBitVec b.toBitVec) &&&
            ((UInt32.ofBitVec a.toBitVec - UInt32.ofBitVec b.toBitVec) ^^^ UInt32.ofBitVec a.toBitVec))) 31) &&& 1))) |||
       (UInt32.ofBitVec a.toBitVec &&& (0 - ((Hiss.shr ((UInt32.ofBitVec a.toBitVec - UInt32.ofBitVec b.toBitVec) ^^^
          ((UInt32.ofBitVec a.toBitVec ^^^ UInt32.ofBitVec b.toBitVec) &&&
            ((UInt32.ofBitVec a.toBitVec - UInt32.ofBitVec b.toBitVec) ^^^ UInt32.ofBitVec a.toBitVec))) 31) &&& 1)))).toBitVec).toBitVec =
      let diff := a.toBitVec - b.toBitVec
      let s := ((diff ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (diff ^^^ a.toBitVec))) >>> 31) &&& 1
      let mask := 0 - s
      (b.toBitVec &&& ~~~mask) ||| (a.toBitVec &&& mask) := by
    simp only [Int32.toBitVec_ofBitVec, UInt32.toBitVec_or, UInt32.toBitVec_and,
      UInt32.toBitVec_not, UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, hsh]
    rfl
  rw [hbv]
  by_cases h : a < b
  · rw [ite_eq_left h]
    have hs : a.toBitVec.slt b.toBitVec = true :=
      BitVec.slt_iff_toInt_lt.mpr (Int32.lt_iff_toInt_lt.mp h)
    bv_decide
  · rw [ite_eq_right h]
    have hs : a.toBitVec.slt b.toBitVec = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact h (Int32.lt_iff_toInt_lt.mpr (BitVec.slt_iff_toInt_lt.mp ht))
    bv_decide

theorem ct_max_i32_spec (a b : Int32) :
    ct_max_i32 a b = if b < a then a else b := by
  unfold ct_max_i32
  simp only [Id.run, pure, Hiss.cast_i32_u32_eq, Hiss.cast_u32_i32_eq]
  rw [← Int32.toBitVec_inj]
  have hsh : (Hiss.shr ((UInt32.ofBitVec b.toBitVec - UInt32.ofBitVec a.toBitVec) ^^^
      ((UInt32.ofBitVec a.toBitVec ^^^ UInt32.ofBitVec b.toBitVec) &&&
        ((UInt32.ofBitVec b.toBitVec - UInt32.ofBitVec a.toBitVec) ^^^ UInt32.ofBitVec b.toBitVec))) 31).toBitVec =
      ((b.toBitVec - a.toBitVec) ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& ((b.toBitVec - a.toBitVec) ^^^ b.toBitVec))) >>> 31 :=
    shr_u32_31_bv _
  have hbv : (Int32.ofBitVec
      ((UInt32.ofBitVec b.toBitVec &&& ~~~(0 - ((Hiss.shr ((UInt32.ofBitVec b.toBitVec - UInt32.ofBitVec a.toBitVec) ^^^
          ((UInt32.ofBitVec a.toBitVec ^^^ UInt32.ofBitVec b.toBitVec) &&&
            ((UInt32.ofBitVec b.toBitVec - UInt32.ofBitVec a.toBitVec) ^^^ UInt32.ofBitVec b.toBitVec))) 31) &&& 1))) |||
       (UInt32.ofBitVec a.toBitVec &&& (0 - ((Hiss.shr ((UInt32.ofBitVec b.toBitVec - UInt32.ofBitVec a.toBitVec) ^^^
          ((UInt32.ofBitVec a.toBitVec ^^^ UInt32.ofBitVec b.toBitVec) &&&
            ((UInt32.ofBitVec b.toBitVec - UInt32.ofBitVec a.toBitVec) ^^^ UInt32.ofBitVec b.toBitVec))) 31) &&& 1)))).toBitVec).toBitVec =
      let diff := b.toBitVec - a.toBitVec
      let s := ((diff ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (diff ^^^ b.toBitVec))) >>> 31) &&& 1
      let mask := 0 - s
      (b.toBitVec &&& ~~~mask) ||| (a.toBitVec &&& mask) := by
    simp only [Int32.toBitVec_ofBitVec, UInt32.toBitVec_or, UInt32.toBitVec_and,
      UInt32.toBitVec_not, UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, hsh]
    rfl
  rw [hbv]
  by_cases h : b < a
  · rw [ite_eq_left h]
    have hs : b.toBitVec.slt a.toBitVec = true :=
      BitVec.slt_iff_toInt_lt.mpr (Int32.lt_iff_toInt_lt.mp h)
    bv_decide
  · rw [ite_eq_right h]
    have hs : b.toBitVec.slt a.toBitVec = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact h (Int32.lt_iff_toInt_lt.mpr (BitVec.slt_iff_toInt_lt.mp ht))
    bv_decide

theorem ct_min_i64_spec (a b : Int64) :
    ct_min_i64 a b = if a < b then a else b := by
  unfold ct_min_i64
  simp only [Id.run, pure, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
  rw [← Int64.toBitVec_inj]
  have hsh : (Hiss.shr ((UInt64.ofBitVec a.toBitVec - UInt64.ofBitVec b.toBitVec) ^^^
      ((UInt64.ofBitVec a.toBitVec ^^^ UInt64.ofBitVec b.toBitVec) &&&
        ((UInt64.ofBitVec a.toBitVec - UInt64.ofBitVec b.toBitVec) ^^^ UInt64.ofBitVec a.toBitVec))) 63).toBitVec =
      ((a.toBitVec - b.toBitVec) ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& ((a.toBitVec - b.toBitVec) ^^^ a.toBitVec))) >>> 63 :=
    shr_u64_63_bv _
  have hbv : (Int64.ofBitVec
      ((UInt64.ofBitVec b.toBitVec &&& ~~~(0 - ((Hiss.shr ((UInt64.ofBitVec a.toBitVec - UInt64.ofBitVec b.toBitVec) ^^^
          ((UInt64.ofBitVec a.toBitVec ^^^ UInt64.ofBitVec b.toBitVec) &&&
            ((UInt64.ofBitVec a.toBitVec - UInt64.ofBitVec b.toBitVec) ^^^ UInt64.ofBitVec a.toBitVec))) 63) &&& 1))) |||
       (UInt64.ofBitVec a.toBitVec &&& (0 - ((Hiss.shr ((UInt64.ofBitVec a.toBitVec - UInt64.ofBitVec b.toBitVec) ^^^
          ((UInt64.ofBitVec a.toBitVec ^^^ UInt64.ofBitVec b.toBitVec) &&&
            ((UInt64.ofBitVec a.toBitVec - UInt64.ofBitVec b.toBitVec) ^^^ UInt64.ofBitVec a.toBitVec))) 63) &&& 1)))).toBitVec).toBitVec =
      let diff := a.toBitVec - b.toBitVec
      let s := ((diff ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (diff ^^^ a.toBitVec))) >>> 63) &&& 1
      let mask := 0 - s
      (b.toBitVec &&& ~~~mask) ||| (a.toBitVec &&& mask) := by
    simp only [Int64.toBitVec_ofBitVec, UInt64.toBitVec_or, UInt64.toBitVec_and,
      UInt64.toBitVec_not, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat, hsh]
    rfl
  rw [hbv]
  by_cases h : a < b
  · rw [ite_eq_left h]
    have hs : a.toBitVec.slt b.toBitVec = true :=
      BitVec.slt_iff_toInt_lt.mpr (Int64.lt_iff_toInt_lt.mp h)
    bv_decide
  · rw [ite_eq_right h]
    have hs : a.toBitVec.slt b.toBitVec = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact h (Int64.lt_iff_toInt_lt.mpr (BitVec.slt_iff_toInt_lt.mp ht))
    bv_decide

theorem ct_max_i64_spec (a b : Int64) :
    ct_max_i64 a b = if b < a then a else b := by
  unfold ct_max_i64
  simp only [Id.run, pure, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
  rw [← Int64.toBitVec_inj]
  have hsh : (Hiss.shr ((UInt64.ofBitVec b.toBitVec - UInt64.ofBitVec a.toBitVec) ^^^
      ((UInt64.ofBitVec a.toBitVec ^^^ UInt64.ofBitVec b.toBitVec) &&&
        ((UInt64.ofBitVec b.toBitVec - UInt64.ofBitVec a.toBitVec) ^^^ UInt64.ofBitVec b.toBitVec))) 63).toBitVec =
      ((b.toBitVec - a.toBitVec) ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& ((b.toBitVec - a.toBitVec) ^^^ b.toBitVec))) >>> 63 :=
    shr_u64_63_bv _
  have hbv : (Int64.ofBitVec
      ((UInt64.ofBitVec b.toBitVec &&& ~~~(0 - ((Hiss.shr ((UInt64.ofBitVec b.toBitVec - UInt64.ofBitVec a.toBitVec) ^^^
          ((UInt64.ofBitVec a.toBitVec ^^^ UInt64.ofBitVec b.toBitVec) &&&
            ((UInt64.ofBitVec b.toBitVec - UInt64.ofBitVec a.toBitVec) ^^^ UInt64.ofBitVec b.toBitVec))) 63) &&& 1))) |||
       (UInt64.ofBitVec a.toBitVec &&& (0 - ((Hiss.shr ((UInt64.ofBitVec b.toBitVec - UInt64.ofBitVec a.toBitVec) ^^^
          ((UInt64.ofBitVec a.toBitVec ^^^ UInt64.ofBitVec b.toBitVec) &&&
            ((UInt64.ofBitVec b.toBitVec - UInt64.ofBitVec a.toBitVec) ^^^ UInt64.ofBitVec b.toBitVec))) 63) &&& 1)))).toBitVec).toBitVec =
      let diff := b.toBitVec - a.toBitVec
      let s := ((diff ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (diff ^^^ b.toBitVec))) >>> 63) &&& 1
      let mask := 0 - s
      (b.toBitVec &&& ~~~mask) ||| (a.toBitVec &&& mask) := by
    simp only [Int64.toBitVec_ofBitVec, UInt64.toBitVec_or, UInt64.toBitVec_and,
      UInt64.toBitVec_not, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat, hsh]
    rfl
  rw [hbv]
  by_cases h : b < a
  · rw [ite_eq_left h]
    have hs : b.toBitVec.slt a.toBitVec = true :=
      BitVec.slt_iff_toInt_lt.mpr (Int64.lt_iff_toInt_lt.mp h)
    bv_decide
  · rw [ite_eq_right h]
    have hs : b.toBitVec.slt a.toBitVec = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact h (Int64.lt_iff_toInt_lt.mpr (BitVec.slt_iff_toInt_lt.mp ht))
    bv_decide

theorem ct_abs_i64_spec (x : Int64) :
    ct_abs_i64 x = if x < 0 then -x else x := by
  unfold ct_abs_i64
  simp only [Id.run, pure, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
  rw [← Int64.toBitVec_inj]
  have hsh := shr_i64_63_bv x
  simp only [Int64.toBitVec_ofBitVec, UInt64.toBitVec_sub, UInt64.toBitVec_xor, hsh]
  by_cases h : x < 0
  · rw [ite_eq_left h]
    have hs : x.toBitVec.slt 0 = true :=
      BitVec.slt_iff_toInt_lt.mpr (Int64.lt_iff_toInt_lt.mp h)
    bv_decide
  · rw [ite_eq_right h]
    have hs : x.toBitVec.slt 0 = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact h (Int64.lt_iff_toInt_lt.mpr (BitVec.slt_iff_toInt_lt.mp ht))
    bv_decide

theorem ct_abs_i64_nonneg {x : Int64} (h : x ≠ Int64.minValue) :
    0 ≤ (ct_abs_i64 x).toInt := by
  rw [ct_abs_i64_spec]
  by_cases hlt : x < 0
  · rw [ite_eq_left hlt]
    have hx : x.toInt < 0 := Int64.lt_iff_toInt_lt.mp hlt
    have hmin : x.toInt ≠ -(2 ^ 63 : Int) := fun heq => h (int64_ext_toInt heq)
    have hlb := x.le_toInt
    have hneg : (-x).toInt = -x.toInt := by
      change (-x.toBitVec).toInt = -x.toBitVec.toInt
      rw [BitVec.toInt_neg]
      exact bmod64_eq (by change -(2 ^ 63 : Int) ≤ -x.toInt; omega) (by change -x.toInt < 2 ^ 63; omega)
    omega
  · rw [ite_eq_right hlt]
    have hx : ¬ x.toInt < 0 := fun ht => hlt (Int64.lt_iff_toInt_lt.mpr ht)
    omega

theorem clamp_u32_bounds (val low high : UInt32) (h : low ≤ high) :
    low ≤ clamp_u32 val low high ∧ clamp_u32 val low high ≤ high := by
  unfold clamp_u32
  simp only [Id.run, pure, ct_min_u32_spec, ct_max_u32_spec]
  bv_decide

theorem clamp_u64_bounds (val low high : UInt64) (h : low ≤ high) :
    low ≤ clamp_u64 val low high ∧ clamp_u64 val low high ≤ high := by
  unfold clamp_u64
  simp only [Id.run, pure, ct_min_u64_spec, ct_max_u64_spec]
  bv_decide

theorem clamp_i32_bounds (val low high : Int32) (h : low ≤ high) :
    low ≤ clamp_i32 val low high ∧ clamp_i32 val low high ≤ high := by
  unfold clamp_i32
  simp only [Id.run, pure, ct_min_i32_spec, ct_max_i32_spec]
  have h1 : low.toInt ≤ high.toInt := Int32.le_iff_toInt_le.mp h
  by_cases hlv : low < val
  · rw [ite_eq_left hlv]
    have hlv' : low.toInt < val.toInt := Int32.lt_iff_toInt_lt.mp hlv
    by_cases hvh : val < high
    · rw [ite_eq_left hvh]
      have hvh' : val.toInt < high.toInt := Int32.lt_iff_toInt_lt.mp hvh
      exact ⟨Int32.le_iff_toInt_le.mpr (by omega), Int32.le_iff_toInt_le.mpr (by omega)⟩
    · rw [ite_eq_right hvh]; exact ⟨h, Int32.le_refl _⟩
  · rw [ite_eq_right hlv]
    by_cases hlh : low < high
    · rw [ite_eq_left hlh]; exact ⟨Int32.le_refl _, h⟩
    · rw [ite_eq_right hlh]; exact ⟨h, Int32.le_refl _⟩

theorem clamp_i64_bounds (val low high : Int64) (h : low ≤ high) :
    low ≤ clamp_i64 val low high ∧ clamp_i64 val low high ≤ high := by
  unfold clamp_i64
  simp only [Id.run, pure, ct_min_i64_spec, ct_max_i64_spec]
  have h1 : low.toInt ≤ high.toInt := Int64.le_iff_toInt_le.mp h
  by_cases hlv : low < val
  · rw [ite_eq_left hlv]
    have hlv' : low.toInt < val.toInt := Int64.lt_iff_toInt_lt.mp hlv
    by_cases hvh : val < high
    · rw [ite_eq_left hvh]
      have hvh' : val.toInt < high.toInt := Int64.lt_iff_toInt_lt.mp hvh
      exact ⟨Int64.le_iff_toInt_le.mpr (by omega), Int64.le_iff_toInt_le.mpr (by omega)⟩
    · rw [ite_eq_right hvh]; exact ⟨h, Int64.le_refl _⟩
  · rw [ite_eq_right hlv]
    by_cases hlh : low < high
    · rw [ite_eq_left hlh]; exact ⟨Int64.le_refl _, h⟩
    · rw [ite_eq_right hlh]; exact ⟨h, Int64.le_refl _⟩

end GoslingProofs.CtProps
