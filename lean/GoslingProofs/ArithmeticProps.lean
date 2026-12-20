-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Arithmetic

namespace GoslingProofs.ArithmeticProps

open GoslingProofs.Gen.Arithmetic
open GoslingProofs.BitLemmas

private theorem arith_ct_lt_u32 (a b : UInt32) :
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

private theorem arith_ct_lt_u64 (a b : UInt64) :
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

private theorem arith_ct_mask_u32 (bit : UInt32) :
    ct_mask_u32 bit = if (bit &&& 1) == 1 then 0xFFFFFFFF else 0 := by
  apply uint32_ext_toBitVec
  unfold ct_mask_u32; simp only [Id.run, pure]
  by_cases h : (bit &&& 1) == 1
  · rw [ite_eq_left h, eq_of_beq h]; decide
  · rw [ite_eq_right h]
    have hz : bit &&& 1 = 0 := uint32_ext_toBitVec (by
      have hn : bit.toBitVec &&& 1 ≠ 1 := fun e => h (beq_iff_eq.mpr (uint32_ext_toBitVec e))
      bv_decide)
    rw [hz]; decide

private theorem arith_ct_mask_u64 (bit : UInt64) :
    ct_mask_u64 bit = if (bit &&& 1) == 1 then 0xFFFFFFFFFFFFFFFF else 0 := by
  apply uint64_ext_toBitVec
  unfold ct_mask_u64; simp only [Id.run, pure]
  by_cases h : (bit &&& 1) == 1
  · rw [ite_eq_left h, eq_of_beq h]; decide
  · rw [ite_eq_right h]
    have hz : bit &&& 1 = 0 := uint64_ext_toBitVec (by
      have hn : bit.toBitVec &&& 1 ≠ 1 := fun e => h (beq_iff_eq.mpr (uint64_ext_toBitVec e))
      bv_decide)
    rw [hz]; decide

private theorem arith_ct_is_zero_u32 (x : UInt32) :
    ct_is_zero_u32 x = if x == 0 then 1 else 0 := by
  apply uint32_ext_toBitVec
  unfold ct_is_zero_u32
  simp only [Id.run, pure, UInt32.toBitVec_xor, UInt32.toBitVec_and, shr_u32_31_bv,
    UInt32.toBitVec_or, UInt32.toBitVec_sub, UInt32.toBitVec_ofNat]
  by_cases h : x.toBitVec = 0
  · simp [uint32_ext_toBitVec h]
  · have hx : (x == 0) = false := beq_eq_false_iff_ne.mpr (fun e => h (congrArg UInt32.toBitVec e))
    rw [hx]; change _ = (0 : BitVec 32); bv_decide

private theorem arith_ct_is_zero_u64 (x : UInt64) :
    ct_is_zero_u64 x = if x == 0 then 1 else 0 := by
  apply uint64_ext_toBitVec
  unfold ct_is_zero_u64
  simp only [Id.run, pure, UInt64.toBitVec_xor, UInt64.toBitVec_and, shr_u64_63_bv,
    UInt64.toBitVec_or, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat]
  by_cases h : x.toBitVec = 0
  · simp [uint64_ext_toBitVec h]
  · have hx : (x == 0) = false := beq_eq_false_iff_ne.mpr (fun e => h (congrArg UInt64.toBitVec e))
    rw [hx]; change _ = (0 : BitVec 64); bv_decide

theorem add_sat_u32_spec (a b : UInt32) :
    (add_sat_u32 a b).toNat = min (a.toNat + b.toNat) (2 ^ 32 - 1) := by
  unfold add_sat_u32
  simp only [Id.run, pure, arith_ct_lt_u32, arith_ct_mask_u32]
  have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  by_cases h : a + b < a
  · rw [ite_eq_left h]
    have hlt : (a.toNat + b.toNat) % 2 ^ 32 < a.toNat := by
      simpa [UInt32.lt_iff_toNat_lt, UInt32.toNat_add] using h
    have hor : (a + b) ||| 0xFFFFFFFF = 0xFFFFFFFF := by bv_decide
    rw [show ((1 : UInt32) &&& 1 == 1) = true by decide, ite_eq_left rfl, hor]
    change 2 ^ 32 - 1 = min (a.toNat + b.toNat) (2 ^ 32 - 1)
    omega
  · rw [ite_eq_right h]
    have hge : a.toNat ≤ (a.toNat + b.toNat) % 2 ^ 32 := by
      have : ¬ (a + b).toNat < a.toNat := fun hl => h (UInt32.lt_iff_toNat_lt.mpr hl)
      rw [UInt32.toNat_add] at this; omega
    have hor : (a + b) ||| 0 = a + b := by bv_decide
    rw [show ((0 : UInt32) &&& 1 == 1) = false by decide, ite_eq_right Bool.false_ne_true, hor,
      UInt32.toNat_add]
    have hfit : a.toNat + b.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hfit]; omega

theorem add_sat_u64_spec (a b : UInt64) :
    (add_sat_u64 a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  unfold add_sat_u64
  simp only [Id.run, pure, arith_ct_lt_u64, arith_ct_mask_u64]
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  by_cases h : a + b < a
  · rw [ite_eq_left h]
    have hlt : (a.toNat + b.toNat) % 2 ^ 64 < a.toNat := by
      simpa [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] using h
    have hor : (a + b) ||| 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFFFFFFFFFF := by bv_decide
    rw [show ((1 : UInt64) &&& 1 == 1) = true by decide, ite_eq_left rfl, hor]
    change 2 ^ 64 - 1 = min (a.toNat + b.toNat) (2 ^ 64 - 1)
    omega
  · rw [ite_eq_right h]
    have hge : a.toNat ≤ (a.toNat + b.toNat) % 2 ^ 64 := by
      have : ¬ (a + b).toNat < a.toNat := fun hl => h (UInt64.lt_iff_toNat_lt.mpr hl)
      rw [UInt64.toNat_add] at this; omega
    have hor : (a + b) ||| 0 = a + b := by bv_decide
    rw [show ((0 : UInt64) &&& 1 == 1) = false by decide, ite_eq_right Bool.false_ne_true, hor,
      UInt64.toNat_add]
    have hfit : a.toNat + b.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hfit]; omega

theorem add_sat_u32_comm (a b : UInt32) : add_sat_u32 a b = add_sat_u32 b a :=
  uint32_ext_toNat (by simp [add_sat_u32_spec, Nat.add_comm])

theorem add_sat_u64_comm (a b : UInt64) : add_sat_u64 a b = add_sat_u64 b a :=
  uint64_ext_toNat (by simp [add_sat_u64_spec, Nat.add_comm])

theorem sub_sat_u32_spec (a b : UInt32) :
    (sub_sat_u32 a b).toNat = a.toNat - b.toNat := by
  unfold sub_sat_u32
  simp only [Id.run, pure, arith_ct_lt_u32, arith_ct_mask_u32]
  by_cases h : a < b
  · rw [ite_eq_left h]
    have hlt : a.toNat < b.toNat := UInt32.lt_iff_toNat_lt.mp h
    have hz : (a - b) &&& ~~~(0xFFFFFFFF : UInt32) = 0 := by bv_decide
    simp only [show ((1 : UInt32) &&& 1 == 1) = true by decide, ↓reduceIte, hz]
    change 0 = a.toNat - b.toNat; omega
  · rw [ite_eq_right h]
    have hle : b ≤ a := UInt32.le_iff_toNat_le.mpr (by
      have hnl : ¬ a.toNat < b.toNat := fun hl => h (UInt32.lt_iff_toNat_lt.mpr hl); omega)
    have hmask : (a - b) &&& ~~~(0 : UInt32) = a - b := by bv_decide
    simp only [show ((0 : UInt32) &&& 1 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, hmask]
    exact UInt32.toNat_sub_of_le a b hle

theorem sub_sat_u64_spec (a b : UInt64) :
    (sub_sat_u64 a b).toNat = a.toNat - b.toNat := by
  unfold sub_sat_u64
  simp only [Id.run, pure, arith_ct_lt_u64, arith_ct_mask_u64]
  by_cases h : a < b
  · rw [ite_eq_left h]
    have hlt : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h
    have hz : (a - b) &&& ~~~(0xFFFFFFFFFFFFFFFF : UInt64) = 0 := by bv_decide
    simp only [show ((1 : UInt64) &&& 1 == 1) = true by decide, ↓reduceIte, hz]
    change 0 = a.toNat - b.toNat; omega
  · rw [ite_eq_right h]
    have hle : b ≤ a := UInt64.le_iff_toNat_le.mpr (by
      have hnl : ¬ a.toNat < b.toNat := fun hl => h (UInt64.lt_iff_toNat_lt.mpr hl); omega)
    have hmask : (a - b) &&& ~~~(0 : UInt64) = a - b := by bv_decide
    simp only [show ((0 : UInt64) &&& 1 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, hmask]
    exact UInt64.toNat_sub_of_le a b hle

theorem mul_sat_u32_spec (a b : UInt32) :
    (mul_sat_u32 a b).toNat = min (a.toNat * b.toNat) (2 ^ 32 - 1) := by
  unfold mul_sat_u32
  simp only [Id.run, pure, Hiss.cast_u32_u64_eq, Hiss.cast_u64_u32_eq,
    arith_ct_is_zero_u32, arith_ct_mask_u32]
  have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  have hm_lt : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ = 2 ^ 64 := by decide
  let prod : UInt64 := UInt64.ofBitVec (a.toBitVec.setWidth 64) * UInt64.ofBitVec (b.toBitVec.setWidth 64)
  have hprod : prod.toNat = a.toNat * b.toNat := by
    change ((a.toBitVec.setWidth 64).toNat * (b.toBitVec.setWidth 64).toNat) % 2 ^ 64 = a.toNat * b.toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : a.toBitVec.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt hm_lt
  have hhi_nat : (UInt32.ofBitVec ((Hiss.shr prod 32).toBitVec.setWidth 32)).toNat =
      (a.toNat * b.toNat) / 2 ^ 32 := by
    change ((Hiss.shr prod 32).toBitVec.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, shr_u64_nat_bv]
    change (prod.toNat >>> 32) % 2 ^ 32 = _
    rw [hprod, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  have hlo_nat : (UInt32.ofBitVec ((prod &&& 0xFFFFFFFF).toBitVec.setWidth 32)).toNat =
      (a.toNat * b.toNat) % 2 ^ 32 := by
    change ((prod &&& 0xFFFFFFFF).toBitVec.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, show (prod &&& 0xFFFFFFFF).toBitVec.toNat =
      prod.toNat &&& (2 ^ 32 - 1) from BitVec.toNat_and _ _]
    rw [hprod, Nat.and_two_pow_sub_one_eq_mod]; omega
  by_cases hfit : a.toNat * b.toNat < 2 ^ 32
  · have hhz : UInt32.ofBitVec ((Hiss.shr prod 32).toBitVec.setWidth 32) = 0 :=
      uint32_ext_toNat (by rw [hhi_nat]; change (a.toNat * b.toNat) / 2 ^ 32 = 0; omega)
    have hmask : (if ((1 ^^^ if (UInt32.ofBitVec ((Hiss.shr prod 32).toBitVec.setWidth 32) == 0)
        then (1 : UInt32) else 0) &&& 1) == 1 then (0xFFFFFFFF : UInt32) else 0) = 0 := by
      rw [hhz]; decide
    have hor : UInt32.ofBitVec ((prod &&& 0xFFFFFFFF).toBitVec.setWidth 32) ||| 0 =
        UInt32.ofBitVec ((prod &&& 0xFFFFFFFF).toBitVec.setWidth 32) := by bv_decide
    change (UInt32.ofBitVec ((prod &&& 0xFFFFFFFF).toBitVec.setWidth 32) |||
        if ((1 ^^^ if (UInt32.ofBitVec ((Hiss.shr prod 32).toBitVec.setWidth 32) == 0)
            then (1 : UInt32) else 0) &&& 1) == 1 then (0xFFFFFFFF : UInt32) else 0).toNat = _
    rw [hmask, hor, hlo_nat, Nat.mod_eq_of_lt hfit]; omega
  · have hhnz : UInt32.ofBitVec ((Hiss.shr prod 32).toBitVec.setWidth 32) ≠ 0 := by
      intro hz; have := congrArg UInt32.toNat hz; rw [hhi_nat] at this; change (a.toNat * b.toNat) / 2 ^ 32 = 0 at this; omega
    have hbeq : (UInt32.ofBitVec ((Hiss.shr prod 32).toBitVec.setWidth 32) == 0) = false :=
      beq_eq_false_iff_ne.mpr hhnz
    have hmask : (if ((1 ^^^ if (UInt32.ofBitVec ((Hiss.shr prod 32).toBitVec.setWidth 32) == 0)
        then (1 : UInt32) else 0) &&& 1) == 1 then (0xFFFFFFFF : UInt32) else 0) = 0xFFFFFFFF := by
      rw [hbeq]; decide
    have hor : ∀ x : UInt32, x ||| 0xFFFFFFFF = 0xFFFFFFFF := by intro x; bv_decide
    change (UInt32.ofBitVec ((prod &&& 0xFFFFFFFF).toBitVec.setWidth 32) |||
        if ((1 ^^^ if (UInt32.ofBitVec ((Hiss.shr prod 32).toBitVec.setWidth 32) == 0)
            then (1 : UInt32) else 0) &&& 1) == 1 then (0xFFFFFFFF : UInt32) else 0).toNat = _
    rw [hmask, hor]; change 2 ^ 32 - 1 = _; omega

theorem shl_sat_u64_zero (shift : UInt32) :
    shl_sat_u64 0 shift = 0 := by
  simp [shl_sat_u64, Id.run, pure]

theorem shl_sat_u64_large_shift {base : UInt64} {shift : UInt32}
    (hb : base ≠ 0) (hs : shift ≥ 64) :
    shl_sat_u64 base shift = U64_MAX := by
  unfold shl_sat_u64
  simp [Id.run, pure, hb, hs]

theorem shl_sat_u64_spec (base : UInt64) (shift : UInt32) (hs : shift.toNat < 64) :
    (shl_sat_u64 base shift).toNat =
      if base.toNat * 2 ^ shift.toNat < 2 ^ 64 then base.toNat * 2 ^ shift.toNat
      else 2 ^ 64 - 1 := by
  unfold shl_sat_u64
  simp only [Id.run, pure, U64_MAX]
  by_cases hb : base = 0
  · subst hb; simp
  · have hge : ¬ (64 ≤ shift) := fun h => by
      have := UInt32.le_iff_toNat_le.mp h; change 64 ≤ shift.toNat at this; omega
    have hbz : (base == 0) = false := beq_eq_false_iff_ne.mpr hb
    have hge_d : decide (64 ≤ shift) = false := decide_eq_false hge
    simp only [hbz, Bool.false_eq_true, ↓reduceIte, hge]
    have hshl_nat : (Hiss.shl base shift).toNat = (base.toNat * 2 ^ shift.toNat) % 2 ^ 64 := by
      change (Hiss.shl base shift).toBitVec.toNat = _
      rw [show Hiss.shl base shift = Hiss.shl base shift.toNat from rfl,
        shl_u64_nat_bv, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq]; rfl
    have hback_nat : (Hiss.shr (Hiss.shl base shift) shift).toNat =
        ((base.toNat * 2 ^ shift.toNat) % 2 ^ 64) / 2 ^ shift.toNat := by
      change (Hiss.shr (Hiss.shl base shift) shift).toBitVec.toNat = _
      rw [show Hiss.shr (Hiss.shl base shift) shift = Hiss.shr (Hiss.shl base shift) shift.toNat from rfl,
        shr_u64_nat_bv, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
      exact congrArg (· / 2 ^ shift.toNat) hshl_nat
    have hpos : 0 < 2 ^ shift.toNat := Nat.two_pow_pos _
    by_cases hfit : base.toNat * 2 ^ shift.toNat < 2 ^ 64
    · rw [ite_eq_left hfit]
      have heq : Hiss.shr (Hiss.shl base shift) shift = base :=
        uint64_ext_toNat (by rw [hback_nat, Nat.mod_eq_of_lt hfit, Nat.mul_div_cancel _ hpos])
      have hne_f : (Hiss.shr (Hiss.shl base shift) shift != base) = false := by
        rw [heq]; simp
      rw [hne_f, ite_eq_right Bool.false_ne_true, hshl_nat, Nat.mod_eq_of_lt hfit]
    · rw [ite_eq_right hfit]
      have hne : Hiss.shr (Hiss.shl base shift) shift ≠ base := by
        intro heq
        have ht := congrArg UInt64.toNat heq
        rw [hback_nat] at ht
        have hpow : 2 ^ 64 = 2 ^ (64 - shift.toNat) * 2 ^ shift.toNat := by
          rw [← Nat.pow_add]; congr 1; omega
        have hlt_q : ((base.toNat * 2 ^ shift.toNat) % 2 ^ 64) / 2 ^ shift.toNat <
            2 ^ (64 - shift.toNat) := by
          have hm : (base.toNat * 2 ^ shift.toNat) % 2 ^ 64 < 2 ^ shift.toNat * 2 ^ (64 - shift.toNat) := by
            rw [Nat.mul_comm (2 ^ shift.toNat), ← hpow]; exact Nat.mod_lt _ (Nat.two_pow_pos 64)
          exact Nat.div_lt_of_lt_mul hm
        rw [ht] at hlt_q
        have : base.toNat * 2 ^ shift.toNat < 2 ^ 64 := by
          rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hlt_q hpos
        exact hfit this
      have hbn : (Hiss.shr (Hiss.shl base shift) shift != base) = true := bne_iff_ne.mpr hne
      rw [hbn, ite_eq_left rfl]; rfl

theorem add_sat_i64_spec (a b : Int64) :
    (add_sat_i64 a b).toInt =
      if a.toInt + b.toInt < -(2 ^ 63 : Int) then -(2 ^ 63 : Int)
      else if (2 ^ 63 - 1 : Int) < a.toInt + b.toInt then (2 ^ 63 - 1 : Int)
      else a.toInt + b.toInt := by
  have hbv : (add_sat_i64 a b).toBitVec =
      let ua := a.toBitVec; let ub := b.toBitVec; let usum := ua + ub
      let ovf := (((ua ^^^ usum) &&& (ub ^^^ usum)) >>> 63) &&& 1
      let om := 0 - ovf
      let sat := if (ua >>> 63) &&& 1 == 1 then (0x8000000000000000 : BitVec 64)
                 else 0x7FFFFFFFFFFFFFFF
      (usum &&& ~~~om) ||| (sat &&& om) := by
    unfold add_sat_i64 ct_select_u64 I64_MIN I64_MAX
    simp only [Id.run, pure, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq, arith_ct_mask_u64,
      Int64.toBitVec_ofBitVec, UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      UInt64.toBitVec_add]
    have hsh1 : (Hiss.shr ((UInt64.ofBitVec a.toBitVec ^^^ (UInt64.ofBitVec a.toBitVec + UInt64.ofBitVec b.toBitVec)) &&&
          (UInt64.ofBitVec b.toBitVec ^^^ (UInt64.ofBitVec a.toBitVec + UInt64.ofBitVec b.toBitVec))) 63).toBitVec =
          (((a.toBitVec ^^^ (a.toBitVec + b.toBitVec)) &&& (b.toBitVec ^^^ (a.toBitVec + b.toBitVec))) >>> 63) :=
      shr_u64_63_bv _
    have hsh2 : (Hiss.shr (UInt64.ofBitVec a.toBitVec) 63).toBitVec = (a.toBitVec >>> 63) :=
      shr_u64_63_bv _
    have hmin_bv : (-9223372036854775807 - 1 : Int64).toBitVec = (0x8000000000000000 : BitVec 64) := by decide
    have hmax_bv : (9223372036854775807 : Int64).toBitVec = (0x7FFFFFFFFFFFFFFF : BitVec 64) := by decide
    have hite1 : ∀ (c : UInt64),
        (if ((c &&& 1 &&& 1) == 1) = true then (0xFFFFFFFFFFFFFFFF : UInt64) else 0).toBitVec =
        0 - (c.toBitVec &&& 1) := by
      intro c; by_cases h : ((c &&& 1 &&& 1) == 1) = true
      · rw [ite_eq_left h]
        have hc1 : c.toBitVec &&& 1 = 1 := by
          have := congrArg UInt64.toBitVec (eq_of_beq h); bv_decide
        rw [hc1]; decide
      · rw [ite_eq_right h]
        have hc0 : c.toBitVec &&& 1 = 0 := by
          have hn : ¬ (c.toBitVec &&& 1 = 1) := fun e => h (beq_iff_eq.mpr (uint64_ext_toBitVec (by bv_decide)))
          bv_decide
        rw [hc0]; decide
    simp only [hite1, hsh1, hsh2, hmin_bv, hmax_bv]
    bv_decide
  have ha1 := a.le_toInt; have ha2 := a.toInt_lt
  have hb1 := b.le_toInt; have hb2 := b.toInt_lt
  have hsum_bv : (a.toBitVec + b.toBitVec).toInt = Int.bmod (a.toInt + b.toInt) (2 ^ 64) :=
    BitVec.toInt_add a.toBitVec b.toBitVec
  have hlo : a.toInt + b.toInt < -(2 ^ 63 : Int) ↔
      a.toBitVec.slt 0 = true ∧ b.toBitVec.slt 0 = true ∧ (a.toBitVec + b.toBitVec).slt 0 = false := by
    simp only [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]
    rw [hsum_bv]
    change a.toInt + b.toInt < -(2 ^ 63 : Int) ↔ a.toInt < 0 ∧ b.toInt < 0 ∧ ¬ Int.bmod (a.toInt + b.toInt) (2 ^ 64) < 0
    unfold Int.bmod; dsimp only
    rw [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by decide]
    split <;> omega
  have hhi : (2 ^ 63 - 1 : Int) < a.toInt + b.toInt ↔
      a.toBitVec.slt 0 = false ∧ b.toBitVec.slt 0 = false ∧ (a.toBitVec + b.toBitVec).slt 0 = true := by
    simp only [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]
    rw [hsum_bv]
    change (2 ^ 63 - 1 : Int) < a.toInt + b.toInt ↔ ¬ a.toInt < 0 ∧ ¬ b.toInt < 0 ∧ Int.bmod (a.toInt + b.toInt) (2 ^ 64) < 0
    unfold Int.bmod; dsimp only
    rw [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by decide]
    split <;> omega
  change (add_sat_i64 a b).toBitVec.toInt = _
  rw [hbv]
  by_cases hl : a.toInt + b.toInt < -(2 ^ 63 : Int)
  · rw [ite_eq_left hl]
    obtain ⟨hsa, hsb, hss⟩ := hlo.mp hl
    have heq : (let ua := a.toBitVec; let ub := b.toBitVec; let usum := ua + ub
        let ovf := (((ua ^^^ usum) &&& (ub ^^^ usum)) >>> 63) &&& 1
        let om := 0 - ovf
        let sat := if (ua >>> 63) &&& 1 == 1 then (0x8000000000000000 : BitVec 64)
                   else 0x7FFFFFFFFFFFFFFF
        (usum &&& ~~~om) ||| (sat &&& om)) = 0x8000000000000000 := by
      have ha_m : (a.toBitVec >>> 63) &&& 1 = 1 := by bv_decide
      have hovf : ((((a.toBitVec ^^^ (a.toBitVec + b.toBitVec)) &&&
          (b.toBitVec ^^^ (a.toBitVec + b.toBitVec))) >>> 63) &&& 1) = 1 := by bv_decide
      dsimp only; rw [ha_m, hovf]; bv_decide
    rw [heq]; decide
  · by_cases hh : (2 ^ 63 - 1 : Int) < a.toInt + b.toInt
    · rw [ite_eq_right hl, ite_eq_left hh]
      obtain ⟨hsa, hsb, hss⟩ := hhi.mp hh
      have heq : (let ua := a.toBitVec; let ub := b.toBitVec; let usum := ua + ub
          let ovf := (((ua ^^^ usum) &&& (ub ^^^ usum)) >>> 63) &&& 1
          let om := 0 - ovf
          let sat := if (ua >>> 63) &&& 1 == 1 then (0x8000000000000000 : BitVec 64)
                     else 0x7FFFFFFFFFFFFFFF
          (usum &&& ~~~om) ||| (sat &&& om)) = 0x7FFFFFFFFFFFFFFF := by
        have ha_m : (a.toBitVec >>> 63) &&& 1 = 0 := by bv_decide
        have hovf : ((((a.toBitVec ^^^ (a.toBitVec + b.toBitVec)) &&&
            (b.toBitVec ^^^ (a.toBitVec + b.toBitVec))) >>> 63) &&& 1) = 1 := by bv_decide
        dsimp only; rw [ha_m, hovf]; bv_decide
      rw [heq]; decide
    · rw [ite_eq_right hl, ite_eq_right hh]
      have hovf : ((((a.toBitVec ^^^ (a.toBitVec + b.toBitVec)) &&&
          (b.toBitVec ^^^ (a.toBitVec + b.toBitVec))) >>> 63) &&& 1) = 0 := by
        have hnlo : ¬ (a.toBitVec.slt 0 = true ∧ b.toBitVec.slt 0 = true ∧
            (a.toBitVec + b.toBitVec).slt 0 = false) := fun h => hl (hlo.mpr h)
        have hnhi : ¬ (a.toBitVec.slt 0 = false ∧ b.toBitVec.slt 0 = false ∧
            (a.toBitVec + b.toBitVec).slt 0 = true) := fun h => hh (hhi.mpr h)
        bv_decide
      have heq : (let ua := a.toBitVec; let ub := b.toBitVec; let usum := ua + ub
          let ovf := (((ua ^^^ usum) &&& (ub ^^^ usum)) >>> 63) &&& 1
          let om := 0 - ovf
          let sat := if (ua >>> 63) &&& 1 == 1 then (0x8000000000000000 : BitVec 64)
                     else 0x7FFFFFFFFFFFFFFF
          (usum &&& ~~~om) ||| (sat &&& om)) = a.toBitVec + b.toBitVec := by
        dsimp only; rw [hovf]; bv_decide
      rw [heq, hsum_bv]
      exact bmod64_eq (by omega) (by omega)

theorem sub_sat_i64_spec (a b : Int64) :
    (sub_sat_i64 a b).toInt =
      if a.toInt - b.toInt < -(2 ^ 63 : Int) then -(2 ^ 63 : Int)
      else if (2 ^ 63 - 1 : Int) < a.toInt - b.toInt then (2 ^ 63 - 1 : Int)
      else a.toInt - b.toInt := by
  have hbv : (sub_sat_i64 a b).toBitVec =
      let ua := a.toBitVec; let ub := b.toBitVec; let udiff := ua - ub
      let ovf := (((ua ^^^ ub) &&& (ua ^^^ udiff)) >>> 63) &&& 1
      let om := 0 - ovf
      let sat := if (ua >>> 63) &&& 1 == 1 then (0x8000000000000000 : BitVec 64)
                 else 0x7FFFFFFFFFFFFFFF
      (udiff &&& ~~~om) ||| (sat &&& om) := by
    unfold sub_sat_i64 ct_select_u64 I64_MIN I64_MAX
    simp only [Id.run, pure, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq, arith_ct_mask_u64,
      Int64.toBitVec_ofBitVec, UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
      UInt64.toBitVec_sub]
    have hsh1 : (Hiss.shr ((UInt64.ofBitVec a.toBitVec ^^^ UInt64.ofBitVec b.toBitVec) &&&
          (UInt64.ofBitVec a.toBitVec ^^^ (UInt64.ofBitVec a.toBitVec - UInt64.ofBitVec b.toBitVec))) 63).toBitVec =
          (((a.toBitVec ^^^ b.toBitVec) &&& (a.toBitVec ^^^ (a.toBitVec - b.toBitVec))) >>> 63) :=
      shr_u64_63_bv _
    have hsh2 : (Hiss.shr (UInt64.ofBitVec a.toBitVec) 63).toBitVec = (a.toBitVec >>> 63) :=
      shr_u64_63_bv _
    have hmin_bv : (-9223372036854775807 - 1 : Int64).toBitVec = (0x8000000000000000 : BitVec 64) := by decide
    have hmax_bv : (9223372036854775807 : Int64).toBitVec = (0x7FFFFFFFFFFFFFFF : BitVec 64) := by decide
    have hite1 : ∀ (c : UInt64),
        (if ((c &&& 1 &&& 1) == 1) = true then (0xFFFFFFFFFFFFFFFF : UInt64) else 0).toBitVec =
        0 - (c.toBitVec &&& 1) := by
      intro c; by_cases h : ((c &&& 1 &&& 1) == 1) = true
      · rw [ite_eq_left h]
        have hc1 : c.toBitVec &&& 1 = 1 := by
          have := congrArg UInt64.toBitVec (eq_of_beq h); bv_decide
        rw [hc1]; decide
      · rw [ite_eq_right h]
        have hc0 : c.toBitVec &&& 1 = 0 := by
          have hn : ¬ (c.toBitVec &&& 1 = 1) := fun e => h (beq_iff_eq.mpr (uint64_ext_toBitVec (by bv_decide)))
          bv_decide
        rw [hc0]; decide
    simp only [hite1, hsh1, hsh2, hmin_bv, hmax_bv]
    bv_decide
  have ha1 := a.le_toInt; have ha2 := a.toInt_lt
  have hb1 := b.le_toInt; have hb2 := b.toInt_lt
  have hdiff_bv : (a.toBitVec - b.toBitVec).toInt = Int.bmod (a.toInt - b.toInt) (2 ^ 64) :=
    BitVec.toInt_sub
  have hlo : a.toInt - b.toInt < -(2 ^ 63 : Int) ↔
      a.toBitVec.slt 0 = true ∧ b.toBitVec.slt 0 = false ∧ (a.toBitVec - b.toBitVec).slt 0 = false := by
    simp only [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]
    rw [hdiff_bv]
    change a.toInt - b.toInt < -(2 ^ 63 : Int) ↔ a.toInt < 0 ∧ ¬ b.toInt < 0 ∧ ¬ Int.bmod (a.toInt - b.toInt) (2 ^ 64) < 0
    unfold Int.bmod; dsimp only
    rw [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by decide]
    split <;> omega
  have hhi : (2 ^ 63 - 1 : Int) < a.toInt - b.toInt ↔
      a.toBitVec.slt 0 = false ∧ b.toBitVec.slt 0 = true ∧ (a.toBitVec - b.toBitVec).slt 0 = true := by
    simp only [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]
    rw [hdiff_bv]
    change (2 ^ 63 - 1 : Int) < a.toInt - b.toInt ↔ ¬ a.toInt < 0 ∧ b.toInt < 0 ∧ Int.bmod (a.toInt - b.toInt) (2 ^ 64) < 0
    unfold Int.bmod; dsimp only
    rw [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by decide]
    split <;> omega
  change (sub_sat_i64 a b).toBitVec.toInt = _
  rw [hbv]
  by_cases hl : a.toInt - b.toInt < -(2 ^ 63 : Int)
  · rw [ite_eq_left hl]
    obtain ⟨hsa, hsb, hss⟩ := hlo.mp hl
    have heq : (let ua := a.toBitVec; let ub := b.toBitVec; let udiff := ua - ub
        let ovf := (((ua ^^^ ub) &&& (ua ^^^ udiff)) >>> 63) &&& 1
        let om := 0 - ovf
        let sat := if (ua >>> 63) &&& 1 == 1 then (0x8000000000000000 : BitVec 64)
                   else 0x7FFFFFFFFFFFFFFF
        (udiff &&& ~~~om) ||| (sat &&& om)) = 0x8000000000000000 := by
      have ha_m : (a.toBitVec >>> 63) &&& 1 = 1 := by bv_decide
      have hovf : ((((a.toBitVec ^^^ b.toBitVec) &&&
          (a.toBitVec ^^^ (a.toBitVec - b.toBitVec))) >>> 63) &&& 1) = 1 := by bv_decide
      dsimp only; rw [ha_m, hovf]; bv_decide
    rw [heq]; decide
  · by_cases hh : (2 ^ 63 - 1 : Int) < a.toInt - b.toInt
    · rw [ite_eq_right hl, ite_eq_left hh]
      obtain ⟨hsa, hsb, hss⟩ := hhi.mp hh
      have heq : (let ua := a.toBitVec; let ub := b.toBitVec; let udiff := ua - ub
          let ovf := (((ua ^^^ ub) &&& (ua ^^^ udiff)) >>> 63) &&& 1
          let om := 0 - ovf
          let sat := if (ua >>> 63) &&& 1 == 1 then (0x8000000000000000 : BitVec 64)
                     else 0x7FFFFFFFFFFFFFFF
          (udiff &&& ~~~om) ||| (sat &&& om)) = 0x7FFFFFFFFFFFFFFF := by
        have ha_m : (a.toBitVec >>> 63) &&& 1 = 0 := by bv_decide
        have hovf : ((((a.toBitVec ^^^ b.toBitVec) &&&
            (a.toBitVec ^^^ (a.toBitVec - b.toBitVec))) >>> 63) &&& 1) = 1 := by bv_decide
        dsimp only; rw [ha_m, hovf]; bv_decide
      rw [heq]; decide
    · rw [ite_eq_right hl, ite_eq_right hh]
      have hovf : ((((a.toBitVec ^^^ b.toBitVec) &&&
          (a.toBitVec ^^^ (a.toBitVec - b.toBitVec))) >>> 63) &&& 1) = 0 := by
        have hnlo : ¬ (a.toBitVec.slt 0 = true ∧ b.toBitVec.slt 0 = false ∧
            (a.toBitVec - b.toBitVec).slt 0 = false) := fun h => hl (hlo.mpr h)
        have hnhi : ¬ (a.toBitVec.slt 0 = false ∧ b.toBitVec.slt 0 = true ∧
            (a.toBitVec - b.toBitVec).slt 0 = true) := fun h => hh (hhi.mpr h)
        bv_decide
      have heq : (let ua := a.toBitVec; let ub := b.toBitVec; let udiff := ua - ub
          let ovf := (((ua ^^^ ub) &&& (ua ^^^ udiff)) >>> 63) &&& 1
          let om := 0 - ovf
          let sat := if (ua >>> 63) &&& 1 == 1 then (0x8000000000000000 : BitVec 64)
                     else 0x7FFFFFFFFFFFFFFF
          (udiff &&& ~~~om) ||| (sat &&& om)) = a.toBitVec - b.toBitVec := by
        dsimp only; rw [hovf]; bv_decide
      rw [heq, hdiff_bv]
      exact bmod64_eq (by omega) (by omega)

theorem add_checked_u32_spec (a b : UInt32) :
    (add_checked_u32 a b).value = a + b ∧
      ((add_checked_u32 a b).overflow = true ↔ 2 ^ 32 ≤ a.toNat + b.toNat) := by
  unfold add_checked_u32
  simp only [Id.run, pure, arith_ct_lt_u32, true_and]
  have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  by_cases h : a + b < a
  · rw [ite_eq_left h]; simp
    have : (a.toNat + b.toNat) % 2 ^ 32 < a.toNat := by
      simpa [UInt32.lt_iff_toNat_lt, UInt32.toNat_add] using h
    omega
  · rw [ite_eq_right h]; simp
    have : ¬ (a.toNat + b.toNat) % 2 ^ 32 < a.toNat := by
      intro hl; apply h; exact UInt32.lt_iff_toNat_lt.mpr (by simpa [UInt32.toNat_add] using hl)
    omega

theorem add_checked_u64_spec (a b : UInt64) :
    (add_checked_u64 a b).value = a + b ∧
      ((add_checked_u64 a b).overflow = true ↔ 2 ^ 64 ≤ a.toNat + b.toNat) := by
  unfold add_checked_u64
  simp only [Id.run, pure, arith_ct_lt_u64, true_and]
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  by_cases h : a + b < a
  · rw [ite_eq_left h]; simp
    have : (a.toNat + b.toNat) % 2 ^ 64 < a.toNat := by
      simpa [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] using h
    omega
  · rw [ite_eq_right h]; simp
    have : ¬ (a.toNat + b.toNat) % 2 ^ 64 < a.toNat := by
      intro hl; apply h; exact UInt64.lt_iff_toNat_lt.mpr (by simpa [UInt64.toNat_add] using hl)
    omega

theorem rem_euclid_i64_div_zero (lhs : Int64) :
    rem_euclid_i64 lhs 0 = .error .divByZero := by
  simp [rem_euclid_i64, Hiss.emod]

theorem rem_euclid_i64_range (lhs rhs : Int64) (hr : rhs ≠ 0) :
    ∃ r, rem_euclid_i64 lhs rhs = .ok r ∧ 0 ≤ r.toInt ∧ r.toInt < rhs.toInt.natAbs := by
  have hnz : rhs.toInt ≠ 0 := fun h => hr (int64_ext_toInt h)
  have hlb := rhs.le_toInt; have hub := rhs.toInt_lt
  have h1 : 0 ≤ lhs.toInt.emod rhs.toInt := Int.emod_nonneg lhs.toInt hnz
  have h2 : lhs.toInt.emod rhs.toInt < rhs.toInt.natAbs := Int.emod_lt lhs.toInt hnz
  refine ⟨Int64.ofBitVec (BitVec.ofInt 64 (lhs.toInt.emod rhs.toInt)), ?_, ?_, ?_⟩
  · simp [rem_euclid_i64, Hiss.emod, hnz]; rfl
  · change 0 ≤ (BitVec.ofInt 64 (lhs.toInt.emod rhs.toInt)).toInt
    rw [BitVec.toInt_ofInt, Int.bmod]; dsimp only; split <;> omega
  · change (BitVec.ofInt 64 (lhs.toInt.emod rhs.toInt)).toInt < rhs.toInt.natAbs
    rw [BitVec.toInt_ofInt, Int.bmod]; dsimp only; split <;> omega

theorem fast_mod_reduce_i32_div_zero (x : Int32) :
    fast_mod_reduce_i32 x 0 = .error .divByZero := by
  simp [fast_mod_reduce_i32, Hiss.emod]

theorem fast_mod_reduce_i32_range (x q : Int32) (hq : 0 < q.toInt) :
    ∃ r, fast_mod_reduce_i32 x q = .ok r ∧ 0 ≤ r.toInt ∧ r.toInt < q.toInt := by
  have hnz : q.toInt ≠ 0 := by omega
  have hqu := q.toInt_lt
  have h1 : 0 ≤ x.toInt.emod q.toInt := Int.emod_nonneg x.toInt hnz
  have h2 : x.toInt.emod q.toInt < q.toInt := by
    have := Int.emod_lt x.toInt hnz
    change x.toInt % q.toInt < q.toInt
    change x.toInt % q.toInt < q.toInt.natAbs at this
    omega
  let r0 : Int32 := Int32.ofBitVec (BitVec.ofInt 32 (x.toInt.emod q.toInt))
  have hr0 : r0.toInt = x.toInt.emod q.toInt := by
    change (BitVec.ofInt 32 (x.toInt.emod q.toInt)).toInt = _
    rw [BitVec.toInt_ofInt, Int.bmod]; dsimp only; split <;> omega
  refine ⟨r0, ?_, by omega, by omega⟩
  unfold fast_mod_reduce_i32
  have he : Hiss.emod x q = .ok r0 := by simp [Hiss.emod, hnz]; rfl
  rw [he]
  have hnl : ¬ (r0 < 0) := by
    rw [Int32.lt_iff_toInt_lt]; change ¬ r0.toInt < 0; omega
  change Except.ok (if r0 < 0 then r0 + q else r0) = Except.ok r0
  rw [ite_eq_right hnl]

theorem div_euclid_i64_div_zero (lhs : Int64) :
    div_euclid_i64 lhs 0 = .error .divByZero := by
  unfold div_euclid_i64
  simp [Hiss.div]
  rfl

private theorem tdiv_range_i64 (a b : Int) (ha1 : -(2 ^ 63 : Int) ≤ a) (ha2 : a < 2 ^ 63)
    (hb1 : -(2 ^ 63 : Int) ≤ b) (hb2 : b < 2 ^ 63) (hnz : b ≠ 0)
    (hmin : ¬ (a = -(2 ^ 63 : Int) ∧ b = -1)) :
    -(2 ^ 63 : Int) ≤ Int.tdiv a b ∧ Int.tdiv a b < 2 ^ 63 := by
  have habs : (Int.tdiv a b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  have hbpos : 0 < b.natAbs := by omega
  by_cases hbig : a.natAbs = 2 ^ 63
  · by_cases hb1' : b.natAbs = 1
    · have haeq : a = -(2 ^ 63 : Int) := by omega
      have hbeq : b = 1 := by omega
      subst haeq; subst hbeq; simp
    · have hgt : 2 ≤ b.natAbs := by omega
      have hd : a.natAbs / b.natAbs ≤ 2 ^ 63 / 2 := by
        rw [hbig]; exact Nat.div_le_div_left hgt (by omega)
      omega
  · have hd : a.natAbs / b.natAbs ≤ a.natAbs := Nat.div_le_self _ _
    omega

theorem div_euclid_i64_identity (lhs rhs : Int64)
    (hr : rhs ≠ 0) (hmin : ¬ (lhs = Int64.minValue ∧ rhs = -1)) :
    ∃ q r, div_euclid_i64 lhs rhs = .ok q ∧ rem_euclid_i64 lhs rhs = .ok r ∧
      lhs.toInt = q.toInt * rhs.toInt + r.toInt := by
  have hnz : rhs.toInt ≠ 0 := fun h => hr (int64_ext_toInt h)
  have hno_ovf : ¬ (lhs.toInt = -(2 ^ 63 : Int) ∧ rhs.toInt = -1) := by
    rintro ⟨hl, hr'⟩; exact hmin ⟨int64_ext_toInt hl, int64_ext_toInt hr'⟩
  have hl1 := lhs.le_toInt; have hl2 := lhs.toInt_lt
  have hr1 := rhs.le_toInt; have hr2 := rhs.toInt_lt
  have hq_range := tdiv_range_i64 lhs.toInt rhs.toInt hl1 hl2 hr1 hr2 hnz hno_ovf
  let q0 : Int64 := Int64.ofBitVec (BitVec.ofInt 64 (Int.tdiv lhs.toInt rhs.toInt))
  let r0 : Int64 := Int64.ofBitVec (BitVec.ofInt 64 (Int.emod lhs.toInt rhs.toInt))
  have hq0_int : q0.toInt = Int.tdiv lhs.toInt rhs.toInt := by
    change (BitVec.ofInt 64 (Int.tdiv lhs.toInt rhs.toInt)).toInt = _
    rw [BitVec.toInt_ofInt, Int.bmod]; dsimp only; split <;> omega
  have hr0_nonneg : 0 ≤ Int.emod lhs.toInt rhs.toInt := Int.emod_nonneg lhs.toInt hnz
  have hr0_lt : Int.emod lhs.toInt rhs.toInt < rhs.toInt.natAbs := Int.emod_lt lhs.toInt hnz
  have hr0_int : r0.toInt = Int.emod lhs.toInt rhs.toInt := by
    change (BitVec.ofInt 64 (Int.emod lhs.toInt rhs.toInt)).toInt = _
    rw [BitVec.toInt_ofInt, Int.bmod]; dsimp only; split <;> omega
  have hdiv : Hiss.div lhs rhs = .ok q0 := by
    unfold Hiss.div
    simp only [Hiss.goose_int_toInt_i64, hnz, beq_iff_eq, ↓reduceIte, Bool.and_eq_true]
    rw [ite_eq_right (by
      change ¬ (((true = true ∧ (64 : Nat) = 64) ∧ lhs.toInt = -(2 ^ 63 : Int)) ∧ rhs.toInt = -1)
      intro hc; exact hno_ovf ⟨hc.1.2, hc.2⟩)]
    rfl
  have hrem : Hiss.emod lhs rhs = .ok r0 := by simp [Hiss.emod, hnz]; rfl
  let lhs_neg := (Hiss.shr (Hiss.cast lhs : UInt64) 63) &&& 1
  let rem_nz := 1 ^^^ (ct_is_zero_u64 (Hiss.cast r0 : UInt64))
  let need_adj := ct_mask_u64 (lhs_neg &&& rem_nz)
  let rhs_neg := (Hiss.shr (Hiss.cast rhs : UInt64) 63) &&& 1
  let adj := ct_select_u64 (ct_mask_u64 rhs_neg) 1 U64_MAX
  let q_res : Int64 := Hiss.cast ((Hiss.cast q0 : UInt64) + (adj &&& need_adj))
  refine ⟨q_res, r0, ?_, ?_, ?_⟩
  · simp [div_euclid_i64, hdiv, hrem, q_res, need_adj, adj, lhs_neg, rem_nz, rhs_neg]; rfl
  · simp [rem_euclid_i64, hrem]
  · have hed := Int.mul_ediv_add_emod lhs.toInt rhs.toInt
    have hq_ediv : q_res.toInt = Int.ediv lhs.toInt rhs.toInt := by
      have hl_neg : lhs_neg = if lhs.toInt < 0 then 1 else 0 := by
        apply uint64_ext_toBitVec
        simp only [lhs_neg, Hiss.cast_i64_u64_eq, UInt64.toBitVec_and, shr_u64_63_bv,
          UInt64.toBitVec_ofNat]
        by_cases hn : lhs.toInt < 0
        · rw [ite_eq_left hn]
          have hs : lhs.toBitVec.slt 0 = true := BitVec.slt_iff_toInt_lt.mpr hn
          bv_decide
        · rw [ite_eq_right hn]
          have hs : lhs.toBitVec.slt 0 = false := by
            rw [Bool.eq_false_iff]; intro ht; exact hn (BitVec.slt_iff_toInt_lt.mp ht)
          bv_decide
      have hr_neg : rhs_neg = if rhs.toInt < 0 then 1 else 0 := by
        apply uint64_ext_toBitVec
        simp only [rhs_neg, Hiss.cast_i64_u64_eq, UInt64.toBitVec_and, shr_u64_63_bv,
          UInt64.toBitVec_ofNat]
        by_cases hn : rhs.toInt < 0
        · rw [ite_eq_left hn]
          have hs : rhs.toBitVec.slt 0 = true := BitVec.slt_iff_toInt_lt.mpr hn
          bv_decide
        · rw [ite_eq_right hn]
          have hs : rhs.toBitVec.slt 0 = false := by
            rw [Bool.eq_false_iff]; intro ht; exact hn (BitVec.slt_iff_toInt_lt.mp ht)
          bv_decide
      have hr_nz : rem_nz = if r0.toInt = 0 then 0 else 1 := by
        simp only [rem_nz, arith_ct_is_zero_u64, Hiss.cast_i64_u64_eq]
        by_cases hz : r0.toInt = 0
        · have : UInt64.ofBitVec r0.toBitVec = 0 :=
            uint64_ext_toBitVec (congrArg Int64.toBitVec (int64_ext_toInt hz))
          simp [this, hz]
        · have hne0 : UInt64.ofBitVec r0.toBitVec ≠ 0 := by
            intro he; apply hz
            exact congrArg Int64.toInt (Int64.toBitVec_inj.mp (congrArg UInt64.toBitVec he))
          have hbf : (UInt64.ofBitVec r0.toBitVec == 0) = false := beq_eq_false_iff_ne.mpr hne0
          rw [hbf]; simp [hz]
      have htd_rel : Int.ediv lhs.toInt rhs.toInt =
          if lhs.toInt < 0 ∧ Int.emod lhs.toInt rhs.toInt ≠ 0 then
            if rhs.toInt < 0 then Int.tdiv lhs.toInt rhs.toInt + 1
            else Int.tdiv lhs.toInt rhs.toInt - 1
          else Int.tdiv lhs.toInt rhs.toInt := by
        have htm : Int.tdiv lhs.toInt rhs.toInt =
            if lhs.toInt < 0 ∧ Int.emod lhs.toInt rhs.toInt ≠ 0 then
              if rhs.toInt < 0 then Int.ediv lhs.toInt rhs.toInt - 1
              else Int.ediv lhs.toInt rhs.toInt + 1
            else Int.ediv lhs.toInt rhs.toInt := by
          rw [Int.tdiv_eq_ediv]
          have hdvd : rhs.toInt ∣ lhs.toInt ↔ Int.emod lhs.toInt rhs.toInt = 0 :=
            Int.dvd_iff_emod_eq_zero
          have hdiv_eq : lhs.toInt / rhs.toInt = Int.ediv lhs.toInt rhs.toInt := rfl
          by_cases hn : lhs.toInt < 0 <;> by_cases hre : Int.emod lhs.toInt rhs.toInt = 0 <;>
            by_cases hs : rhs.toInt < 0
          · simp [hn, hre, hdvd, hdiv_eq]
          · simp [hn, hre, hdvd, hdiv_eq]
          · have hsg : rhs.toInt.sign = -1 := Int.sign_eq_neg_one_of_neg hs
            simp [hn, hre, hs, hdvd, hsg, hdiv_eq]; omega
          · have hsg : rhs.toInt.sign = 1 := Int.sign_eq_one_of_pos (by omega)
            simp [hn, hre, hs, hdvd, hsg, hdiv_eq]
          · simp [hn, hre, hdiv_eq, show (0 : Int) ≤ lhs.toInt by omega]
          · simp [hn, hre, hdiv_eq, show (0 : Int) ≤ lhs.toInt by omega]
          · simp [hn, hre, hdiv_eq, show (0 : Int) ≤ lhs.toInt by omega]
          · simp [hn, hre, hdiv_eq, show (0 : Int) ≤ lhs.toInt by omega]
        by_cases hn : lhs.toInt < 0 <;> by_cases hre : Int.emod lhs.toInt rhs.toInt = 0 <;>
          by_cases hs : rhs.toInt < 0 <;> simp only [hn, hre, hs, ↓reduceIte,
            false_and, true_and] at htm ⊢ <;> omega
      have htd_nonpos : lhs.toInt < 0 → ¬ rhs.toInt < 0 → Int.tdiv lhs.toInt rhs.toInt ≤ 0 := by
        intro hn hs
        cases hl : lhs.toInt with
        | ofNat n =>
          have : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
          rw [hl] at hn; omega
        | negSucc m =>
          cases hr : rhs.toInt with
          | negSucc k =>
            have : Int.negSucc k < 0 := Int.negSucc_lt_zero k
            rw [hr] at hs; omega
          | ofNat k =>
            change Int.negOfNat (m.succ / k) ≤ 0
            cases (m.succ / k) <;> simp [Int.negOfNat]
            exact Int.le_of_lt (Int.negSucc_lt_zero _)
      have he_range : -(2 ^ 63 : Int) ≤ Int.ediv lhs.toInt rhs.toInt ∧
          Int.ediv lhs.toInt rhs.toInt < 2 ^ 63 := by
        rw [htd_rel]
        by_cases hn : lhs.toInt < 0 <;> by_cases hre : Int.emod lhs.toInt rhs.toInt = 0 <;>
          by_cases hs : rhs.toInt < 0 <;> simp [hn, hre, hs] <;>
          (try omega)
        · have hnn : 0 ≤ Int.tdiv lhs.toInt rhs.toInt :=
            Int.tdiv_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have hgt : 2 ≤ rhs.toInt.natAbs ∨ rhs.toInt = -1 := by omega
          rcases hgt with h2 | h1'
          · have habs := Int.natAbs_tdiv lhs.toInt rhs.toInt
            have hd : (Int.tdiv lhs.toInt rhs.toInt).natAbs ≤ 2 ^ 63 / 2 := by
              rw [habs]
              calc lhs.toInt.natAbs / rhs.toInt.natAbs ≤ 2 ^ 63 / rhs.toInt.natAbs :=
                    Nat.div_le_div_right (by omega)
                _ ≤ 2 ^ 63 / 2 := Nat.div_le_div_left h2 (by omega)
            omega
          · rw [h1'] at hre; exact absurd (Int.emod_eq_zero_of_dvd ⟨-lhs.toInt, by omega⟩) hre
        · have hnp : Int.tdiv lhs.toInt rhs.toInt ≤ 0 := htd_nonpos hn hs
          have hgt : 2 ≤ rhs.toInt.natAbs ∨ rhs.toInt = 1 := by omega
          rcases hgt with h2 | h1'
          · have habs := Int.natAbs_tdiv lhs.toInt rhs.toInt
            have hd : (Int.tdiv lhs.toInt rhs.toInt).natAbs ≤ 2 ^ 63 / 2 := by
              rw [habs]
              calc lhs.toInt.natAbs / rhs.toInt.natAbs ≤ 2 ^ 63 / rhs.toInt.natAbs :=
                    Nat.div_le_div_right (by omega)
                _ ≤ 2 ^ 63 / 2 := Nat.div_le_div_left h2 (by omega)
            omega
          · rw [h1'] at hre; exact absurd (by change lhs.toInt % 1 = 0; omega) hre
      simp only [q_res, need_adj, adj, hl_neg, hr_neg, hr_nz, arith_ct_mask_u64, ct_select_u64, U64_MAX]
      by_cases hn : lhs.toInt < 0 <;> by_cases hz : r0.toInt = 0 <;> by_cases hs : rhs.toInt < 0
      · have hre : Int.emod lhs.toInt rhs.toInt = 0 := by omega
        simp [hn, hz, hs, htd_rel, hre, hq0_int, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
      · have hre : Int.emod lhs.toInt rhs.toInt = 0 := by omega
        simp [hn, hz, hs, htd_rel, hre, hq0_int, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
      · have hre : Int.emod lhs.toInt rhs.toInt ≠ 0 := by omega
        simp only [hn, hz, hs, ↓reduceIte, htd_rel, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq,
          Id.run, pure, true_and, hre, ne_eq, not_false_eq_true,
          show ((1 : UInt64) &&& 1 == 1) = true by decide,
          show ((1 : UInt64) &&& 1 &&& 1 == 1) = true by decide]
        change (q0.toBitVec + 1).toInt = Int.tdiv lhs.toInt rhs.toInt + 1
        rw [BitVec.toInt_add, show q0.toBitVec.toInt = q0.toInt from rfl, hq0_int,
          show (1 : BitVec 64).toInt = 1 from rfl]
        exact bmod64_eq (by rw [htd_rel] at he_range; simp [hn, hre, hs] at he_range; omega)
          (by rw [htd_rel] at he_range; simp [hn, hre, hs] at he_range; omega)
      · have hre : Int.emod lhs.toInt rhs.toInt ≠ 0 := by omega
        simp only [hn, hz, hs, ↓reduceIte, htd_rel, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq,
          Id.run, pure, true_and, hre, ne_eq, not_false_eq_true,
          show ((0 : UInt64) &&& 1 == 1) = false by decide,
          show ((1 : UInt64) &&& 1 &&& 1 == 1) = true by decide]
        change (q0.toBitVec + 0xFFFFFFFFFFFFFFFF).toInt = Int.tdiv lhs.toInt rhs.toInt - 1
        rw [BitVec.toInt_add, show q0.toBitVec.toInt = q0.toInt from rfl, hq0_int,
          show (0xFFFFFFFFFFFFFFFF : BitVec 64).toInt = -1 from rfl]
        have heq := bmod64_eq (x := Int.tdiv lhs.toInt rhs.toInt + (-1))
          (by rw [htd_rel] at he_range; simp [hn, hre, hs] at he_range; omega)
          (by rw [htd_rel] at he_range; simp [hn, hre, hs] at he_range; omega)
        omega
      · simp [hn, hs, htd_rel, hq0_int, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
      · simp [hn, hs, htd_rel, hq0_int, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
      · simp [hn, hs, htd_rel, hq0_int, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
      · simp [hn, hs, htd_rel, hq0_int, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
    rw [hq_ediv, hr0_int, Int.mul_comm]
    exact hed.symm

end GoslingProofs.ArithmeticProps
