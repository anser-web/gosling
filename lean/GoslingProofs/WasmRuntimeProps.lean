-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Types
import GoslingProofs.Gen.State
import GoslingProofs.Gen.Linker
import GoslingProofs.Gen.Host
import GoslingProofs.Gen.Module
import GoslingProofs.Gen.Wasi

namespace GoslingProofs.WasmRuntimeProps

open GoslingProofs.Gen
open GoslingProofs.BitLemmas

-- Types & tagged value representation

theorem is_ref_type_spec (vt : Types.ValType) :
    Types.is_ref_type vt = true ↔
      vt = .FuncRef ∨ vt = .ExternRef ∨ vt = .ExnRef := by
  cases vt <;> simp [Types.is_ref_type, Id.run, pure]

theorem val_i32_roundtrip (v : Int32) :
    let val := Types.val_i32 v
    val.kind = .I32 ∧ (Hiss.cast (Hiss.cast val.bits : UInt32) : Int32) = v := by
  simp only [Types.val_i32, Id.run, pure, Hiss.cast_i32_u32_eq, Hiss.cast_u32_u64_eq,
    Hiss.cast_u64_u32_eq, Hiss.cast_u32_i32_eq, true_and]
  rw [← Int32.toBitVec_inj]
  change (v.toBitVec.setWidth 64).setWidth 32 = v.toBitVec
  bv_decide

theorem val_u32_roundtrip (v : UInt32) :
    let val := Types.val_u32 v
    val.kind = .I32 ∧ (Hiss.cast val.bits : UInt32) = v := by
  simp only [Types.val_u32, Id.run, pure, Hiss.cast_u32_u64_eq, Hiss.cast_u64_u32_eq, true_and]
  apply uint32_ext_toBitVec
  change (v.toBitVec.setWidth 64).setWidth 32 = v.toBitVec
  bv_decide

theorem val_i64_roundtrip (v : Int64) :
    let val := Types.val_i64 v
    val.kind = .I64 ∧ (Hiss.cast val.bits : Int64) = v := by
  simp [Types.val_i64, Id.run, pure, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]

theorem val_u64_roundtrip (v : UInt64) :
    let val := Types.val_u64 v
    val.kind = .I64 ∧ val.bits = v := by
  simp [Types.val_u64, Id.run, pure]

theorem val_funcref_spec (idx : UInt32) :
    (Types.val_funcref idx).kind = .FuncRef ∧
      (Hiss.cast (Types.val_funcref idx).bits : UInt32) = idx := by
  simp only [Types.val_funcref, Id.run, pure, Hiss.cast_u32_u64_eq, Hiss.cast_u64_u32_eq, true_and]
  apply uint32_ext_toBitVec
  change (idx.toBitVec.setWidth 64).setWidth 32 = idx.toBitVec
  bv_decide

theorem val_externref_spec (idx : UInt32) :
    (Types.val_externref idx).kind = .ExternRef ∧
      (Hiss.cast (Types.val_externref idx).bits : UInt32) = idx := by
  simp only [Types.val_externref, Id.run, pure, Hiss.cast_u32_u64_eq, Hiss.cast_u64_u32_eq, true_and]
  apply uint32_ext_toBitVec
  change (idx.toBitVec.setWidth 64).setWidth 32 = idx.toBitVec
  bv_decide

theorem val_null_ref_spec (vt : Types.ValType) :
    (Types.val_null_ref vt).kind = vt ∧ (Types.val_null_ref vt).bits = Types.REF_NULL_BITS := by
  simp [Types.val_null_ref, Id.run, pure]

-- W3C WebAssembly Section 4.3.2 truncated-toward-zero signed division & remainder

theorem wasm_div_rem_i32_s_div_zero (a : Int32) :
    State.wasm_div_rem_i32_s a 0 = .error .divByZero := by
  unfold State.wasm_div_rem_i32_s
  by_cases ha : a < 0 <;> simp [ha, Hiss.div, Hiss.cast_i32_u32_eq] <;> rfl

theorem wasm_div_rem_i64_s_div_zero (a : Int64) :
    State.wasm_div_rem_i64_s a 0 = .error .divByZero := by
  unfold State.wasm_div_rem_i64_s
  by_cases ha : a < 0 <;> simp [ha, Hiss.div, Hiss.cast_i64_u64_eq] <;> rfl

theorem wasm_div_rem_i32_s_min_neg1 :
    State.wasm_div_rem_i32_s (-2147483648) (-1) = .ok (-2147483648, 0) := by
  decide

theorem wasm_div_rem_i64_s_min_neg1 :
    State.wasm_div_rem_i64_s (-9223372036854775808) (-1) = .ok (-9223372036854775808, 0) := by
  decide

private theorem uint32_abs_i32 (a : Int32) :
    (if a < 0 then 0 - (Hiss.cast a : UInt32) else (Hiss.cast a : UInt32)).toNat = a.toInt.natAbs := by
  have ha1 := a.le_toInt; have ha2 := a.toInt_lt
  rw [Hiss.cast_i32_u32_eq]
  by_cases hn : a < 0
  · rw [ite_eq_left hn]
    have hlt : a.toInt < 0 := Int32.lt_iff_toInt_lt.mp hn
    change (0 - a.toBitVec).toNat = a.toInt.natAbs
    rw [BitVec.toNat_sub, show (0 : BitVec 32).toNat = 0 from rfl]
    have hbi : a.toBitVec.toInt = a.toInt := rfl
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod] at hbi
    dsimp only at hbi
    have hlt_bv := a.toBitVec.isLt
    split at hbi <;> omega
  · rw [ite_eq_right hn]
    have hge : 0 ≤ a.toInt := by
      have : ¬ a.toInt < 0 := fun hlt => hn (Int32.lt_iff_toInt_lt.mpr (by simpa using hlt))
      omega
    have hbi : a.toBitVec.toInt = a.toInt := rfl
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod] at hbi
    dsimp only at hbi
    have hlt_bv := a.toBitVec.isLt
    change a.toBitVec.toNat = a.toInt.natAbs
    split at hbi <;> omega

private theorem uint64_abs_i64 (a : Int64) :
    (if a < 0 then 0 - (Hiss.cast a : UInt64) else (Hiss.cast a : UInt64)).toNat = a.toInt.natAbs := by
  have ha1 := a.le_toInt; have ha2 := a.toInt_lt
  rw [Hiss.cast_i64_u64_eq]
  by_cases hn : a < 0
  · rw [ite_eq_left hn]
    have hlt : a.toInt < 0 := Int64.lt_iff_toInt_lt.mp hn
    change (0 - a.toBitVec).toNat = a.toInt.natAbs
    rw [BitVec.toNat_sub, show (0 : BitVec 64).toNat = 0 from rfl]
    have hbi : a.toBitVec.toInt = a.toInt := rfl
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod] at hbi
    dsimp only at hbi
    have hlt_bv := a.toBitVec.isLt
    split at hbi <;> omega
  · rw [ite_eq_right hn]
    have hge : 0 ≤ a.toInt := by
      have : ¬ a.toInt < 0 := fun hlt => hn (Int64.lt_iff_toInt_lt.mpr (by simpa using hlt))
      omega
    have hbi : a.toBitVec.toInt = a.toInt := rfl
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod] at hbi
    dsimp only at hbi
    have hlt_bv := a.toBitVec.isLt
    change a.toBitVec.toNat = a.toInt.natAbs
    split at hbi <;> omega

theorem wasm_div_rem_i32_s_spec (a b : Int32)
    (hb : b ≠ 0) (hmin : ¬ (a = Int32.minValue ∧ b = -1)) :
    ∃ q r, State.wasm_div_rem_i32_s a b = .ok (q, r) ∧
      q.toInt = Int.tdiv a.toInt b.toInt ∧
      r.toInt = Int.tmod a.toInt b.toInt ∧
      a.toInt = q.toInt * b.toInt + r.toInt ∧
      r.toInt.natAbs < b.toInt.natAbs := by
  let ua : UInt32 := if a < 0 then 0 - (Hiss.cast a : UInt32) else (Hiss.cast a : UInt32)
  let ub : UInt32 := if b < 0 then 0 - (Hiss.cast b : UInt32) else (Hiss.cast b : UInt32)
  have hua : ua.toNat = a.toInt.natAbs := uint32_abs_i32 a
  have hub : ub.toNat = b.toInt.natAbs := uint32_abs_i32 b
  have hub_nz : ub.toNat ≠ 0 := by
    rw [hub]; intro hz; exact hb (int32_ext_toInt (by change b.toInt = 0; omega))
  let qmag : UInt32 := UInt32.ofBitVec (BitVec.ofInt 32 (Int.tdiv (ua.toNat : Int) (ub.toNat : Int)))
  let rmag : UInt32 := UInt32.ofBitVec (BitVec.ofInt 32 (Int.emod (ua.toNat : Int) (ub.toNat : Int)))
  have hqm : qmag.toNat = ua.toNat / ub.toNat := by
    change (BitVec.ofInt 32 _).toNat = _
    have htd : Int.tdiv (ua.toNat : Int) (ub.toNat : Int) = ((ua.toNat / ub.toNat : Nat) : Int) := by
      cases hx : ua.toNat <;> cases hy : ub.toNat <;> simp [Int.tdiv]
    rw [htd, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ua.toBitVec.isLt)
  have hrm : rmag.toNat = ua.toNat % ub.toNat := by
    change (BitVec.ofInt 32 _).toNat = _
    have hem : Int.emod (ua.toNat : Int) (ub.toNat : Int) = ((ua.toNat % ub.toNat : Nat) : Int) := by
      change (ua.toNat : Int) % (ub.toNat : Int) = _
      exact (Int.natCast_emod ua.toNat ub.toNat).symm
    rw [hem, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ua.toBitVec.isLt)
  have hdiv : Hiss.div ua ub = .ok qmag := by
    simp [Hiss.div, hub_nz]; rfl
  have hrem : Hiss.emod ua ub = .ok rmag := by
    simp [Hiss.emod, hub_nz]; rfl
  let q : Int32 := if (a < 0) != (b < 0) then (Hiss.cast (0 - qmag) : Int32) else (Hiss.cast qmag : Int32)
  let r : Int32 := if a < 0 then (Hiss.cast (0 - rmag) : Int32) else (Hiss.cast rmag : Int32)
  have ha1 := a.le_toInt; have ha2 := a.toInt_lt
  have hb1 := b.le_toInt; have hb2 := b.toInt_lt
  have hno : ¬ (a.toInt = -(2 ^ 31 : Int) ∧ b.toInt = -1) := by
    rintro ⟨ha', hb'⟩; exact hmin ⟨int32_ext_toInt ha', int32_ext_toInt hb'⟩
  have hq_range : qmag.toNat < 2 ^ 31 ∨ ((a < 0) != (b < 0) ∧ qmag.toNat = 2 ^ 31) := by
    rw [hqm, hua, hub]
    by_cases hbig : a.toInt.natAbs = 2 ^ 31
    · by_cases hb1' : b.toInt.natAbs = 1
      · right
        have ha_neg : a < 0 := Int32.lt_iff_toInt_lt.mpr (by change a.toInt < 0; omega)
        have hb_pos : ¬ (b < 0) := fun hlt => by have : b.toInt < 0 := Int32.lt_iff_toInt_lt.mp hlt; omega
        exact ⟨by simp [ha_neg, hb_pos], by rw [hbig, hb1', Nat.div_one]⟩
      · left
        have hgt : 2 ≤ b.toInt.natAbs := by omega
        have : 2 ^ 31 / b.toInt.natAbs ≤ 2 ^ 31 / 2 := Nat.div_le_div_left hgt (by omega)
        rw [hbig]; omega
    · left
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hrm_lt : rmag.toNat < 2 ^ 31 := by
    rw [hrm, hua, hub]
    by_cases hbm : b.toInt.natAbs = 2 ^ 31
    · by_cases heq : a.toInt.natAbs = 2 ^ 31
      · rw [heq, hbm, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have := Nat.mod_lt a.toInt.natAbs (by omega : 0 < b.toInt.natAbs); omega
  have hq_eq : q.toInt = Int.tdiv a.toInt b.toInt := by
    simp only [q, Hiss.cast_u32_i32_eq]
    have htd_val : Int.tdiv a.toInt b.toInt =
        if (a < 0) != (b < 0) then -((ua.toNat / ub.toNat : Nat) : Int)
        else ((ua.toNat / ub.toNat : Nat) : Int) := by
      have ha_iff : (a < 0) ↔ a.toInt < 0 := Int32.lt_iff_toInt_lt
      have hb_iff : (b < 0) ↔ b.toInt < 0 := Int32.lt_iff_toInt_lt
      rw [hua, hub]
      cases hai : a.toInt <;> cases hbi : b.toInt <;>
        simp [Int.tdiv, ha_iff, hb_iff, hai, hbi] <;> omega
    by_cases hs : (a < 0) != (b < 0)
    · rw [ite_eq_left hs, htd_val, ite_eq_left hs, ← hqm]
      change (0 - qmag.toBitVec).toInt = _
      rw [BitVec.toInt_sub, show (0 : BitVec 32).toInt = 0 from rfl]
      rcases hq_range with hlt | ⟨_, hmax⟩
      · have hqi : qmag.toBitVec.toInt = (qmag.toNat : Int) := toInt_eq_toNat_of_lt32 hlt
        rw [hqi, Int.zero_sub]
        exact bmod32_eq (by omega) (by omega)
      · have hqi : qmag.toBitVec.toInt = -(2 ^ 31 : Int) := by
          rw [BitVec.toInt_eq_toNat_bmod, show qmag.toBitVec.toNat = 2 ^ 31 from hmax]
          exact bmod32_min
        rw [hqi, Int.zero_sub, hmax]; decide
    · rw [ite_eq_right hs, htd_val, ite_eq_right hs, ← hqm]
      have hlt : qmag.toNat < 2 ^ 31 := hq_range.resolve_right (fun p => hs p.1)
      exact toInt_eq_toNat_of_lt32 hlt
  have hr_eq : r.toInt = Int.tmod a.toInt b.toInt := by
    simp only [r, Hiss.cast_u32_i32_eq]
    have htm_val : Int.tmod a.toInt b.toInt =
        if a < 0 then -((ua.toNat % ub.toNat : Nat) : Int)
        else ((ua.toNat % ub.toNat : Nat) : Int) := by
      have ha_iff : (a < 0) ↔ a.toInt < 0 := Int32.lt_iff_toInt_lt
      rw [hua, hub]
      cases hai : a.toInt <;> cases hbi : b.toInt <;>
        simp [Int.tmod, ha_iff, hai] <;> omega
    by_cases ha : a < 0
    · rw [ite_eq_left ha, htm_val, ite_eq_left ha, ← hrm]
      change (0 - rmag.toBitVec).toInt = _
      rw [BitVec.toInt_sub, show (0 : BitVec 32).toInt = 0 from rfl]
      have hri : rmag.toBitVec.toInt = (rmag.toNat : Int) := toInt_eq_toNat_of_lt32 hrm_lt
      rw [hri, Int.zero_sub]
      exact bmod32_eq (by omega) (by omega)
    · rw [ite_eq_right ha, htm_val, ite_eq_right ha, ← hrm]
      exact toInt_eq_toNat_of_lt32 hrm_lt
  refine ⟨q, r, ?_, hq_eq, hr_eq, ?_, ?_⟩
  · unfold State.wasm_div_rem_i32_s
    by_cases ha : a < 0 <;> by_cases hb' : b < 0
    · have h1 : Hiss.div (0 - UInt32.ofBitVec a.toBitVec) (0 - UInt32.ofBitVec b.toBitVec) = .ok qmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i32_u32_eq] using hdiv
      have h2 : Hiss.emod (0 - UInt32.ofBitVec a.toBitVec) (0 - UInt32.ofBitVec b.toBitVec) = .ok rmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i32_u32_eq] using hrem
      simp only [ha, hb', ↓reduceIte, q, r, Hiss.cast_i32_u32_eq, Hiss.cast_u32_i32_eq,
        decide_true, bne_self_eq_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure,
        h1, h2]
    · have h1 : Hiss.div (0 - UInt32.ofBitVec a.toBitVec) (UInt32.ofBitVec b.toBitVec) = .ok qmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i32_u32_eq] using hdiv
      have h2 : Hiss.emod (0 - UInt32.ofBitVec a.toBitVec) (UInt32.ofBitVec b.toBitVec) = .ok rmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i32_u32_eq] using hrem
      have hb0 : 0 ≤ b := Int32.le_iff_toInt_le.mpr (by have : ¬ b.toInt < 0 := fun lt => hb' (Int32.lt_iff_toInt_lt.mpr (by simpa using lt)); change (0 : Int) ≤ b.toInt; omega)
      simp only [ha, hb', ↓reduceIte, q, r, Hiss.cast_i32_u32_eq, Hiss.cast_u32_i32_eq,
        decide_true, decide_false, Bool.bne_false, bind, Except.bind, pure, Except.pure, h1, h2]
    · have h1 : Hiss.div (UInt32.ofBitVec a.toBitVec) (0 - UInt32.ofBitVec b.toBitVec) = .ok qmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i32_u32_eq] using hdiv
      have h2 : Hiss.emod (UInt32.ofBitVec a.toBitVec) (0 - UInt32.ofBitVec b.toBitVec) = .ok rmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i32_u32_eq] using hrem
      simp only [ha, hb', ↓reduceIte, q, r, Hiss.cast_i32_u32_eq, Hiss.cast_u32_i32_eq,
        decide_true, decide_false, Bool.false_bne, bind, Except.bind, pure, Except.pure, h1, h2]
    · have h1 : Hiss.div (UInt32.ofBitVec a.toBitVec) (UInt32.ofBitVec b.toBitVec) = .ok qmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i32_u32_eq] using hdiv
      have h2 : Hiss.emod (UInt32.ofBitVec a.toBitVec) (UInt32.ofBitVec b.toBitVec) = .ok rmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i32_u32_eq] using hrem
      simp only [ha, hb', ↓reduceIte, q, r, Hiss.cast_i32_u32_eq, Hiss.cast_u32_i32_eq,
        decide_false, bne_self_eq_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure,
        h1, h2]
  · rw [hq_eq, hr_eq]
    exact (Int.tdiv_mul_add_tmod a.toInt b.toInt).symm
  · rw [hr_eq, Int.natAbs_tmod, ← hua, ← hub]
    exact Nat.mod_lt _ (by omega)

theorem wasm_div_rem_i64_s_spec (a b : Int64)
    (hb : b ≠ 0) (hmin : ¬ (a = Int64.minValue ∧ b = -1)) :
    ∃ q r, State.wasm_div_rem_i64_s a b = .ok (q, r) ∧
      q.toInt = Int.tdiv a.toInt b.toInt ∧
      r.toInt = Int.tmod a.toInt b.toInt ∧
      a.toInt = q.toInt * b.toInt + r.toInt ∧
      r.toInt.natAbs < b.toInt.natAbs := by
  let ua : UInt64 := if a < 0 then 0 - (Hiss.cast a : UInt64) else (Hiss.cast a : UInt64)
  let ub : UInt64 := if b < 0 then 0 - (Hiss.cast b : UInt64) else (Hiss.cast b : UInt64)
  have hua : ua.toNat = a.toInt.natAbs := uint64_abs_i64 a
  have hub : ub.toNat = b.toInt.natAbs := uint64_abs_i64 b
  have hub_nz : ub.toNat ≠ 0 := by
    rw [hub]; intro hz; exact hb (int64_ext_toInt (by change b.toInt = (0 : Int); omega))
  let qmag : UInt64 := UInt64.ofBitVec (BitVec.ofInt 64 (Int.tdiv (ua.toNat : Int) (ub.toNat : Int)))
  let rmag : UInt64 := UInt64.ofBitVec (BitVec.ofInt 64 (Int.emod (ua.toNat : Int) (ub.toNat : Int)))
  have hqm : qmag.toNat = ua.toNat / ub.toNat := by
    change (BitVec.ofInt 64 _).toNat = _
    have htd : Int.tdiv (ua.toNat : Int) (ub.toNat : Int) = ((ua.toNat / ub.toNat : Nat) : Int) := by
      cases hx : ua.toNat <;> cases hy : ub.toNat <;> simp [Int.tdiv]
    rw [htd, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ua.toBitVec.isLt)
  have hrm : rmag.toNat = ua.toNat % ub.toNat := by
    change (BitVec.ofInt 64 _).toNat = _
    have hem : Int.emod (ua.toNat : Int) (ub.toNat : Int) = ((ua.toNat % ub.toNat : Nat) : Int) := by
      change (ua.toNat : Int) % (ub.toNat : Int) = _
      exact (Int.natCast_emod ua.toNat ub.toNat).symm
    rw [hem, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ua.toBitVec.isLt)
  have hdiv : Hiss.div ua ub = .ok qmag := by
    simp [Hiss.div, hub_nz]; rfl
  have hrem : Hiss.emod ua ub = .ok rmag := by
    simp [Hiss.emod, hub_nz]; rfl
  let q : Int64 := if (a < 0) != (b < 0) then (Hiss.cast (0 - qmag) : Int64) else (Hiss.cast qmag : Int64)
  let r : Int64 := if a < 0 then (Hiss.cast (0 - rmag) : Int64) else (Hiss.cast rmag : Int64)
  have ha1 := a.le_toInt; have ha2 := a.toInt_lt
  have hb1 := b.le_toInt; have hb2 := b.toInt_lt
  have hno : ¬ (a.toInt = -(2 ^ 63 : Int) ∧ b.toInt = -1) := by
    rintro ⟨ha', hb'⟩; exact hmin ⟨int64_ext_toInt ha', int64_ext_toInt hb'⟩
  have hq_range : qmag.toNat < 2 ^ 63 ∨ ((a < 0) != (b < 0) ∧ qmag.toNat = 2 ^ 63) := by
    rw [hqm, hua, hub]
    by_cases hbig : a.toInt.natAbs = 2 ^ 63
    · by_cases hb1' : b.toInt.natAbs = 1
      · right
        have ha_neg : a < 0 := Int64.lt_iff_toInt_lt.mpr (by change a.toInt < 0; omega)
        have hb_pos : ¬ (b < 0) := fun hlt => by have : b.toInt < 0 := Int64.lt_iff_toInt_lt.mp hlt; omega
        exact ⟨by simp [ha_neg, hb_pos], by rw [hbig, hb1', Nat.div_one]⟩
      · left
        have hgt : 2 ≤ b.toInt.natAbs := by omega
        have : 2 ^ 63 / b.toInt.natAbs ≤ 2 ^ 63 / 2 := Nat.div_le_div_left hgt (by omega)
        rw [hbig]; omega
    · left
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hrm_lt : rmag.toNat < 2 ^ 63 := by
    rw [hrm, hua, hub]
    by_cases hbm : b.toInt.natAbs = 2 ^ 63
    · by_cases heq : a.toInt.natAbs = 2 ^ 63
      · rw [heq, hbm, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have := Nat.mod_lt a.toInt.natAbs (by omega : 0 < b.toInt.natAbs); omega
  have hq_eq : q.toInt = Int.tdiv a.toInt b.toInt := by
    simp only [q, Hiss.cast_u64_i64_eq]
    have htd_val : Int.tdiv a.toInt b.toInt =
        if (a < 0) != (b < 0) then -((ua.toNat / ub.toNat : Nat) : Int)
        else ((ua.toNat / ub.toNat : Nat) : Int) := by
      have ha_iff : (a < 0) ↔ a.toInt < 0 := Int64.lt_iff_toInt_lt
      have hb_iff : (b < 0) ↔ b.toInt < 0 := Int64.lt_iff_toInt_lt
      rw [hua, hub]
      cases hai : a.toInt <;> cases hbi : b.toInt <;>
        simp [Int.tdiv, ha_iff, hb_iff, hai, hbi] <;> omega
    by_cases hs : (a < 0) != (b < 0)
    · rw [ite_eq_left hs, htd_val, ite_eq_left hs, ← hqm]
      change (0 - qmag.toBitVec).toInt = _
      rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl]
      rcases hq_range with hlt | ⟨_, hmax⟩
      · have hqi : qmag.toBitVec.toInt = (qmag.toNat : Int) := toInt_eq_toNat_of_lt64 hlt
        rw [hqi, Int.zero_sub]
        exact bmod64_eq (by omega) (by omega)
      · have hqi : qmag.toBitVec.toInt = -(2 ^ 63 : Int) := by
          rw [BitVec.toInt_eq_toNat_bmod, show qmag.toBitVec.toNat = 2 ^ 63 from hmax]
          exact bmod64_min
        rw [hqi, Int.zero_sub, hmax]; decide
    · rw [ite_eq_right hs, htd_val, ite_eq_right hs, ← hqm]
      have hlt : qmag.toNat < 2 ^ 63 := hq_range.resolve_right (fun p => hs p.1)
      exact toInt_eq_toNat_of_lt64 hlt
  have hr_eq : r.toInt = Int.tmod a.toInt b.toInt := by
    simp only [r, Hiss.cast_u64_i64_eq]
    have htm_val : Int.tmod a.toInt b.toInt =
        if a < 0 then -((ua.toNat % ub.toNat : Nat) : Int)
        else ((ua.toNat % ub.toNat : Nat) : Int) := by
      have ha_iff : (a < 0) ↔ a.toInt < 0 := Int64.lt_iff_toInt_lt
      rw [hua, hub]
      cases hai : a.toInt <;> cases hbi : b.toInt <;>
        simp [Int.tmod, ha_iff, hai] <;> omega
    by_cases ha : a < 0
    · rw [ite_eq_left ha, htm_val, ite_eq_left ha, ← hrm]
      change (0 - rmag.toBitVec).toInt = _
      rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl]
      have hri : rmag.toBitVec.toInt = (rmag.toNat : Int) := toInt_eq_toNat_of_lt64 hrm_lt
      rw [hri, Int.zero_sub]
      exact bmod64_eq (by omega) (by omega)
    · rw [ite_eq_right ha, htm_val, ite_eq_right ha, ← hrm]
      exact toInt_eq_toNat_of_lt64 hrm_lt
  refine ⟨q, r, ?_, hq_eq, hr_eq, ?_, ?_⟩
  · unfold State.wasm_div_rem_i64_s
    by_cases ha : a < 0 <;> by_cases hb' : b < 0
    · have h1 : Hiss.div (0 - UInt64.ofBitVec a.toBitVec) (0 - UInt64.ofBitVec b.toBitVec) = .ok qmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i64_u64_eq] using hdiv
      have h2 : Hiss.emod (0 - UInt64.ofBitVec a.toBitVec) (0 - UInt64.ofBitVec b.toBitVec) = .ok rmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i64_u64_eq] using hrem
      simp only [ha, hb', ↓reduceIte, q, r, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq,
        decide_true, bne_self_eq_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure,
        h1, h2]
    · have h1 : Hiss.div (0 - UInt64.ofBitVec a.toBitVec) (UInt64.ofBitVec b.toBitVec) = .ok qmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i64_u64_eq] using hdiv
      have h2 : Hiss.emod (0 - UInt64.ofBitVec a.toBitVec) (UInt64.ofBitVec b.toBitVec) = .ok rmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i64_u64_eq] using hrem
      have hb0 : 0 ≤ b := Int64.le_iff_toInt_le.mpr (by have : ¬ b.toInt < 0 := fun lt => hb' (Int64.lt_iff_toInt_lt.mpr (by simpa using lt)); change (0 : Int) ≤ b.toInt; omega)
      simp only [ha, hb', ↓reduceIte, q, r, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq,
        decide_true, decide_false, Bool.bne_false, bind, Except.bind, pure, Except.pure, h1, h2]
    · have h1 : Hiss.div (UInt64.ofBitVec a.toBitVec) (0 - UInt64.ofBitVec b.toBitVec) = .ok qmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i64_u64_eq] using hdiv
      have h2 : Hiss.emod (UInt64.ofBitVec a.toBitVec) (0 - UInt64.ofBitVec b.toBitVec) = .ok rmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i64_u64_eq] using hrem
      simp only [ha, hb', ↓reduceIte, q, r, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq,
        decide_true, decide_false, Bool.false_bne, bind, Except.bind, pure, Except.pure, h1, h2]
    · have h1 : Hiss.div (UInt64.ofBitVec a.toBitVec) (UInt64.ofBitVec b.toBitVec) = .ok qmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i64_u64_eq] using hdiv
      have h2 : Hiss.emod (UInt64.ofBitVec a.toBitVec) (UInt64.ofBitVec b.toBitVec) = .ok rmag := by
        simpa [ua, ub, ha, hb', Hiss.cast_i64_u64_eq] using hrem
      simp only [ha, hb', ↓reduceIte, q, r, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq,
        decide_false, bne_self_eq_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure,
        h1, h2]
  · rw [hq_eq, hr_eq]
    exact (Int.tdiv_mul_add_tmod a.toInt b.toInt).symm
  · rw [hr_eq, Int.natAbs_tmod, ← hua, ← hub]
    exact Nat.mod_lt _ (by omega)

-- Trap classification and fuel accounting

theorem trunc_status_to_trap_spec (rc : Int32) :
    State.trunc_status_to_trap rc =
      if rc = 1 then .InvalidConversionToInteger else .IntegerOverflow := by
  unfold State.trunc_status_to_trap
  by_cases h : rc = 1 <;> simp [Id.run, pure, h]

theorem charge_fuel_disabled (fuel : UInt64) (cost : UInt8) :
    State.charge_fuel fuel cost false = (true, fuel) := by
  simp [State.charge_fuel, Id.run, pure]

theorem charge_fuel_sufficient (fuel : UInt64) (cost : UInt8)
    (h : cost.toNat ≤ fuel.toNat) :
    State.charge_fuel fuel cost true = (true, fuel - UInt64.ofNat cost.toNat) := by
  unfold State.charge_fuel
  simp only [Id.run, pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hc : (Hiss.cast cost : UInt64).toNat = cost.toNat := cast_u8_u64_toNat cost
  have hof : (UInt64.ofNat cost.toNat).toNat = cost.toNat := by
    have hlt : cost.toNat < 256 := cost.toBitVec.isLt
    change cost.toNat % 2 ^ 64 = cost.toNat; omega
  have heq : (Hiss.cast cost : UInt64) = UInt64.ofNat cost.toNat :=
    uint64_ext_toNat (hc.trans hof.symm)
  have hnl : ¬ (fuel < UInt64.ofNat cost.toNat) := by
    rw [UInt64.lt_iff_toNat_lt, hof]; omega
  rw [heq, ite_eq_right hnl]

theorem charge_fuel_insufficient (fuel : UInt64) (cost : UInt8)
    (h : fuel.toNat < cost.toNat) :
    State.charge_fuel fuel cost true = (false, fuel) := by
  unfold State.charge_fuel
  simp only [Id.run, pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hc : (Hiss.cast cost : UInt64).toNat = cost.toNat := cast_u8_u64_toNat cost
  have hlt : fuel < (Hiss.cast cost : UInt64) := by
    rw [UInt64.lt_iff_toNat_lt, hc]; exact h
  rw [ite_eq_left hlt]

-- Linker reference qualifier remapping

private theorem remap_bv (rq type_base : UInt32) :
    (Linker.remap_ref_qual rq type_base).toBitVec =
      if (rq.toBitVec &&& 0x40000000) != 0 then
        (rq.toBitVec &&& ~~~0x1FFFFFFF) ||| (((rq.toBitVec &&& 0x1FFFFFFF) + type_base.toBitVec) &&& 0x1FFFFFFF)
      else rq.toBitVec := by
  unfold Linker.remap_ref_qual Linker.REFQ_CONCRETE Linker.REFQ_IDX_MASK
  simp only [Id.run, pure]
  by_cases h : (rq &&& 0x40000000 != 0) = true
  · have hb : (rq.toBitVec &&& 0x40000000 != 0) = true := by
      simpa [UInt32.toBitVec_and, bne_iff_ne] using (bne_iff_ne.mp h) |> fun hn e => hn (uint32_ext_toBitVec e)
    rw [ite_eq_left h, ite_eq_left hb]
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not,
      UInt32.toBitVec_add, UInt32.toBitVec_ofNat]; rfl
  · have hb : ¬ (rq.toBitVec &&& 0x40000000 != 0) = true := by
      intro ht; apply h
      have hn : rq.toBitVec &&& 0x40000000 ≠ 0 := bne_iff_ne.mp ht
      exact bne_iff_ne.mpr (fun e => hn (congrArg UInt32.toBitVec e))
    rw [ite_eq_right h, ite_eq_right hb]

theorem remap_ref_qual_abstract_id (rq type_base : UInt32)
    (h : rq &&& Linker.REFQ_CONCRETE = 0) :
    Linker.remap_ref_qual rq type_base = rq := by
  unfold Linker.remap_ref_qual
  simp [Id.run, pure, h]

theorem remap_ref_qual_zero_base (rq : UInt32) :
    Linker.remap_ref_qual rq 0 = rq := by
  apply uint32_ext_toBitVec
  rw [remap_bv]
  by_cases h : (rq.toBitVec &&& 0x40000000 != 0) = true
  · rw [ite_eq_left h]; bv_decide
  · rw [ite_eq_right h]

theorem remap_ref_qual_preserves_flags (rq type_base : UInt32) :
    (Linker.remap_ref_qual rq type_base) &&& (~~~Linker.REFQ_IDX_MASK) =
      rq &&& (~~~Linker.REFQ_IDX_MASK) := by
  apply uint32_ext_toBitVec
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, Linker.REFQ_IDX_MASK, remap_bv]
  by_cases h : (rq.toBitVec &&& 0x40000000 != 0) = true
  · rw [ite_eq_left h]; bv_decide
  · rw [ite_eq_right h]

theorem remap_ref_qual_shifts_concrete_idx (rq type_base : UInt32)
    (h : rq &&& Linker.REFQ_CONCRETE ≠ 0) :
    (Linker.remap_ref_qual rq type_base) &&& Linker.REFQ_IDX_MASK =
      ((rq &&& Linker.REFQ_IDX_MASK) + type_base) &&& Linker.REFQ_IDX_MASK := by
  apply uint32_ext_toBitVec
  have hb : (rq.toBitVec &&& 0x40000000 != 0) = true :=
    bne_iff_ne.mpr (fun e => h (uint32_ext_toBitVec e))
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_add, Linker.REFQ_IDX_MASK, remap_bv,
    ite_eq_left hb]
  bv_decide

-- FNV-1a export and host-route hash invariants

theorem hash_export_name_empty :
    Module.hash_export_name #[] = 0x811C9DC5 := by
  decide

theorem hash_host_route_domain_sep :
    Host.hash_host_route #[97, 98] #[99] ≠ Host.hash_host_route #[97] #[98, 99] := by
  decide

-- WASI Preview 1 fail-closed capability invariants

theorem wasi_fd_close_spec (fd : Int32) :
    Wasi.wasi_fd_close fd =
      if 0 ≤ fd ∧ fd ≤ 2 then Wasi.WASI_ERRNO_SUCCESS else Wasi.WASI_ERRNO_BADF := by
  unfold Wasi.wasi_fd_close
  by_cases h1 : 0 ≤ fd <;> by_cases h2 : fd ≤ 2 <;> simp [Id.run, pure, h1, h2]

theorem wasi_fd_seek_spec (fd : Int32) (off : Int64) (whence ptr : Int32) :
    Wasi.wasi_fd_seek fd off whence ptr =
      if 0 ≤ fd ∧ fd ≤ 2 then Wasi.WASI_ERRNO_SPIPE else Wasi.WASI_ERRNO_BADF := by
  unfold Wasi.wasi_fd_seek
  by_cases h1 : 0 ≤ fd <;> by_cases h2 : fd ≤ 2 <;> simp [Id.run, pure, h1, h2]

theorem wasi_poll_oneoff_nosys (a b c d : Int32) :
    Wasi.wasi_poll_oneoff a b c d = Wasi.WASI_ERRNO_NOSYS := rfl

theorem wasi_sock_recv_nosys (a b c d e f : Int32) :
    Wasi.wasi_sock_recv a b c d e f = Wasi.WASI_ERRNO_NOSYS := rfl

theorem wasi_sock_send_nosys (a b c d e : Int32) :
    Wasi.wasi_sock_send a b c d e = Wasi.WASI_ERRNO_NOSYS := rfl

theorem wasi_sock_shutdown_nosys (fd how : Int32) :
    Wasi.wasi_sock_shutdown fd how = Wasi.WASI_ERRNO_NOSYS := rfl

end GoslingProofs.WasmRuntimeProps
