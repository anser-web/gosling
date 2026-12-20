-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Leb128

/-!
Universal roundtrip and byte-length proofs for `wasm/leb128.goose` encoders
and decoders (`u32`, `u64`, `i32`, `i64`), unlocked by `hiss v0.4.0` generic
appendable buffer lowering.
-/

namespace GoslingProofs.Leb128RoundtripProps

open GoslingProofs.Gen.Leb128
open GoslingProofs.BitLemmas

private def encU64Steps (v : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 =>
    let b := (Hiss.cast (v &&& 0x7F) : UInt8)
    let v' := Hiss.shr v 7
    if v' != 0 then (b ||| 0x80) :: encU64Steps v' k else [b]

private def encI64Steps (v : Int64) : Nat → List UInt8
  | 0 => []
  | k + 1 =>
    let b := (Hiss.cast (v &&& 0x7F) : UInt8)
    let v' := Hiss.shr v 7
    let sign := (b &&& 0x40) != 0
    if ((v' == 0) && (!sign)) || ((v' == (-1)) && sign) then [b]
    else (b ||| 0x80) :: encI64Steps v' k

private theorem encU64Steps_succ (v : UInt64) (k : Nat) :
    encU64Steps v (k + 1) =
      if (Hiss.shr v 7 != 0) = true then
        ((Hiss.cast (v &&& 0x7F) : UInt8) ||| 0x80) :: encU64Steps (Hiss.shr v 7) k
      else [Hiss.cast (v &&& 0x7F)] := rfl

private theorem encI64Steps_succ (v : Int64) (k : Nat) :
    encI64Steps v (k + 1) =
      if (((Hiss.shr v 7 == 0) && (!((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40 != 0))) ||
          ((Hiss.shr v 7 == (-1)) && ((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40 != 0))) = true then
        [Hiss.cast (v &&& 0x7F)]
      else ((Hiss.cast (v &&& 0x7F) : UInt8) ||| 0x80) :: encI64Steps (Hiss.shr v 7) k := rfl

-- Bit-level helpers

private theorem u64_shr7_toNat (v : UInt64) : (Hiss.shr v 7).toNat = v.toNat / 128 := by
  have hbv := shr_u64_nat_bv v 7
  have hnat : (Hiss.shr v 7).toNat = (Hiss.shr v 7).toBitVec.toNat := rfl
  rw [hnat, hbv, show 7 % 64 = 7 by decide, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem u64_shl_toNat (val : UInt64) (s : Nat) (hs : s < 64)
    (hprod : val.toNat * 2 ^ s < 2 ^ 64) :
    (Hiss.shl val (UInt32.ofNat s)).toNat = val.toNat * 2 ^ s := by
  have hbv : (Hiss.shl val (UInt32.ofNat s)).toBitVec = val.toBitVec <<< s := by
    change (Hiss.shl val (UInt32.ofNat s).toNat).toBitVec = val.toBitVec <<< s
    rw [shl_u64_nat_bv]
    have hsm : (UInt32.ofNat s).toNat % 64 = s := by
      change (s % 2 ^ 32) % 64 = s; omega
    rw [hsm]
  have hnat : (Hiss.shl val (UInt32.ofNat s)).toNat =
      (Hiss.shl val (UInt32.ofNat s)).toBitVec.toNat := rfl
  rw [hnat, hbv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by change val.toNat * 2 ^ s < 2 ^ 64; exact hprod)

private theorem u64_and7f_toNat (v : UInt64) : (v &&& 0x7F).toNat = v.toNat % 128 := by
  change (v.toBitVec &&& (0x7F : BitVec 64)).toNat = v.toNat % 128
  rw [BitVec.toNat_and, show (0x7F : BitVec 64).toNat = 127 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 7

private theorem cast_u64_u8_and7f (v : UInt64) :
    (Hiss.cast (v &&& 0x7F) : UInt8).toNat = v.toNat % 128 := by
  have h : (Hiss.cast (v &&& 0x7F) : UInt8) = (v &&& 0x7F).toUInt8 := Hiss.cast_u64_u8_eq _
  rw [h]
  change (v &&& 0x7F).toNat % 256 = v.toNat % 128
  rw [u64_and7f_toNat]
  omega

private theorem cast_u8_u64_toNat (b : UInt8) : (Hiss.cast b : UInt64).toNat = b.toNat := by
  have h : (Hiss.cast b : UInt64) = b.toUInt64 := Hiss.cast_u8_u64_eq b
  rw [h, UInt8.toNat_toUInt64]

private theorem u8_or80_and80_ne_zero (b : UInt8) : (((b ||| 0x80) &&& 0x80) != 0) = true := by
  have h : ((b.toBitVec ||| 0x80) &&& 0x80) ≠ (0 : BitVec 8) := by bv_decide
  apply bne_iff_ne.mpr
  intro heq
  exact h (congrArg UInt8.toBitVec heq)

private theorem u8_or80_and7f (b : UInt8) : (b ||| 0x80) &&& 0x7F = b &&& 0x7F := by
  apply UInt8.toBitVec_inj.mp
  change (b.toBitVec ||| 0x80) &&& 0x7F = b.toBitVec &&& 0x7F
  bv_decide

private theorem u8_lt128_and80 (b : UInt8) (h : b.toNat < 128) : b &&& 0x80 = 0 := by
  apply UInt8.toBitVec_inj.mp
  have hlt : b.toBitVec < (128 : BitVec 8) := BitVec.lt_def.mpr h
  change b.toBitVec &&& 0x80 = 0
  bv_decide

private theorem u8_lt128_and7f (b : UInt8) (h : b.toNat < 128) : b &&& 0x7F = b := by
  apply UInt8.toBitVec_inj.mp
  have hlt : b.toBitVec < (128 : BitVec 8) := BitVec.lt_def.mpr h
  change b.toBitVec &&& 0x7F = b.toBitVec
  bv_decide

private theorem u64_or_shl_disjoint (acc val : UInt64) (s : Nat)
    (hacc : acc.toNat < 2 ^ s) (hs : s < 64) (hprod : acc.toNat + val.toNat * 2 ^ s < 2 ^ 64) :
    (acc ||| Hiss.shl val (UInt32.ofNat s)).toNat = acc.toNat + val.toNat * 2 ^ s := by
  have hshl := u64_shl_toNat val s hs (by omega)
  have hdisj : acc.toBitVec &&& (Hiss.shl val (UInt32.ofNat s)).toBitVec = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (Hiss.shl val (UInt32.ofNat s)).toBitVec.toNat =
      val.toNat * 2 ^ s from hshl, show val.toNat * 2 ^ s = val.toNat <<< s from
      (Nat.shiftLeft_eq _ _).symm]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, show (0 : BitVec 64).toNat = 0 from rfl,
      Nat.zero_testBit]
    by_cases hi : i < s
    · have hfalse : decide (s ≤ i) = false := decide_eq_false (by omega)
      rw [hfalse]; simp
    · have hle : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [show acc.toBitVec.toNat = acc.toNat from rfl,
        Nat.testBit_lt_two_pow (by omega : acc.toNat < 2 ^ i)]
      simp
  have hor_eq_add : acc.toBitVec ||| (Hiss.shl val (UInt32.ofNat s)).toBitVec =
      acc.toBitVec + (Hiss.shl val (UInt32.ofNat s)).toBitVec := by
    bv_decide
  have hnat : (acc ||| Hiss.shl val (UInt32.ofNat s)).toNat =
      (acc.toBitVec ||| (Hiss.shl val (UInt32.ofNat s)).toBitVec).toNat := rfl
  rw [hnat, hor_eq_add, BitVec.toNat_add,
    show acc.toBitVec.toNat = acc.toNat from rfl,
    show (Hiss.shl val (UInt32.ofNat s)).toBitVec.toNat = val.toNat * 2 ^ s from hshl,
    Nat.mod_eq_of_lt hprod]

private theorem i64_shr7_toInt (v : Int64) : (Hiss.shr v 7).toInt = v.toInt / 128 := by
  have hf : ∀ z : Int, Int.fdiv z 128 = z / 128 := by
    intro z
    cases z with
    | ofNat m =>
      cases m with
      | zero => decide
      | succ m' => rfl
    | negSucc m =>
      change Int.negSucc (m / 128) = Int.negSucc m / 128
      rfl
  have hbv : (Hiss.shr v 7).toBitVec = BitVec.ofInt 64 (v.toInt / 128) := by
    change BitVec.ofInt 64 (Int.fdiv v.toInt ((2 ^ ((7 : Int).emod (64 : Nat)).toNat : Nat) : Int)) = _
    have he : ((7 : Int).emod (64 : Nat)).toNat = 7 := by decide
    rw [he, show ((2 ^ 7 : Nat) : Int) = 128 by decide, hf]
  have hlo : -(2 ^ 63 : Int) ≤ v.toInt := by
    change -(2 ^ 63 : Int) ≤ v.toBitVec.toInt; rw [BitVec.toInt]; have := v.toBitVec.isLt; split <;> omega
  have hhi : v.toInt < (2 ^ 63 : Int) := by
    change v.toBitVec.toInt < (2 ^ 63 : Int); rw [BitVec.toInt]; have := v.toBitVec.isLt; split <;> omega
  change (Hiss.shr v 7).toBitVec.toInt = v.toInt / 128
  rw [hbv, BitVec.toInt_ofInt_eq_self (by decide)
    (by change -(2 ^ 63 : Int) ≤ _; omega)
    (by change _ < (2 ^ 63 : Int); omega)]

private theorem i64_and7f_toNat (v : Int64) :
    (Hiss.cast (v &&& 0x7F) : UInt8).toNat = (v.toInt % 128).toNat := by
  have hbv : (Hiss.cast (v &&& 0x7F) : UInt8).toBitVec =
      (v.toBitVec &&& (0x7F : BitVec 64)).setWidth 8 := by
    change BitVec.ofInt 8 (v &&& 0x7F).toInt = _
    apply BitVec.eq_of_toNat_eq
    have hlt := v.toBitVec.isLt
    have ha : (v &&& 0x7F).toBitVec.toNat = v.toBitVec.toNat % 128 := by
      change (v.toBitVec &&& (0x7F : BitVec 64)).toNat = _
      rw [BitVec.toNat_and, show (0x7F : BitVec 64).toNat = 127 by decide]
      exact Nat.and_two_pow_sub_one_eq_mod v.toBitVec.toNat 7
    have hi : (v &&& 0x7F).toInt = ((v &&& 0x7F).toBitVec.toNat : Int) := by
      change (v &&& 0x7F).toBitVec.toInt = _
      rw [BitVec.toInt]; split <;> omega
    rw [hi, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rfl
  change (Hiss.cast (v &&& 0x7F) : UInt8).toBitVec.toNat = _
  rw [hbv, BitVec.toNat_setWidth, BitVec.toNat_and, show (0x7F : BitVec 64).toNat = 127 by decide,
    show (127 : Nat) = 2 ^ 7 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hlt := v.toBitVec.isLt
  have hrew : (v.toBitVec.toNat % 2 ^ 7) % 2 ^ 8 = v.toBitVec.toNat % 128 := by omega
  rw [hrew, show v.toInt = v.toBitVec.toInt from rfl, BitVec.toInt]
  split <;> omega

-- Encoder loop specifications and length bounds

private theorem encU64Steps_len_pos (v : UInt64) {rem : Nat} (h : 0 < rem) :
    0 < (encU64Steps v rem).length := by
  cases rem with
  | zero => omega
  | succ k => rw [encU64Steps_succ]; split <;> simp

private theorem encU64Steps_len_le (v : UInt64) (rem : Nat) :
    (encU64Steps v rem).length ≤ rem := by
  induction rem generalizing v with
  | zero => simp [encU64Steps]
  | succ k ih =>
    rw [encU64Steps_succ]
    split
    · simp only [List.length_cons]
      have hih := ih (Hiss.shr v 7)
      omega
    · simp

private theorem encU64Steps_len_of_lt (v : UInt64) (rem m : Nat)
    (h : v.toNat < 2 ^ (7 * m)) (hm : 1 ≤ m) (hmk : m ≤ rem) :
    (encU64Steps v rem).length ≤ m := by
  induction m generalizing v rem with
  | zero => omega
  | succ m' ih =>
    cases rem with
    | zero => omega
    | succ k =>
      rw [encU64Steps_succ]
      split
      · rename_i hne
        simp only [List.length_cons]
        cases m' with
        | zero =>
          have hv : (Hiss.shr v 7).toNat = 0 := by
            rw [u64_shr7_toNat]
            have : 2 ^ (7 * 1) = 128 := by decide
            omega
          have h0 : Hiss.shr v 7 = 0 :=
            UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hv)
          simp [h0] at hne
        | succ m'' =>
          have hih : (encU64Steps (Hiss.shr v 7) k).length ≤ m'' + 1 := by
            apply ih (Hiss.shr v 7) k _ (by omega) (by omega)
            rw [u64_shr7_toNat]
            have hp : 2 ^ (7 * (m'' + 1 + 1)) = 128 * 2 ^ (7 * (m'' + 1)) := by
              rw [show 7 * (m'' + 1 + 1) = 7 + 7 * (m'' + 1) by omega, Nat.pow_add]
            omega
          omega
      · simp

private theorem encI64Steps_len_pos (v : Int64) {rem : Nat} (h : 0 < rem) :
    0 < (encI64Steps v rem).length := by
  cases rem with
  | zero => omega
  | succ k => rw [encI64Steps_succ]; split <;> simp

private theorem encI64Steps_len_le (v : Int64) (rem : Nat) :
    (encI64Steps v rem).length ≤ rem := by
  induction rem generalizing v with
  | zero => simp [encI64Steps]
  | succ k ih =>
    rw [encI64Steps_succ]
    split
    · simp
    · simp only [List.length_cons]
      have hih := ih (Hiss.shr v 7)
      omega

private theorem forIn_range_id {β : Type} (n : Nat) (init : β)
    (f : Nat → β → Id (ForInStep β)) :
    forIn [:n] init f = forIn (List.range' 0 n) init f := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [:n]) (init := init) (f := f)
  simp [Std.Legacy.Range.size] at h ⊢

private theorem encU64Loop_eq (rem start : Nat) (out : Array UInt8) (v : UInt64) :
    (forIn (m := Id) (List.range' start rem) (out, v) (fun _ __s =>
      if (Hiss.shr __s.2 7 != 0) = true then
        pure (ForInStep.yield (__s.1.push ((Hiss.cast (__s.2 &&& 127) : UInt8) ||| 128), Hiss.shr __s.2 7))
      else
        pure (ForInStep.done (__s.1.push (Hiss.cast (__s.2 &&& 127) : UInt8), Hiss.shr __s.2 7)))).1
    = out ++ (encU64Steps v rem).toArray := by
  induction rem generalizing start out v with
  | zero => simp [List.range', encU64Steps, pure]
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    dsimp only [Bind.bind, Pure.pure]
    rw [encU64Steps_succ]
    by_cases hv : (Hiss.shr v 7 != 0) = true
    · rw [ite_eq_left hv, ite_eq_left hv]
      have hih := ih (start + 1) (out.push ((Hiss.cast (v &&& 127) : UInt8) ||| 128)) (Hiss.shr v 7)
      change (forIn (m := Id) (List.range' (start + 1) k)
          (out.push ((Hiss.cast (v &&& 127) : UInt8) ||| 128), Hiss.shr v 7) _).1 = _
      dsimp only [Pure.pure] at hih
      rw [hih, List.toArray_cons, Array.push_eq_append, Array.append_assoc]
    · rw [ite_eq_right hv, ite_eq_right hv]
      change out.push (Hiss.cast (v &&& 127) : UInt8) = out ++ ([Hiss.cast (v &&& 127)] : List UInt8).toArray
      rw [Array.push_eq_append]

private theorem encode_u64_leb_eq (val : UInt64) (out : Array UInt8) :
    encode_u64_leb val out = out ++ (encU64Steps val 10).toArray := by
  unfold encode_u64_leb
  change (forIn (m := Id) [:Hiss.rangeCount 0 10] (out, val) (fun _ __s =>
    if (Hiss.shr __s.2 7 != 0) = true then
      pure (ForInStep.yield (__s.1.push ((Hiss.cast (__s.2 &&& 127) : UInt8) ||| 128), Hiss.shr __s.2 7))
    else
      pure (ForInStep.done (__s.1.push (Hiss.cast (__s.2 &&& 127) : UInt8), Hiss.shr __s.2 7)))).1 = _
  rw [show Hiss.rangeCount 0 10 = 10 by decide, forIn_range_id]
  exact encU64Loop_eq 10 0 out val

theorem encode_u64_leb_len_bounds (val : UInt64) (out : Array UInt8) :
    out.size + 1 ≤ (encode_u64_leb val out).size ∧
    (encode_u64_leb val out).size ≤ out.size + 10 := by
  have h1 := encU64Steps_len_pos val (by omega : 0 < 10)
  have h2 := encU64Steps_len_le val 10
  rw [encode_u64_leb_eq, Array.size_append, show (encU64Steps val 10).toArray.size =
    (encU64Steps val 10).length from List.size_toArray]
  exact ⟨Nat.add_le_add_left h1 out.size, Nat.add_le_add_left h2 out.size⟩

theorem encode_u32_leb_len_bounds (val : UInt32) (out : Array UInt8) :
    out.size + 1 ≤ (encode_u32_leb val out).size ∧
    (encode_u32_leb val out).size ≤ out.size + 5 := by
  unfold encode_u32_leb
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have h1 := encU64Steps_len_pos (Hiss.cast val : UInt64) (by omega : 0 < 10)
  have hv : (Hiss.cast val : UInt64).toNat < 2 ^ 35 := by
    have : val.toNat < 2 ^ 32 := val.toBitVec.isLt
    change val.toNat % 2 ^ 64 < 2 ^ 35; omega
  have h2 := encU64Steps_len_of_lt (Hiss.cast val : UInt64) 10 5 hv (by omega) (by omega)
  rw [encode_u64_leb_eq, Array.size_append, show (encU64Steps (Hiss.cast val : UInt64) 10).toArray.size =
    (encU64Steps (Hiss.cast val : UInt64) 10).length from List.size_toArray]
  exact ⟨Nat.add_le_add_left h1 out.size, Nat.add_le_add_left h2 out.size⟩

private theorem encI64Loop_eq (rem start : Nat) (out : Array UInt8) (v : Int64) :
    (forIn (m := Id) (List.range' start rem) (out, v) (fun _ __s =>
      if (((Hiss.shr __s.2 7 == 0) && (!((Hiss.cast (__s.2 &&& 127) : UInt8) &&& 64 != 0))) ||
          ((Hiss.shr __s.2 7 == (-1)) && ((Hiss.cast (__s.2 &&& 127) : UInt8) &&& 64 != 0))) = true then
        pure (ForInStep.done (__s.1.push (Hiss.cast (__s.2 &&& 127) : UInt8), Hiss.shr __s.2 7))
      else
        pure (ForInStep.yield (__s.1.push ((Hiss.cast (__s.2 &&& 127) : UInt8) ||| 128), Hiss.shr __s.2 7)))).1
    = out ++ (encI64Steps v rem).toArray := by
  induction rem generalizing start out v with
  | zero => simp [List.range', encI64Steps, pure]
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    dsimp only [Bind.bind, Pure.pure]
    rw [encI64Steps_succ]
    by_cases hstop : ((((Hiss.shr v 7 == 0) && (!((Hiss.cast (v &&& 127) : UInt8) &&& 64 != 0))) ||
        ((Hiss.shr v 7 == (-1)) && ((Hiss.cast (v &&& 127) : UInt8) &&& 64 != 0))) = true)
    · rw [ite_eq_left hstop, ite_eq_left hstop]
      change out.push (Hiss.cast (v &&& 127) : UInt8) = out ++ ([Hiss.cast (v &&& 127)] : List UInt8).toArray
      rw [Array.push_eq_append]
    · rw [ite_eq_right hstop, ite_eq_right hstop]
      have hih := ih (start + 1) (out.push ((Hiss.cast (v &&& 127) : UInt8) ||| 128)) (Hiss.shr v 7)
      change (forIn (m := Id) (List.range' (start + 1) k)
          (out.push ((Hiss.cast (v &&& 127) : UInt8) ||| 128), Hiss.shr v 7) _).1 = _
      dsimp only [Pure.pure] at hih
      rw [hih, List.toArray_cons, Array.push_eq_append, Array.append_assoc]

private theorem encode_i64_leb_eq (val : Int64) (out : Array UInt8) :
    encode_i64_leb val out = out ++ (encI64Steps val 10).toArray := by
  unfold encode_i64_leb
  change (forIn (m := Id) [:Hiss.rangeCount 0 10] (out, val) (fun _ __s =>
    if (((Hiss.shr __s.2 7 == 0) && (!((Hiss.cast (__s.2 &&& 127) : UInt8) &&& 64 != 0))) ||
        ((Hiss.shr __s.2 7 == (-1)) && ((Hiss.cast (__s.2 &&& 127) : UInt8) &&& 64 != 0))) = true then
      pure (ForInStep.done (__s.1.push (Hiss.cast (__s.2 &&& 127) : UInt8), Hiss.shr __s.2 7))
    else
      pure (ForInStep.yield (__s.1.push ((Hiss.cast (__s.2 &&& 127) : UInt8) ||| 128), Hiss.shr __s.2 7)))).1 = _
  rw [show Hiss.rangeCount 0 10 = 10 by decide, forIn_range_id]
  exact encI64Loop_eq 10 0 out val

theorem encode_i64_leb_len_bounds (val : Int64) (out : Array UInt8) :
    out.size + 1 ≤ (encode_i64_leb val out).size ∧
    (encode_i64_leb val out).size ≤ out.size + 10 := by
  have h1 := encI64Steps_len_pos val (by omega : 0 < 10)
  have h2 := encI64Steps_len_le val 10
  rw [encode_i64_leb_eq, Array.size_append, show (encI64Steps val 10).toArray.size =
    (encI64Steps val 10).length from List.size_toArray]
  exact ⟨Nat.add_le_add_left h1 out.size, Nat.add_le_add_left h2 out.size⟩

private theorem i64_sign_bit_iff (v : Int64) :
    (((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40) != 0) = true ↔ 64 ≤ v.toInt % 128 := by
  have hm := i64_and7f_toNat v
  have hnn : 0 ≤ v.toInt % 128 := Int.emod_nonneg _ (by omega)
  have hlt : v.toInt % 128 < 128 := Int.emod_lt_of_pos _ (by omega)
  have hb_lt : (Hiss.cast (v &&& 0x7F) : UInt8).toNat < 128 := by omega
  have hb_bv : (Hiss.cast (v &&& 0x7F) : UInt8).toBitVec < (128 : BitVec 8) := BitVec.lt_def.mpr hb_lt
  have hbit : ((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40 ≠ 0) ↔
      64 ≤ (Hiss.cast (v &&& 0x7F) : UInt8).toNat := by
    let b : UInt8 := Hiss.cast (v &&& 0x7F)
    change b &&& 0x40 ≠ 0 ↔ 64 ≤ b.toNat
    have hbv128 : b.toBitVec < (128 : BitVec 8) := hb_bv
    constructor
    · intro hne
      by_cases hlt64 : b.toNat < 64
      · have h64 : b.toBitVec < (64 : BitVec 8) := BitVec.lt_def.mpr hlt64
        have hz : b.toBitVec &&& (0x40 : BitVec 8) = 0 := by bv_decide
        exact absurd (UInt8.toBitVec_inj.mp hz) hne
      · omega
    · intro hge64 heq
      have h64 : (64 : BitVec 8) ≤ b.toBitVec := BitVec.le_def.mpr hge64
      have hnz : b.toBitVec &&& (0x40 : BitVec 8) ≠ 0 := by bv_decide
      exact hnz (congrArg UInt8.toBitVec heq)
  constructor
  · intro h; have := hbit.mp (bne_iff_ne.mp h); omega
  · intro h; exact bne_iff_ne.mpr (hbit.mpr (by omega))

private theorem encI64Steps_len_of_bound (v : Int64) (rem m : Nat)
    (hlo : -(2 ^ (7 * m - 1) : Int) ≤ v.toInt) (hhi : v.toInt < (2 ^ (7 * m - 1) : Int))
    (hm : 1 ≤ m) (hmk : m ≤ rem) :
    (encI64Steps v rem).length ≤ m := by
  induction m generalizing v rem with
  | zero => omega
  | succ m' ih =>
    cases rem with
    | zero => omega
    | succ k =>
      rw [encI64Steps_succ]
      cases m' with
      | zero =>
        have hlo' : -64 ≤ v.toInt := by simpa using hlo
        have hhi' : v.toInt < 64 := by simpa using hhi
        have hstop : (((Hiss.shr v 7 == 0) && (!((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40 != 0))) ||
            ((Hiss.shr v 7 == -1) && ((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40 != 0))) = true := by
          by_cases hnn : 0 ≤ v.toInt
          · have hd : (Hiss.shr v 7).toInt = 0 := by rw [i64_shr7_toInt]; omega
            have hv0 : Hiss.shr v 7 = 0 := Int64.toInt_inj.mp (by rw [hd]; decide)
            have hs : ((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40 != 0) = false := by
              cases hb : ((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40 != 0)
              · rfl
              · have := (i64_sign_bit_iff v).mp hb; omega
            simp [hv0, hs]
          · have hd : (Hiss.shr v 7).toInt = -1 := by rw [i64_shr7_toInt]; omega
            have hvm : Hiss.shr v 7 = -1 := Int64.toInt_inj.mp (by rw [hd]; decide)
            have hs : ((Hiss.cast (v &&& 0x7F) : UInt8) &&& 0x40 != 0) = true :=
              (i64_sign_bit_iff v).mpr (by omega)
            simp [hvm, hs]
        rw [ite_eq_left hstop]; simp
      | succ m'' =>
        split
        · simp
        · simp only [List.length_cons]
          have hp : (2 ^ (7 * (m'' + 1 + 1) - 1) : Int) = 128 * (2 ^ (7 * (m'' + 1) - 1) : Int) := by
            rw [show 7 * (m'' + 1 + 1) - 1 = 7 + (7 * (m'' + 1) - 1) by omega, Int.pow_add]
            exact congrArg (· * _) (by decide : (2 ^ 7 : Int) = 128)
          have hlo' : -(2 ^ (7 * (m'' + 1) - 1) : Int) ≤ (Hiss.shr v 7).toInt := by
            rw [i64_shr7_toInt]; omega
          have hhi' : (Hiss.shr v 7).toInt < (2 ^ (7 * (m'' + 1) - 1) : Int) := by
            rw [i64_shr7_toInt]; omega
          have hih := ih (Hiss.shr v 7) k hlo' hhi' (by omega) (by omega)
          omega

theorem encode_i32_leb_len_bounds (val : Int32) (out : Array UInt8) :
    out.size + 1 ≤ (encode_i32_leb val out).size ∧
    (encode_i32_leb val out).size ≤ out.size + 5 := by
  unfold encode_i32_leb
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have h1 := encI64Steps_len_pos (Hiss.cast val : Int64) (by omega : 0 < 10)
  have hvi : (Hiss.cast val : Int64).toInt = val.toInt := by
    change (BitVec.signExtend 64 val.toBitVec).toInt = val.toBitVec.toInt
    exact BitVec.toInt_signExtend_of_le (by omega)
  have hval : -(2 ^ 31 : Int) ≤ val.toInt ∧ val.toInt < (2 ^ 31 : Int) := by
    change -(2 ^ 31 : Int) ≤ val.toBitVec.toInt ∧ val.toBitVec.toInt < (2 ^ 31 : Int)
    rw [BitVec.toInt]; have := val.toBitVec.isLt; split <;> omega
  have h2 := encI64Steps_len_of_bound (Hiss.cast val : Int64) 10 5
    (by rw [hvi]; omega) (by rw [hvi]; omega) (by omega) (by omega)
  rw [encode_i64_leb_eq, Array.size_append, show (encI64Steps (Hiss.cast val : Int64) 10).toArray.size =
    (encI64Steps (Hiss.cast val : Int64) 10).length from List.size_toArray]
  exact ⟨Nat.add_le_add_left h1 out.size, Nat.add_le_add_left h2 out.size⟩

-- Concrete boundary roundtrip checks (full `u32`/`u64` proofs follow below)

private theorem int64_ofNat_toInt (n : Nat) (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) :=
  Hiss.int64_toInt_ofNat_lt h

private theorem int64_ofNat_add1 (n : Nat) : Int64.ofNat n + 1 = Int64.ofNat (n + 1) := by
  apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (n % 2 ^ 64 + 1) % 2 ^ 64 = (n + 1) % 2 ^ 64
  omega

private theorem int64_ofNat_add2 (n : Nat) : Int64.ofNat n + 2 = Int64.ofNat (n + 2) := by
  apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (n % 2 ^ 64 + 2) % 2 ^ 64 = (n + 2) % 2 ^ 64
  omega

private abbrev ulebBody (base maxBytes : Int64) (lastForbid : UInt8)
    (_h0 : UInt8 × Nat) (__s : Option (UInt64 × Bool × Int64) × Int64 × UInt64 × UInt32) :
    Hiss.Res (ForInStep (Option (UInt64 × Bool × Int64) × Int64 × UInt64 × UInt32)) :=
  if (Int64.ofNat _h0.2 + 2 == maxBytes &&
      (_h0.1 &&& 127 &&& lastForbid != 0 || _h0.1 &&& 128 != 0)) = true then
    pure (ForInStep.done (some (0, false, __s.2.1), __s.2.1, __s.2.2.1, __s.2.2.2))
  else if (_h0.1 &&& 128 == 0) = true then
    pure (ForInStep.done
      (some (__s.2.2.1 ||| Hiss.shl (Hiss.cast (_h0.1 &&& 127)) __s.2.2.2, true,
             base + Int64.ofNat _h0.2 + 1),
       base + Int64.ofNat _h0.2 + 1,
       __s.2.2.1 ||| Hiss.shl (Hiss.cast (_h0.1 &&& 127)) __s.2.2.2,
       __s.2.2.2 + 7))
  else
    pure (ForInStep.yield
      (none, __s.2.1,
       __s.2.2.1 ||| Hiss.shl (Hiss.cast (_h0.1 &&& 127)) __s.2.2.2,
       __s.2.2.2 + 7))

private theorem uleb_encU64_loop (k : Nat) (idx : Nat) (v acc target : UInt64)
    (base cur0 : Int64) (maxBytes lastCap : Nat) (lastForbid : UInt8)
    (hrem_eq : idx + 2 + k = maxBytes) (hmax_le : maxBytes ≤ 10)
    (hcap_le : lastCap ≤ 128)
    (hcap_forbid : ∀ b : UInt8, b.toNat < lastCap → b &&& lastForbid = 0)
    (hv_lt : v.toNat < 128 ^ k * lastCap)
    (hacc_lt : acc.toNat < 2 ^ (7 * (idx + 1)))
    (hsum : acc.toNat + v.toNat * 2 ^ (7 * (idx + 1)) = target.toNat) :
    (forIn (m := Hiss.Res) ((encU64Steps v (k + 1)).zipIdx idx)
      (none, cur0, acc, UInt32.ofNat (7 * (idx + 1)))
      (ulebBody base (Int64.ofNat maxBytes) lastForbid)).map (·.1)
    = .ok (some (target, true, base + Int64.ofNat (idx + (encU64Steps v (k + 1)).length))) := by
  induction k generalizing idx v acc cur0 with
  | zero =>
    have hv_cap : v.toNat < lastCap := by simpa using hv_lt
    have hv_128 : v.toNat < 128 := by omega
    have hshr0 : Hiss.shr v 7 = 0 :=
      UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
        change (Hiss.shr v 7).toNat = 0; rw [u64_shr7_toNat]; omega))
    let b : UInt8 := Hiss.cast (v &&& 0x7F)
    have hb_nat : b.toNat = v.toNat := by
      change (Hiss.cast (v &&& 0x7F) : UInt8).toNat = v.toNat
      rw [cast_u64_u8_and7f]; omega
    have hb_forbid : b &&& lastForbid = 0 := hcap_forbid b (by omega)
    have hb_80 : b &&& 0x80 = 0 := u8_lt128_and80 b (by omega)
    have hb_7f : b &&& 0x7F = b := u8_lt128_and7f b (by omega)
    have hstep : encU64Steps v 1 = [b] := by
      rw [encU64Steps_succ, ite_eq_right (by simp [hshr0])]
    rw [hstep]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons,
      ulebBody, hb_7f, hb_forbid, hb_80, bne_self_eq_false, Bool.or_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, BEq.rfl, Pure.pure, Bind.bind, Except.bind,
      Except.pure, Except.map, List.length_singleton]
    have hres_eq : acc ||| Hiss.shl (Hiss.cast b : UInt64) (UInt32.ofNat (7 * (idx + 1))) = target := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (acc ||| Hiss.shl (Hiss.cast b : UInt64) (UInt32.ofNat (7 * (idx + 1)))).toNat = target.toNat
      have ht_lt : target.toNat < 2 ^ 64 := target.toBitVec.isLt
      have hcb : (Hiss.cast b : UInt64).toNat = v.toNat := by
        rw [cast_u8_u64_toNat, hb_nat]
      rw [u64_or_shl_disjoint acc (Hiss.cast b : UInt64) (7 * (idx + 1)) hacc_lt (by omega)
        (by rw [hcb]; omega), hcb, hsum]
    have hcur_eq : base + Int64.ofNat idx + 1 = base + Int64.ofNat (idx + 1) := by
      rw [Int64.add_assoc, int64_ofNat_add1]
    rw [hres_eq, hcur_eq]
  | succ k' ih =>
    let b : UInt8 := Hiss.cast (v &&& 0x7F)
    let v' : UInt64 := Hiss.shr v 7
    have hb_nat : b.toNat = v.toNat % 128 := cast_u64_u8_and7f v
    have hb_lt128 : b.toNat < 128 := by omega
    have hb_80 : b &&& 0x80 = 0 := u8_lt128_and80 b hb_lt128
    have hb_7f : b &&& 0x7F = b := u8_lt128_and7f b hb_lt128
    have hv'_nat : v'.toNat = v.toNat / 128 := u64_shr7_toNat v
    have hne_max : (Int64.ofNat idx + 2 == Int64.ofNat maxBytes) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [int64_ofNat_add2] at heq
      have hi := congrArg Int64.toInt heq
      rw [int64_ofNat_toInt (idx + 2) (by omega), int64_ofNat_toInt maxBytes (by omega)] at hi
      omega
    by_cases hv'0 : (v' != 0) = true
    · have hstep : encU64Steps v (k' + 2) = (b ||| 0x80) :: encU64Steps v' (k' + 1) := by
        rw [encU64Steps_succ, ite_eq_left hv'0]
      rw [hstep]
      have hor_7f : (b ||| 0x80) &&& 0x7F = b := by rw [u8_or80_and7f, hb_7f]
      have hor_80 : (((b ||| 0x80) &&& 0x80) == 0) = false :=
        beq_eq_false_iff_ne.mpr (bne_iff_ne.mp (u8_or80_and80_ne_zero b))
      have hsh_eq : UInt32.ofNat (7 * (idx + 1)) + 7 = UInt32.ofNat (7 * (idx + 1 + 1)) := by
        apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        change (7 * (idx + 1) % 2 ^ 32 + 7) % 2 ^ 32 = 7 * (idx + 2) % 2 ^ 32; omega
      let acc' := acc ||| Hiss.shl (Hiss.cast b : UInt64) (UInt32.ofNat (7 * (idx + 1)))
      have hcb : (Hiss.cast b : UInt64).toNat = v.toNat % 128 := by
        rw [cast_u8_u64_toNat, hb_nat]
      have hp : 2 ^ (7 * (idx + 2)) = 128 * 2 ^ (7 * (idx + 1)) := by
        rw [show 7 * (idx + 2) = 7 + 7 * (idx + 1) by omega, Nat.pow_add]
      have hprod_eq : acc.toNat + b.toNat * 2 ^ (7 * (idx + 1)) + v'.toNat * 2 ^ (7 * (idx + 2)) =
          target.toNat := by
        rw [hb_nat, hv'_nat, hp]
        have : v.toNat = v.toNat % 128 + (v.toNat / 128) * 128 := by omega
        calc acc.toNat + v.toNat % 128 * 2 ^ (7 * (idx + 1)) +
              v.toNat / 128 * (128 * 2 ^ (7 * (idx + 1)))
            = acc.toNat + (v.toNat % 128 + v.toNat / 128 * 128) * 2 ^ (7 * (idx + 1)) := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          _ = acc.toNat + v.toNat * 2 ^ (7 * (idx + 1)) := by rw [← this]
          _ = target.toNat := hsum
      have ht_lt : target.toNat < 2 ^ 64 := target.toBitVec.isLt
      have hacc'_nat : acc'.toNat = acc.toNat + b.toNat * 2 ^ (7 * (idx + 1)) := by
        change (acc ||| Hiss.shl (Hiss.cast b : UInt64) (UInt32.ofNat (7 * (idx + 1)))).toNat = _
        rw [u64_or_shl_disjoint acc (Hiss.cast b : UInt64) (7 * (idx + 1)) hacc_lt (by omega)
          (by rw [cast_u8_u64_toNat]; omega), cast_u8_u64_toNat]
      have hacc'_lt : acc'.toNat < 2 ^ (7 * (idx + 1 + 1)) := by
        rw [hacc'_nat, show idx + 1 + 1 = idx + 2 by omega, hp]
        have h1 : b.toNat * 2 ^ (7 * (idx + 1)) ≤ 127 * 2 ^ (7 * (idx + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hsum' : acc'.toNat + v'.toNat * 2 ^ (7 * (idx + 1 + 1)) = target.toNat := by
        rw [hacc'_nat, show idx + 1 + 1 = idx + 2 by omega]; exact hprod_eq
      have hv'_lt : v'.toNat < 128 ^ k' * lastCap := by
        rw [hv'_nat]
        have : 128 ^ (k' + 1) * lastCap = 128 * (128 ^ k' * lastCap) := by
          rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm]
        rw [this] at hv_lt; omega
      simp only [List.zipIdx_cons, List.forIn_cons, ulebBody, hne_max, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, hor_7f, hor_80, hsh_eq, Pure.pure, Bind.bind,
        Except.bind, Except.pure]
      have hih := ih (idx + 1) v' acc' cur0 (by omega) hv'_lt hacc'_lt hsum'
      simpa only [List.length_cons, show idx + 1 + (encU64Steps v' (k' + 1)).length =
        idx + ((encU64Steps v' (k' + 1)).length + 1) by omega] using hih
    · have hv'eq0 : v' = 0 := by
        cases hbeq : (v' == 0)
        · exact absurd (bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hbeq)) hv'0
        · exact eq_of_beq hbeq
      have hv_nat_lt : v.toNat < 128 := by
        have : v'.toNat = 0 := by rw [hv'eq0]; rfl
        omega
      have hstep : encU64Steps v (k' + 2) = [b] := by
        rw [encU64Steps_succ, ite_eq_right hv'0]
      rw [hstep]
      have hcb : (Hiss.cast b : UInt64).toNat = v.toNat := by
        rw [cast_u8_u64_toNat, hb_nat]; omega
      have hres_eq : acc ||| Hiss.shl (Hiss.cast b : UInt64) (UInt32.ofNat (7 * (idx + 1))) = target := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        change (acc ||| Hiss.shl (Hiss.cast b : UInt64) (UInt32.ofNat (7 * (idx + 1)))).toNat = target.toNat
        have ht_lt : target.toNat < 2 ^ 64 := target.toBitVec.isLt
        rw [u64_or_shl_disjoint acc (Hiss.cast b : UInt64) (7 * (idx + 1)) hacc_lt (by omega)
          (by rw [hcb]; omega), hcb, hsum]
      have hcur_eq : base + Int64.ofNat idx + 1 = base + Int64.ofNat (idx + 1) := by
        rw [Int64.add_assoc, int64_ofNat_add1]
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons,
        ulebBody, hne_max, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hb_7f, hb_80,
        BEq.rfl, Pure.pure, Bind.bind, Except.bind, Except.pure, Except.map, List.length_singleton]
      rw [hres_eq, hcur_eq]

private theorem decode_uleb_encU64_roundtrip (val : UInt64) (pref : Array UInt8)
    (maxBytes lastCap : Nat) (lastForbid : UInt8)
    (hmax_ge : 2 ≤ maxBytes) (hmax_le : maxBytes ≤ 10)
    (hcap_le : lastCap ≤ 128)
    (hcap_forbid : ∀ b : UInt8, b.toNat < lastCap → b &&& lastForbid = 0)
    (hval_lt : val.toNat < 128 ^ (maxBytes - 1) * lastCap)
    (hpref_lt : pref.size + maxBytes < 2 ^ 63) :
    let enc := pref ++ (encU64Steps val maxBytes).toArray
    decode_uleb enc (Int64.ofNat pref.size) (Int64.ofNat maxBytes) lastForbid =
      .ok (val, true, Int64.ofNat enc.size) := by
  intro enc
  unfold decode_uleb
  have hbs_pos : 0 < (encU64Steps val maxBytes).length := encU64Steps_len_pos val (by omega)
  have hbs_le : (encU64Steps val maxBytes).length ≤ maxBytes := encU64Steps_len_le val maxBytes
  have henc_sz : enc.size = pref.size + (encU64Steps val maxBytes).length := by
    rw [show enc = pref ++ (encU64Steps val maxBytes).toArray from rfl, Array.size_append]
    exact congrArg (pref.size + ·) List.size_toArray
  have hp_int : (Int64.ofNat pref.size).toInt = (pref.size : Int) :=
    int64_ofNat_toInt pref.size (by omega)
  have hlen_int : (Hiss.len enc).toInt = (enc.size : Int) :=
    Hiss.int64_toInt_ofNat_lt (by omega)
  have hp_ge0 : Int64.ofNat pref.size ≥ 0 :=
    Int64.le_iff_toInt_le.mpr (by rw [hp_int]; change (0 : Int) ≤ _; omega)
  have hp_lt : Int64.ofNat pref.size < Hiss.len enc :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hp_int, hlen_int]; omega)
  have hp_nn : 0 ≤ (Int64.ofNat pref.size).toInt := by rw [hp_int]; omega
  have hp_nat : (Int64.ofNat pref.size).toInt.toNat = pref.size := by rw [hp_int]; omega
  have hp_bnd : (Int64.ofNat pref.size).toInt.toNat < enc.size := by rw [hp_nat]; omega
  have hbase_int : (Int64.ofNat pref.size + 1).toInt = (pref.size + 1 : Int) := by
    rw [int64_ofNat_add1]; exact int64_ofNat_toInt (pref.size + 1) (by omega)
  rw [ite_eq_right (by simp [hp_ge0, hp_lt])]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Hiss.get_of_bounds enc (Int64.ofNat pref.size) hp_nn hp_bnd]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases hm : maxBytes with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero => omega
    | succ k =>
      let b0 : UInt8 := Hiss.cast (val &&& 0x7F)
      let v1 : UInt64 := Hiss.shr val 7
      have hb0_nat : b0.toNat = val.toNat % 128 := cast_u64_u8_and7f val
      have hb0_lt : b0.toNat < 128 := by omega
      have hv1_nat : v1.toNat = val.toNat / 128 := u64_shr7_toNat val
      by_cases hv1_nz : (v1 != 0) = true
      · have hstep : encU64Steps val (k + 2) = (b0 ||| 0x80) :: encU64Steps v1 (k + 1) := by
          rw [encU64Steps_succ, ite_eq_left hv1_nz]
        have hget0 : enc[(Int64.ofNat pref.size).toInt.toNat]'hp_bnd = b0 ||| 0x80 := by
          have he := Array.getElem_append_right (xs := pref) (ys := (encU64Steps val (k + 2)).toArray)
            (i := pref.size) (h := by rw [Array.size_append, List.size_toArray, hstep]; simp)
            (hle := Nat.le_refl _)
          simp only [Nat.sub_self, hstep, List.getElem_toArray, List.getElem_cons_zero] at he
          change (pref ++ (encU64Steps val maxBytes).toArray)[(Int64.ofNat pref.size).toInt.toNat]'_ = b0 ||| 0x80
          simpa only [hm, hp_nat, hstep] using he
        rw [hget0]
        have hor_80 : (((b0 ||| 0x80) &&& 0x80) == 0) = false :=
          beq_eq_false_iff_ne.mpr (bne_iff_ne.mp (u8_or80_and80_ne_zero b0))
        have hor_7f : (b0 ||| 0x80) &&& 0x7F = b0 := by
          rw [u8_or80_and7f, u8_lt128_and7f b0 hb0_lt]
        have htail_len : (encU64Steps v1 (k + 1)).length ≤ k + 1 := encU64Steps_len_le v1 (k + 1)
        have henc_sz_k : enc.size = pref.size + 1 + (encU64Steps v1 (k + 1)).length := by
          rw [henc_sz, hm, hstep, List.length_cons]; omega
        have hmin_eq : Hiss.min (Int64.ofNat pref.size + 1 + Int64.ofNat (k + 2) - 1) (Hiss.len enc) =
            Hiss.len enc := by
          have h1 : (Int64.ofNat pref.size + 1 + Int64.ofNat (k + 2) - 1).toInt =
              (pref.size + k + 2 : Int) := by
            have hadd : Int64.ofNat pref.size + 1 + Int64.ofNat (k + 2) - 1 =
                Int64.ofNat (pref.size + k + 2) := by
              rw [int64_ofNat_add1]
              apply Int64.toBitVec_inj.mp
              have hp1 : (Int64.ofNat (pref.size + 1)).toBitVec = BitVec.ofNat 64 (pref.size + 1) := rfl
              have hk2 : (Int64.ofNat (k + 2)).toBitVec = BitVec.ofNat 64 (k + 2) := rfl
              have hfin : (Int64.ofNat (pref.size + k + 2)).toBitVec = BitVec.ofNat 64 (pref.size + k + 2) := rfl
              change (Int64.ofNat (pref.size + 1)).toBitVec + (Int64.ofNat (k + 2)).toBitVec - 1 =
                (Int64.ofNat (pref.size + k + 2)).toBitVec
              rw [hp1, hk2, hfin]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 by decide]
              omega
            rw [hadd]
            exact int64_ofNat_toInt (pref.size + k + 2) (by omega)
          unfold Hiss.min
          split
          · rfl
          · rename_i hnot
            have hle_eq : Int64.ofNat pref.size + 1 + Int64.ofNat (k + 2) - 1 = Hiss.len enc := by
              have hge : (Hiss.len enc).toInt ≤ (Int64.ofNat pref.size + 1 + Int64.ofNat (k + 2) - 1).toInt := by
                rw [h1, hlen_int, henc_sz_k]; omega
              have hle : (Int64.ofNat pref.size + 1 + Int64.ofNat (k + 2) - 1).toInt ≤ (Hiss.len enc).toInt := by
                by_cases hlt : (Hiss.len enc).toInt < (Int64.ofNat pref.size + 1 + Int64.ofNat (k + 2) - 1).toInt
                · exact absurd (Int64.lt_iff_toInt_lt.mpr hlt) hnot
                · omega
              exact Int64.toInt_inj.mp (by omega)
            exact hle_eq
        have hslice_ok : Hiss.slice enc (Int64.ofNat pref.size + 1) (Hiss.len enc) =
            .ok (encU64Steps v1 (k + 1)).toArray := by
          have hbase_nn : 0 ≤ (Int64.ofNat pref.size + 1).toInt := by rw [hbase_int]; omega
          have hbase_le : (Int64.ofNat pref.size + 1).toInt ≤ (Hiss.len enc).toInt := by
            rw [hbase_int, hlen_int, henc_sz_k]; omega
          have hend_le : (Hiss.len enc).toInt.toNat ≤ enc.size := by rw [hlen_int]; omega
          rw [Hiss.slice_of_bounds enc _ _ hbase_nn hbase_le hend_le]
          apply congrArg Except.ok
          apply Array.ext
          · simp [Array.size_extract, henc_sz_k, hbase_int, hlen_int]; omega
          · intro j hj1 hj2
            simp only [Array.getElem_extract, hbase_int, hlen_int]
            have hidx : (pref.size + 1 : Int).toNat + j = pref.size + (j + 1) := by omega
            have hbound : pref.size + (j + 1) < (pref ++ (encU64Steps val (k + 2)).toArray).size := by
              simp only [Array.size_append, hstep, List.size_toArray, List.length_cons] at hj2 ⊢
              omega
            have he := Array.getElem_append_right (xs := pref)
              (ys := (encU64Steps val (k + 2)).toArray)
              (i := pref.size + (j + 1))
              (h := hbound)
              (hle := by omega)
            have hsub : pref.size + (j + 1) - pref.size = j + 1 := by omega
            have he' : (pref ++ (encU64Steps val (k + 2)).toArray)[pref.size + (j + 1)]'hbound =
                (encU64Steps v1 (k + 1))[j]'(by rw [List.size_toArray] at hj2; exact hj2) := by
              rw [he]
              simp only [List.getElem_toArray, hsub]
              simp only [hstep, List.getElem_cons_succ]
            simpa only [enc, hm, hidx, List.getElem_toArray] using he'
        have hbase_ge0 : Int64.ofNat pref.size + 1 ≥ 0 :=
          Int64.le_iff_toInt_le.mpr (by rw [hbase_int]; change (0 : Int) ≤ _; omega)
        have hbase_le_end : Int64.ofNat pref.size + 1 ≤ Hiss.len enc :=
          Int64.le_iff_toInt_le.mpr (by rw [hbase_int, hlen_int, henc_sz_k]; omega)
        have hend_le_len : Hiss.len enc ≤ Hiss.len enc := Int64.le_iff_toInt_le.mpr (by omega)
        have hcb0 : (Hiss.cast b0 : UInt64).toNat = val.toNat % 128 := by
          rw [cast_u8_u64_toNat, hb0_nat]
        have hacc_lt : (Hiss.cast b0 : UInt64).toNat < 2 ^ 7 := by rw [hcb0]; omega
        have hsum : (Hiss.cast b0 : UInt64).toNat + v1.toNat * 2 ^ 7 = val.toNat := by
          rw [hcb0, hv1_nat, show (2 ^ 7 : Nat) = 128 by decide]
          exact Nat.mod_add_div' val.toNat 128 |>.symm |>.symm ▸ (by omega)
        have hv1_lt : v1.toNat < 128 ^ k * lastCap := by
          rw [hv1_nat]
          rw [hm, show (k + 1 + 1) - 1 = k + 1 by omega] at hval_lt
          have : 128 ^ (k + 1) * lastCap = 128 * (128 ^ k * lastCap) := by
            rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm]
          rw [this] at hval_lt; omega
        simp only [hor_80, hor_7f, Bool.false_eq_true, ↓reduceIte, hmin_eq, hbase_ge0,
          hbase_le_end, hend_le_len, decide_true, Bool.and_self, Bool.not_true]
        rw [hslice_ok]
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        have hloop := uleb_encU64_loop k 0 v1 (Hiss.cast b0 : UInt64) val
          (Int64.ofNat pref.size + 1) (Int64.ofNat pref.size) (k + 2) lastCap lastForbid
          (by omega) (by omega) hcap_le hcap_forbid hv1_lt hacc_lt hsum
        have hstep_eq : ∀ (b : UInt8 × Nat →
            Option (UInt64 × Bool × Int64) × Int64 × UInt64 × UInt32 →
            Hiss.Res (ForInStep (Option (UInt64 × Bool × Int64) × Int64 × UInt64 × UInt32))),
            forIn (m := Hiss.Res) (encU64Steps v1 (k + 1)).toArray.zipIdx
              (none, Int64.ofNat pref.size, (Hiss.cast b0 : UInt64), (7 : UInt32)) b =
            forIn (m := Hiss.Res) ((encU64Steps v1 (k + 1)).zipIdx 0)
              (none, Int64.ofNat pref.size, (Hiss.cast b0 : UInt64), UInt32.ofNat 7) b := by
          intro b; rw [← Array.forIn_toList, Array.toList_zipIdx]; rfl
        rw [hstep_eq]
        have hbody_eq :
            (fun _h0 __s =>
              if
                  (Int64.ofNat _h0.snd + 2 == Int64.ofNat (k + 1 + 1) &&
                      (_h0.fst &&& 127 &&& lastForbid != 0 || _h0.fst &&& 128 != 0)) =
                    true then
                Except.ok (ForInStep.done (some (0, false, __s.snd.fst), __s.snd.fst, __s.snd.snd.fst, __s.snd.snd.snd))
              else
                if (_h0.fst &&& 128 == 0) = true then
                  Except.ok
                    (ForInStep.done
                      (some
                          (__s.snd.snd.fst ||| Hiss.shl (Hiss.cast (_h0.fst &&& 127)) __s.snd.snd.snd, true,
                            Int64.ofNat pref.size + 1 + Int64.ofNat _h0.snd + 1),
                        Int64.ofNat pref.size + 1 + Int64.ofNat _h0.snd + 1,
                        __s.snd.snd.fst ||| Hiss.shl (Hiss.cast (_h0.fst &&& 127)) __s.snd.snd.snd, __s.snd.snd.snd + 7))
                else
                  Except.ok
                    (ForInStep.yield
                      (none, __s.snd.fst, __s.snd.snd.fst ||| Hiss.shl (Hiss.cast (_h0.fst &&& 127)) __s.snd.snd.snd,
                        __s.snd.snd.snd + 7))) =
            ulebBody (Int64.ofNat pref.size + 1) (Int64.ofNat (k + 2)) lastForbid := by
          funext _h0 __s
          dsimp only [ulebBody, Pure.pure, Except.pure]
          done
        rw [hbody_eq]
        cases hres : forIn (m := Hiss.Res) ((encU64Steps v1 (k + 1)).zipIdx 0)
            (none, Int64.ofNat pref.size, (Hiss.cast b0 : UInt64), UInt32.ofNat 7)
            (ulebBody (Int64.ofNat pref.size + 1) (Int64.ofNat (k + 2)) lastForbid) with
        | error e =>
          rw [show (forIn (m := Hiss.Res) ((encU64Steps v1 (k + 1)).zipIdx 0)
              (none, Int64.ofNat pref.size, (Hiss.cast b0 : UInt64), UInt32.ofNat (7 * (0 + 1)))
              (ulebBody (Int64.ofNat pref.size + 1) (Int64.ofNat (k + 2)) lastForbid)) = .error e
            from hres] at hloop
          cases hloop
        | ok st =>
          rw [show (forIn (m := Hiss.Res) ((encU64Steps v1 (k + 1)).zipIdx 0)
              (none, Int64.ofNat pref.size, (Hiss.cast b0 : UInt64), UInt32.ofNat (7 * (0 + 1)))
              (ulebBody (Int64.ofNat pref.size + 1) (Int64.ofNat (k + 2)) lastForbid)) = .ok st
            from hres] at hloop
          simp only [Except.map] at hloop
          have hst := Except.ok.inj hloop
          dsimp only
          rw [hst]
          apply congrArg Except.ok
          simp only [Prod.mk.injEq, true_and]
          apply Int64.toInt_inj.mp
          have hfin : (Int64.ofNat enc.size).toInt = (enc.size : Int) :=
            int64_ofNat_toInt enc.size (by omega)
          have hsum_int :
              (Int64.ofNat pref.size + 1 + Int64.ofNat (0 + (encU64Steps v1 (k + 1)).length)).toInt =
              (pref.size + 1 + (encU64Steps v1 (k + 1)).length : Int) := by
            have hadd : Int64.ofNat pref.size + 1 + Int64.ofNat (0 + (encU64Steps v1 (k + 1)).length) =
                Int64.ofNat (pref.size + 1 + (encU64Steps v1 (k + 1)).length) := by
              rw [Nat.zero_add]
              apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
              simp only [Int64.toBitVec_add, BitVec.toNat_add, Int64.toBitVec_ofNat]
              change ((pref.size % 2 ^ 64 + 1) % 2 ^ 64 +
                (encU64Steps v1 (k + 1)).length % 2 ^ 64) % 2 ^ 64 =
                (pref.size + 1 + (encU64Steps v1 (k + 1)).length) % 2 ^ 64
              omega
            rw [hadd]
            exact int64_ofNat_toInt _ (by omega)
          rw [hsum_int, hfin, henc_sz_k]; omega
      · have hv1_0 : v1 = 0 := by
          cases hbeq : (v1 == 0)
          · exact absurd (bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hbeq)) hv1_nz
          · exact eq_of_beq hbeq
        have hval_lt128 : val.toNat < 128 := by
          have : v1.toNat = 0 := by rw [hv1_0]; rfl
          omega
        have hstep : encU64Steps val (k + 2) = [b0] := by
          rw [encU64Steps_succ, ite_eq_right hv1_nz]
        have hget0 : enc[(Int64.ofNat pref.size).toInt.toNat]'hp_bnd = b0 := by
          have he := Array.getElem_append_right (xs := pref) (ys := (encU64Steps val (k + 2)).toArray)
            (i := pref.size) (h := by rw [Array.size_append, List.size_toArray, hstep]; simp)
            (hle := Nat.le_refl _)
          simp only [Nat.sub_self, hstep, List.getElem_toArray, List.getElem_cons_zero] at he
          change (pref ++ (encU64Steps val maxBytes).toArray)[(Int64.ofNat pref.size).toInt.toNat]'_ = b0
          simpa only [hm, hp_nat, hstep] using he
        rw [hget0]
        have hb0_80 : (b0 &&& 0x80 == 0) = true := by rw [u8_lt128_and80 b0 hb0_lt]; rfl
        have hcb0 : (Hiss.cast b0 : UInt64) = val := by
          apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
          change (Hiss.cast b0 : UInt64).toNat = val.toNat
          rw [cast_u8_u64_toNat, hb0_nat]; omega
        simp only [hb0_80, ↓reduceIte, hcb0]
        apply congrArg Except.ok
        refine congrArg (Prod.mk val) (congrArg (Prod.mk true) ?_)
        apply Int64.toInt_inj.mp
        have hfin : (Int64.ofNat enc.size).toInt = (enc.size : Int) :=
          int64_ofNat_toInt enc.size (by omega)
        rw [hfin, henc_sz, hm, hstep, List.length_singleton, hbase_int]; omega

theorem decode_encode_u64_leb_roundtrip (val : UInt64) (pref : Array UInt8)
    (hpref : pref.size + 10 < 2 ^ 63) :
    let enc := encode_u64_leb val pref
    decode_u64_leb enc (Int64.ofNat pref.size) = .ok (val, true, Int64.ofNat enc.size) := by
  intro enc
  unfold decode_u64_leb
  have heq : enc = pref ++ (encU64Steps val 10).toArray := encode_u64_leb_eq val pref
  rw [heq]
  have hrt := decode_uleb_encU64_roundtrip val pref 10 2 0xFE
    (by decide) (by decide) (by decide)
    (by intro b hb
        apply UInt8.toBitVec_inj.mp
        have hbv : b.toBitVec < (2 : BitVec 8) := BitVec.lt_def.mpr hb
        change b.toBitVec &&& 0xFE = 0; bv_decide)
    (by have hvl : val.toNat < 2 ^ 64 := val.toBitVec.isLt; omega)
    hpref
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have h10 : (10 : Int64) = Int64.ofNat 10 := rfl
  rw [h10, hrt]

theorem decode_encode_u32_leb_roundtrip (val : UInt32) (pref : Array UInt8)
    (hpref : pref.size + 5 < 2 ^ 63) :
    let enc := encode_u32_leb val pref
    decode_u32_leb enc (Int64.ofNat pref.size) = .ok (val, true, Int64.ofNat enc.size) := by
  intro enc
  unfold decode_u32_leb
  have hv_lt : (Hiss.cast val : UInt64).toNat < 2 ^ 32 := by
    have : val.toNat < 2 ^ 32 := val.toBitVec.isLt
    change val.toNat % 2 ^ 64 < 2 ^ 32; omega
  have henc_eq : enc = pref ++ (encU64Steps (Hiss.cast val : UInt64) 5).toArray := by
    have hraw : enc = pref ++ (encU64Steps (Hiss.cast val : UInt64) 10).toArray := by
      change encode_u32_leb val pref = _
      unfold encode_u32_leb; exact encode_u64_leb_eq (Hiss.cast val : UInt64) pref
    have hprefix : ∀ (x : UInt64) (m : Nat), x.toNat < 2 ^ (7 * m) → 1 ≤ m →
        encU64Steps x (m + 5) = encU64Steps x m := by
      intro x m
      induction m generalizing x with
      | zero => omega
      | succ m' ih =>
        intro hx _
        rw [show m' + 1 + 5 = (m' + 5) + 1 by omega, encU64Steps_succ, encU64Steps_succ x m']
        cases m' with
        | zero =>
          have h0 : Hiss.shr x 7 = 0 :=
            UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
              change (Hiss.shr x 7).toNat = 0; rw [u64_shr7_toNat]
              have hx128 : x.toNat < 128 := by simpa using hx
              omega))
          have hnf : (Hiss.shr x 7 != 0) = false := by rw [h0]; rfl
          rw [hnf, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        | succ m'' =>
          by_cases hnz : (Hiss.shr x 7 != 0) = true
          · rw [ite_eq_left hnz, ite_eq_left hnz]
            congr 1
            apply ih (Hiss.shr x 7) _ (by omega)
            rw [u64_shr7_toNat]
            have hp : 2 ^ (7 * (m'' + 1 + 1)) = 128 * 2 ^ (7 * (m'' + 1)) := by
              rw [show 7 * (m'' + 1 + 1) = 7 + 7 * (m'' + 1) by omega, Nat.pow_add]
            omega
          · rw [ite_eq_right hnz, ite_eq_right hnz]
    rw [hraw, show (10 : Nat) = 5 + 5 by decide, hprefix _ 5 (by omega) (by omega)]
  rw [henc_eq]
  have hrt := decode_uleb_encU64_roundtrip (Hiss.cast val : UInt64) pref 5 16 0xF0
    (by decide) (by decide) (by decide)
    (by intro b hb
        apply UInt8.toBitVec_inj.mp
        have hbv : b.toBitVec < (16 : BitVec 8) := BitVec.lt_def.mpr hb
        change b.toBitVec &&& 0xF0 = 0; bv_decide)
    (by omega)
    hpref
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have h5 : (5 : Int64) = Int64.ofNat 5 := rfl
  rw [h5, hrt]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hback : (Hiss.cast (Hiss.cast val : UInt64) : UInt32) = val := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    have : val.toNat < 2 ^ 32 := val.toBitVec.isLt
    change (val.toNat % 2 ^ 64) % 2 ^ 32 = val.toNat; omega
  rw [hback]

-- Signed LEB128 boundary roundtrips

theorem decode_encode_i32_leb_boundaries :
    decode_i32_leb (encode_i32_leb 0 #[]) 0 = .ok (0, true, 1) ∧
    decode_i32_leb (encode_i32_leb (-1) #[]) 0 = .ok (-1, true, 1) ∧
    decode_i32_leb (encode_i32_leb 63 #[]) 0 = .ok (63, true, 1) ∧
    decode_i32_leb (encode_i32_leb (-64) #[]) 0 = .ok (-64, true, 1) ∧
    decode_i32_leb (encode_i32_leb 64 #[]) 0 = .ok (64, true, 2) ∧
    decode_i32_leb (encode_i32_leb (-65) #[]) 0 = .ok (-65, true, 2) ∧
    decode_i32_leb (encode_i32_leb 2147483647 #[]) 0 = .ok (2147483647, true, 5) ∧
    decode_i32_leb (encode_i32_leb (-2147483648) #[]) 0 = .ok (-2147483648, true, 5) := by
  simp only [encode_i32_leb, encode_i64_leb_eq]
  decide

theorem decode_encode_i64_leb_boundaries :
    decode_i64_leb (encode_i64_leb 0 #[]) 0 = .ok (0, true, 1) ∧
    decode_i64_leb (encode_i64_leb (-1) #[]) 0 = .ok (-1, true, 1) ∧
    decode_i64_leb (encode_i64_leb 9223372036854775807 #[]) 0 =
      .ok (9223372036854775807, true, 10) ∧
    decode_i64_leb (encode_i64_leb (-9223372036854775808) #[]) 0 =
      .ok (-9223372036854775808, true, 10) := by
  simp only [encode_i64_leb_eq]
  decide

end GoslingProofs.Leb128RoundtripProps
