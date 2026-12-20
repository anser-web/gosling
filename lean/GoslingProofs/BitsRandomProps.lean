-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Bits
import GoslingProofs.Gen.Random
import GoslingProofs.Gen.Bytes

namespace GoslingProofs.BitsRandomProps

open GoslingProofs.Gen.Bits
open GoslingProofs.Gen.Random
open GoslingProofs.Gen.Bytes
open GoslingProofs.BitLemmas

-- Rotate properties (Wasm i32.rotl / i32.rotr / i64.rotl / i64.rotr)

private theorem rotl32_bv (x r : UInt32) :
    (Gen.Bits.rotl32 x r).toBitVec =
      (x.toBitVec <<< ((r.toBitVec &&& 31) % 32)) |||
      (x.toBitVec >>> (((0 - r.toBitVec) &&& 31) % 32)) := by
  unfold Gen.Bits.rotl32
  simp only [Id.run, pure, UInt32.toBitVec_or, shl_u32_u32_bv, shr_u32_u32_bv,
    UInt32.toBitVec_and, UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]

private theorem rotr32_bv (x r : UInt32) :
    (rotr32 x r).toBitVec =
      (x.toBitVec >>> ((r.toBitVec &&& 31) % 32)) |||
      (x.toBitVec <<< (((0 - r.toBitVec) &&& 31) % 32)) := by
  unfold rotr32
  simp only [Id.run, pure, UInt32.toBitVec_or, shl_u32_u32_bv, shr_u32_u32_bv,
    UInt32.toBitVec_and, UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]

private theorem rotl64_bv (x : UInt64) (r : UInt32) :
    (rotl64 x r).toBitVec =
      (x.toBitVec <<< (((r.toBitVec &&& 63).setWidth 64) % 64)) |||
      (x.toBitVec >>> ((((0 - r.toBitVec) &&& 63).setWidth 64) % 64)) := by
  unfold rotl64
  simp only [Id.run, pure, UInt64.toBitVec_or, shl_u64_u64_bv, shr_u64_u64_bv,
    Hiss.cast_u32_u64_eq, UInt32.toBitVec_and,
    UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]

private theorem rotr64_bv (x : UInt64) (r : UInt32) :
    (rotr64 x r).toBitVec =
      (x.toBitVec >>> (((r.toBitVec &&& 63).setWidth 64) % 64)) |||
      (x.toBitVec <<< ((((0 - r.toBitVec) &&& 63).setWidth 64) % 64)) := by
  unfold rotr64
  simp only [Id.run, pure, UInt64.toBitVec_or, shl_u64_u64_bv, shr_u64_u64_bv,
    Hiss.cast_u32_u64_eq, UInt32.toBitVec_and,
    UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]

private theorem rotl_rotr_core (w : Nat) (x : BitVec w) (s t : Nat)
    (hs : s < w) (ht : (s = 0 ∧ t = 0) ∨ (0 < s ∧ t = w - s)) :
    ((x <<< s) ||| (x >>> t)) >>> s ||| ((x <<< s) ||| (x >>> t)) <<< t = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases ht with ⟨rfl, rfl⟩ | ⟨hspos, rfl⟩
  · simp [hi]
  · by_cases hcmp : i < w - s
    · have h1 : s + i < w := by omega
      have h2 : ¬ (s + i < s) := by omega
      have h3 : s + i - s = i := by omega
      have h4 : x.getLsbD (w - s + (s + i)) = false := BitVec.getLsbD_of_ge x _ (by omega)
      simp [hcmp, h1, h2, h3, h4, hi]
    · have h1 : ¬ (s + i < w) := by omega
      have h2 : ¬ (i < w - s) := hcmp
      have h3 : i - (w - s) < w := by omega
      have h4 : i - (w - s) < s := by omega
      have h5 : w - s + (i - (w - s)) = i := by omega
      have h6 : x.getLsbD (w - s + (s + i)) = false := BitVec.getLsbD_of_ge x _ (by omega)
      simp [h1, h2, h3, h4, h5, h6, hi]

private theorem rotr_rotl_core (w : Nat) (x : BitVec w) (s t : Nat)
    (hs : s < w) (ht : (s = 0 ∧ t = 0) ∨ (0 < s ∧ t = w - s)) :
    ((x >>> s) ||| (x <<< t)) <<< s ||| ((x >>> s) ||| (x <<< t)) >>> t = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases ht with ⟨rfl, rfl⟩ | ⟨hspos, rfl⟩
  · simp [hi]
  · by_cases hcmp : i < s
    · have h1 : w - s + i < w := by omega
      have h2 : ¬ (w - s + i < w - s) := by omega
      have h3 : w - s + i - (w - s) = i := by omega
      have h4 : x.getLsbD (s + (w - s + i)) = false := BitVec.getLsbD_of_ge x _ (by omega)
      simp [hcmp, h1, h2, h3, h4, hi]
    · have h1 : ¬ (i < s) := hcmp
      have h2 : i - s < w := by omega
      have h3 : s + (i - s) = i := by omega
      have h4 : ¬ (w - s + i < w) := by omega
      have h5 : i - s < w - s := by omega
      have h6 : x.getLsbD (s + (w - s + i)) = false := BitVec.getLsbD_of_ge x _ (by omega)
      simp [h1, h2, h3, h4, h5, h6, hi]

private theorem mask_pair_32 (r : BitVec 32) :
    let s := ((r &&& 31) % 32).toNat
    let t := (((0 - r) &&& 31) % 32).toNat
    s < 32 ∧ ((s = 0 ∧ t = 0) ∨ (0 < s ∧ t = 32 - s)) := by
  dsimp only
  have hs_eq : ((r &&& 31) % 32).toNat = r.toNat % 32 := by
    rw [BitVec.toNat_umod, BitVec.toNat_and]
    change (r.toNat &&& 31) % 32 = r.toNat % 32
    rw [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
  have ht_eq : (((0 - r) &&& 31) % 32).toNat = (2 ^ 32 - r.toNat) % 32 := by
    rw [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_sub]
    change ((2 ^ 32 - r.toNat) % 2 ^ 32 &&& 31) % 32 = (2 ^ 32 - r.toNat) % 32
    rw [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have := r.isLt; omega
  rw [hs_eq, ht_eq]
  have := r.isLt; omega

private theorem mask_pair_64 (r : BitVec 32) :
    let s := (((r &&& 63).setWidth 64) % 64).toNat
    let t := ((((0 - r) &&& 63).setWidth 64) % 64).toNat
    s < 64 ∧ ((s = 0 ∧ t = 0) ∨ (0 < s ∧ t = 64 - s)) := by
  dsimp only
  have hs_eq : (((r &&& 63).setWidth 64) % 64).toNat = r.toNat % 64 := by
    rw [BitVec.toNat_umod, BitVec.toNat_setWidth, BitVec.toNat_and]
    change ((r.toNat &&& 63) % 2 ^ 64) % 64 = r.toNat % 64
    rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have := r.isLt; omega
  have ht_eq : ((((0 - r) &&& 63).setWidth 64) % 64).toNat = (2 ^ 32 - r.toNat) % 64 := by
    rw [BitVec.toNat_umod, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub]
    change (((2 ^ 32 - r.toNat) % 2 ^ 32 &&& 63) % 2 ^ 64) % 64 = (2 ^ 32 - r.toNat) % 64
    rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have := r.isLt; omega
  rw [hs_eq, ht_eq]
  have := r.isLt; omega

theorem rotl32_rotr32_inv (x r : UInt32) :
    rotr32 (Gen.Bits.rotl32 x r) r = x := by
  apply uint32_ext_toBitVec
  rw [rotr32_bv, rotl32_bv]
  obtain ⟨hs, ht⟩ := mask_pair_32 r.toBitVec
  rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  exact rotl_rotr_core 32 x.toBitVec _ _ hs ht

theorem rotr32_rotl32_inv (x r : UInt32) :
    Gen.Bits.rotl32 (rotr32 x r) r = x := by
  apply uint32_ext_toBitVec
  rw [rotl32_bv, rotr32_bv]
  obtain ⟨hs, ht⟩ := mask_pair_32 r.toBitVec
  rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  exact rotr_rotl_core 32 x.toBitVec _ _ hs ht

theorem rotl32_zero (x : UInt32) : Gen.Bits.rotl32 x 0 = x := by
  apply uint32_ext_toBitVec
  rw [rotl32_bv]
  bv_decide

theorem rotl32_mod_32 (x r : UInt32) : Gen.Bits.rotl32 x (r &&& 31) = Gen.Bits.rotl32 x r := by
  apply uint32_ext_toBitVec
  rw [rotl32_bv, rotl32_bv, UInt32.toBitVec_and, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]
  have h1 : ((r.toBitVec &&& 31#32) &&& 31#32) = (r.toBitVec &&& 31#32) := by bv_decide
  have h2 : ((0 - (r.toBitVec &&& 31#32)) &&& 31#32) = ((0 - r.toBitVec) &&& 31#32) := by bv_decide
  rw [h1, h2]

theorem rotl64_rotr64_inv (x : UInt64) (r : UInt32) :
    rotr64 (rotl64 x r) r = x := by
  apply uint64_ext_toBitVec
  rw [rotr64_bv, rotl64_bv]
  obtain ⟨hs, ht⟩ := mask_pair_64 r.toBitVec
  rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  exact rotl_rotr_core 64 x.toBitVec _ _ hs ht

theorem rotr64_rotl64_inv (x : UInt64) (r : UInt32) :
    rotl64 (rotr64 x r) r = x := by
  apply uint64_ext_toBitVec
  rw [rotl64_bv, rotr64_bv]
  obtain ⟨hs, ht⟩ := mask_pair_64 r.toBitVec
  rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  exact rotr_rotl_core 64 x.toBitVec _ _ hs ht

theorem rotl64_zero (x : UInt64) : rotl64 x 0 = x := by
  apply uint64_ext_toBitVec
  rw [rotl64_bv]
  bv_decide

theorem rotl64_mod_64 (x : UInt64) (r : UInt32) : rotl64 x (r &&& 63) = rotl64 x r := by
  apply uint64_ext_toBitVec
  rw [rotl64_bv, rotl64_bv, UInt32.toBitVec_and, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]
  have h1 : ((r.toBitVec &&& 63#32) &&& 63#32) = (r.toBitVec &&& 63#32) := by bv_decide
  have h2 : ((0 - (r.toBitVec &&& 63#32)) &&& 63#32) = ((0 - r.toBitVec) &&& 63#32) := by bv_decide
  rw [h1, h2]

-- Power-of-two predicates

private theorem pow2_iff_core (w : Nat) (hw : 0 < w) (x : BitVec w) :
    x ≠ 0 ∧ x &&& (x - 1) = 0 ↔ ∃ k < w, x.toNat = 2 ^ k := by
  constructor
  · rintro ⟨hv, h0⟩
    have hpos : 0 < x.toNat := Nat.pos_of_ne_zero (fun hz => hv (BitVec.eq_of_toNat_eq hz))
    have hlog : Nat.log2 x.toNat < w := (Nat.log2_lt (by omega)).mpr x.isLt
    refine ⟨Nat.log2 x.toNat, hlog, ?_⟩
    have hle : 2 ^ Nat.log2 x.toNat ≤ x.toNat := Nat.log2_self_le (by omega)
    have hlt : x.toNat < 2 ^ (Nat.log2 x.toNat + 1) := Nat.lt_log2_self
    by_cases heq : x.toNat = 2 ^ Nat.log2 x.toNat
    · exact heq
    · exfalso
      have hbit_v : x.toNat.testBit (Nat.log2 x.toNat) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdv : x.toNat / 2 ^ Nat.log2 x.toNat = 1 :=
          Nat.le_antisymm
            (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hlt; omega)))
            ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega))
        simp [hdv]
      have hbit_s : (x.toNat - 1).testBit (Nat.log2 x.toNat) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdv : (x.toNat - 1) / 2 ^ Nat.log2 x.toNat = 1 :=
          Nat.le_antisymm
            (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hlt; omega)))
            ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega))
        simp [hdv]
      have hbit_and := congrArg (fun b : BitVec w => b.toNat.testBit (Nat.log2 x.toNat)) h0
      rw [BitVec.toNat_and, Nat.testBit_and, BitVec.toNat_sub] at hbit_and
      have hsub_eq : (2 ^ w - 1 + x.toNat) % 2 ^ w = x.toNat - 1 := by
        have hx := x.isLt; have hp := Nat.two_pow_pos w
        rw [show 2 ^ w - 1 + x.toNat = (x.toNat - 1) + 2 ^ w by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h1_nat : (1 : BitVec w).toNat = 1 := by
        change (BitVec.ofNat w 1).toNat = 1
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega); exact this)
      rw [h1_nat, hsub_eq, hbit_v, hbit_s] at hbit_and
      simp at hbit_and
  · rintro ⟨k, hk, heq⟩
    constructor
    · intro hz; rw [hz] at heq; exact absurd heq (Nat.ne_of_lt (Nat.two_pow_pos k))
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_sub, heq]
      have hpow_lt : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have h1_nat : (1 : BitVec w).toNat = 1 := by
        change (BitVec.ofNat w 1).toNat = 1
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
      rw [h1_nat]
      have hsub : (2 ^ w - 1 + 2 ^ k) % 2 ^ w = 2 ^ k - 1 := by
        rw [show 2 ^ w - 1 + 2 ^ k = (2 ^ k - 1) + 2 ^ w by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, show (0 : BitVec w).toNat = 0 from rfl,
        Nat.zero_testBit]
      by_cases hi : k = i
      · subst hi
        rw [Nat.testBit_lt_two_pow (by omega : 2 ^ k - 1 < 2 ^ k)]
        simp
      · simp [hi]

theorem is_pow2_u32_iff_nat (x : UInt32) :
    is_pow2_u32 x = true ↔ ∃ k < 32, x.toNat = 2 ^ k := by
  unfold is_pow2_u32
  simp only [Id.run, pure, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  have hp := pow2_iff_core 32 (by omega) x.toBitVec
  constructor
  · rintro ⟨h1, h2⟩
    exact hp.mp ⟨fun e => h1 (uint32_ext_toBitVec e), congrArg UInt32.toBitVec h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := hp.mpr h
    exact ⟨fun e => h1 (congrArg UInt32.toBitVec e), uint32_ext_toBitVec h2⟩

theorem is_pow2_u64_iff_nat (x : UInt64) :
    is_pow2_u64 x = true ↔ ∃ k < 64, x.toNat = 2 ^ k := by
  unfold is_pow2_u64
  simp only [Id.run, pure, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  have hp := pow2_iff_core 64 (by omega) x.toBitVec
  constructor
  · rintro ⟨h1, h2⟩
    exact hp.mp ⟨fun e => h1 (uint64_ext_toBitVec e), congrArg UInt64.toBitVec h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := hp.mpr h
    exact ⟨fun e => h1 (congrArg UInt64.toBitVec e), uint64_ext_toBitVec h2⟩

-- Byte swap involutions

private theorem bswap16_bv (x : UInt16) :
    (bswap16 x).toBitVec = (x.toBitVec <<< 8) ||| (x.toBitVec >>> 8) := by
  unfold bswap16
  simp only [Id.run, pure, UInt16.toBitVec_or, shl_u16_nat_bv, shr_u16_nat_bv]

private theorem bswap32_bv (x : UInt32) :
    (bswap32 x).toBitVec =
      ((((x.toBitVec &&& 0x000000FF) <<< 24) ||| ((x.toBitVec &&& 0x0000FF00) <<< 8)) |||
        ((x.toBitVec &&& 0x00FF0000) >>> 8)) |||
      ((x.toBitVec &&& 0xFF000000) >>> 24) := by
  unfold bswap32
  simp only [Id.run, pure, UInt32.toBitVec_or, UInt32.toBitVec_and,
    shl_u32_nat_bv, shr_u32_nat_bv, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat,
    show 24 % 32 = 24 by omega, show 8 % 32 = 8 by omega]

theorem bswap16_involutive (x : UInt16) : bswap16 (bswap16 x) = x := by
  apply uint16_ext_toBitVec
  rw [bswap16_bv, bswap16_bv]
  bv_decide

theorem bswap32_involutive (x : UInt32) : bswap32 (bswap32 x) = x := by
  apply uint32_ext_toBitVec
  rw [bswap32_bv, bswap32_bv]
  bv_decide

private theorem pack_u32_lo (a b : UInt32) :
    (Hiss.cast ((Hiss.shl (Hiss.cast a : UInt64) 32 ||| (Hiss.cast b : UInt64)) &&& 0xFFFFFFFF) : UInt32) = b := by
  apply uint32_ext_toBitVec
  simp only [Hiss.cast_u64_u32_eq, Hiss.cast_u32_u64_eq, UInt64.toBitVec_and, UInt64.toBitVec_or,
    shl_u64_nat_bv, UInt64.toBitVec_ofNat]
  bv_decide

private theorem pack_u32_hi (a b : UInt32) :
    (Hiss.cast (Hiss.shr (Hiss.shl (Hiss.cast a : UInt64) 32 ||| (Hiss.cast b : UInt64)) 32) : UInt32) = a := by
  apply uint32_ext_toBitVec
  simp only [Hiss.cast_u64_u32_eq, Hiss.cast_u32_u64_eq, shr_u64_nat_bv, UInt64.toBitVec_or,
    shl_u64_nat_bv]
  bv_decide

private theorem pack_u64_split (x : UInt64) :
    Hiss.shl (Hiss.cast (Hiss.cast (Hiss.shr x 32) : UInt32) : UInt64) 32 |||
      (Hiss.cast (Hiss.cast (x &&& 0xFFFFFFFF) : UInt32) : UInt64) = x := by
  apply uint64_ext_toBitVec
  simp only [Hiss.cast_u64_u32_eq, Hiss.cast_u32_u64_eq, UInt64.toBitVec_or, UInt64.toBitVec_and,
    shl_u64_nat_bv, shr_u64_nat_bv, UInt64.toBitVec_ofNat]
  bv_decide

theorem bswap64_involutive (x : UInt64) : bswap64 (bswap64 x) = x := by
  unfold bswap64
  simp only [Id.run, pure, pack_u32_lo, pack_u32_hi, bswap32_involutive]
  exact pack_u64_split x

theorem bswap32_byte0 (x : UInt32) : (bswap32 x) &&& (0xFF : UInt32) = (x >>> (24 : UInt32)) &&& (0xFF : UInt32) := by
  apply uint32_ext_toBitVec
  have hsh : (x >>> (24 : UInt32)).toBitVec = x.toBitVec >>> 24 := by
    change x.toBitVec >>> ((24 : BitVec 32) % 32) = x.toBitVec >>> 24
    rw [BitVec.ushiftRight_eq']; rfl
  simp only [UInt32.toBitVec_and, bswap32_bv, hsh, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]
  bv_decide

theorem bswap32_byte3 (x : UInt32) : ((bswap32 x) >>> (24 : UInt32)) &&& (0xFF : UInt32) = x &&& (0xFF : UInt32) := by
  apply uint32_ext_toBitVec
  have hsh : ∀ y : UInt32, (y >>> (24 : UInt32)).toBitVec = y.toBitVec >>> 24 := fun y => by
    change y.toBitVec >>> ((24 : BitVec 32) % 32) = y.toBitVec >>> 24
    rw [BitVec.ushiftRight_eq']; rfl
  simp only [UInt32.toBitVec_and, hsh, bswap32_bv, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]
  bv_decide

-- PRNG & Lemire fast-range invariants

theorem splitmix64_advances_seed (seed : UInt64) :
    (splitmix64 seed).2 = seed + 0x9e3779b97f4a7c15 := by
  unfold splitmix64
  simp only [Id.run, pure]

private theorem nz_helper (p : UInt64 × UInt64) :
    (new_wyrand.match_1 (fun _ => Id Xoroshiro64StarStar) p fun w _h0 =>
      let _sm := _h0
      let lo := (Hiss.cast (w &&& 0xFFFFFFFF) : UInt32)
      let hi := (Hiss.cast (Hiss.shr w 32) : UInt32)
      if (lo == 0) && (hi == 0) then pure { s0 := 0x9E3779BB, s1 := hi }
      else pure { s0 := lo, s1 := hi }).run.s0 ≠ 0 ∨
    (new_wyrand.match_1 (fun _ => Id Xoroshiro64StarStar) p fun w _h0 =>
      let _sm := _h0
      let lo := (Hiss.cast (w &&& 0xFFFFFFFF) : UInt32)
      let hi := (Hiss.cast (Hiss.shr w 32) : UInt32)
      if (lo == 0) && (hi == 0) then pure { s0 := 0x9E3779BB, s1 := hi }
      else pure { s0 := lo, s1 := hi }).run.s1 ≠ 0 := by
  rcases p with ⟨w, _h0⟩
  dsimp only [new_wyrand.match_1, Id.run, pure]
  by_cases h1 : (Hiss.cast (w &&& 0xFFFFFFFF) : UInt32) = 0
  · by_cases h2 : (Hiss.cast (Hiss.shr w 32) : UInt32) = 0
    · left; simp only [h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte]; decide
    · right; simp only [h1, beq_self_eq_true, beq_eq_false_iff_ne.mpr h2,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact h2
  · left; simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]; exact h1

theorem new_xoroshiro64_star_star_nonzero (seed : UInt64) :
    let st := new_xoroshiro64_star_star seed
    st.s0 ≠ 0 ∨ st.s1 ≠ 0 := by
  exact nz_helper (splitmix64 seed)

private theorem id_pure {α : Type} (x : α) : Id.run (pure x) = x := rfl

theorem new_xoroshiro64_nonzero (seed : UInt64) :
    (new_xoroshiro64 seed).s0 ≠ 0 ∨ (new_xoroshiro64 seed).s1 ≠ 0 := by
  have heq : new_xoroshiro64 seed = new_xoroshiro64_star_star seed := by
    unfold new_xoroshiro64
    exact id_pure _
  rw [heq]
  exact new_xoroshiro64_star_star_nonzero seed

theorem fast_range_biased_u32_lt_range (word range : UInt32) (hr : 0 < range.toNat) :
    (fast_range_biased_u32 word range).toNat < range.toNat := by
  unfold fast_range_biased_u32
  simp only [Id.run, pure, Hiss.cast_u32_u64_eq, Hiss.cast_u64_u32_eq]
  have hw : word.toNat < 2 ^ 32 := word.toBitVec.isLt
  have hrlt : range.toNat < 2 ^ 32 := range.toBitVec.isLt
  have hm_lt : word.toNat * range.toNat < 2 ^ 64 := by
    calc word.toNat * range.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hw hrlt
      _ = 2 ^ 64 := by decide
  have hprod : ((UInt64.ofBitVec (word.toBitVec.setWidth 64)) *
      (UInt64.ofBitVec (range.toBitVec.setWidth 64))).toNat = word.toNat * range.toNat := by
    change ((word.toBitVec.setWidth 64).toNat * (range.toBitVec.setWidth 64).toNat) % 2 ^ 64 = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : word.toBitVec.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : range.toBitVec.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt hm_lt
  change ((Hiss.shr (UInt64.ofBitVec (word.toBitVec.setWidth 64) *
      UInt64.ofBitVec (range.toBitVec.setWidth 64)) 32).toBitVec.setWidth 32).toNat < range.toNat
  rw [BitVec.toNat_setWidth, shr_u64_nat_bv]
  change ((UInt64.ofBitVec (word.toBitVec.setWidth 64) *
      UInt64.ofBitVec (range.toBitVec.setWidth 64)).toNat >>> 32) % 2 ^ 32 < range.toNat
  rw [hprod, Nat.shiftRight_eq_div_pow]
  have hq_lt : (word.toNat * range.toNat) / 2 ^ 32 < range.toNat :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hw hr)
  rw [Nat.mod_eq_of_lt (by omega : (word.toNat * range.toNat) / 2 ^ 32 < 2 ^ 32)]
  exact hq_lt

theorem fast_range_biased_u32_zero_range (word : UInt32) :
    fast_range_biased_u32 word 0 = 0 := by
  apply uint32_ext_toBitVec
  unfold fast_range_biased_u32
  simp only [Id.run, pure, Hiss.cast_u32_u64_eq, Hiss.cast_u64_u32_eq,
    UInt32.toBitVec_ofBitVec, shr_u64_nat_bv]
  change (((word.toBitVec.setWidth 64) * 0) >>> 32).setWidth 32 = 0
  simp

-- xoroshiro64* step invariants (period preservation)

theorem next_star_u32_output (rng : Xoroshiro64StarStar) :
    (next_star_u32 rng).1 = rng.s0 * 0x9E3779BB := by
  unfold next_star_u32
  simp only [Id.run, pure]

theorem next_star_u32_zero_fixed :
    (next_star_u32 { s0 := 0, s1 := 0 }).2 = { s0 := 0, s1 := 0 } := by
  decide

theorem next_star_u32_preserves_nonzero (rng : Xoroshiro64StarStar)
    (h : rng.s0 ≠ 0 ∨ rng.s1 ≠ 0) :
    let st := (next_star_u32 rng).2
    st.s0 ≠ 0 ∨ st.s1 ≠ 0 := by
  intro st
  change ((Gen.Random.rotl32 rng.s0 26 ^^^ (rng.s1 ^^^ rng.s0)) ^^^
      Hiss.shl (rng.s1 ^^^ rng.s0) 9) ≠ 0 ∨
    Gen.Random.rotl32 (rng.s1 ^^^ rng.s0) 13 ≠ 0
  unfold Gen.Random.rotl32
  have hbv :
      (((rng.s0.toBitVec <<< ((26#32 &&& 31#32) % 32) |||
          rng.s0.toBitVec >>> (((0#32 - 26#32) &&& 31#32) % 32)) ^^^
        (rng.s1.toBitVec ^^^ rng.s0.toBitVec)) ^^^
        ((rng.s1.toBitVec ^^^ rng.s0.toBitVec) <<< (9#32 % 32))) = 0#32 →
      ((rng.s1.toBitVec ^^^ rng.s0.toBitVec) <<< ((13#32 &&& 31#32) % 32) |||
        (rng.s1.toBitVec ^^^ rng.s0.toBitVec) >>> (((0#32 - 13#32) &&& 31#32) % 32)) = 0#32 →
      rng.s0.toBitVec = 0#32 ∧ rng.s1.toBitVec = 0#32 := by
    bv_decide
  by_cases hs0 :
      ((Gen.Random.rotl32 rng.s0 26 ^^^ (rng.s1 ^^^ rng.s0)) ^^^
        Hiss.shl (rng.s1 ^^^ rng.s0) 9) = 0
  · right
    intro hs1
    have h0' :
        (((rng.s0.toBitVec <<< ((26#32 &&& 31#32) % 32) |||
            rng.s0.toBitVec >>> (((0#32 - 26#32) &&& 31#32) % 32)) ^^^
          (rng.s1.toBitVec ^^^ rng.s0.toBitVec)) ^^^
          ((rng.s1.toBitVec ^^^ rng.s0.toBitVec) <<< (9#32 % 32))) = 0#32 := by
      have := congrArg UInt32.toBitVec hs0
      unfold Gen.Random.rotl32 at this
      simp only [Id.run, pure, UInt32.toBitVec_xor, UInt32.toBitVec_or,
        shl_u32_u32_bv, shr_u32_u32_bv, shl_u32_nat_bv, UInt32.toBitVec_and,
        UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat] at this
      exact this
    have h1' :
        ((rng.s1.toBitVec ^^^ rng.s0.toBitVec) <<< ((13#32 &&& 31#32) % 32) |||
          (rng.s1.toBitVec ^^^ rng.s0.toBitVec) >>> (((0#32 - 13#32) &&& 31#32) % 32)) = 0#32 := by
      have := congrArg UInt32.toBitVec hs1
      simpa only [Id.run, pure, UInt32.toBitVec_xor, UInt32.toBitVec_or,
        shl_u32_u32_bv, shr_u32_u32_bv, UInt32.toBitVec_and,
        UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat] using this
    obtain ⟨hz0, hz1⟩ := hbv h0' h1'
    rcases h with hne | hne
    · exact hne (uint32_ext_toBitVec hz0)
    · exact hne (uint32_ext_toBitVec hz1)
  · left; exact hs0

-- Byte CRLF scanner invariants (bounded loop via hiss --bounded-loops)

theorem find_crlf_empty : find_crlf #[] = .ok (-1) := by
  decide

theorem find_crlf_single (b : UInt8) : find_crlf #[b] = .ok (-1) := by
  unfold find_crlf
  have hsz : #[b].size = 1 := by simp
  rw [Hiss.len, hsz]
  rfl

theorem find_crlf_pair (a b : UInt8) :
    find_crlf #[a, b] = .ok (if a == 13 && b == 10 then 0 else -1) := by
  unfold find_crlf
  have hlen : Hiss.len (#[a, b] : Array UInt8) = 2 := by simp [Hiss.len]
  have hg0 : Hiss.get (#[a, b] : Array UInt8) 0 = .ok a := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg1 : Hiss.get (#[a, b] : Array UInt8) 1 = .ok b := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hfor : ∀ {β : Type} (n : Nat) (init : β) (f : Nat → β → Hiss.Res (ForInStep β)),
      (forIn [:n] init f : Hiss.Res β) = forIn (List.range' 0 n) init f := by
    intro β n init f
    have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := Hiss.Res) (r := [:n]) (init := init) (f := f)
    simp [Std.Legacy.Range.size] at h ⊢
  simp only [hlen, hfor, show Hiss.rangeCount 0 2 = 2 by decide,
    show (2 : Int64) ≥ 2 by decide, decide_true, Bool.not_true,
    List.range', List.forIn_cons, List.forIn_nil,
    Int64.zero_add, Bind.bind, Except.bind, Pure.pure, Except.pure, hg0]
  by_cases ha : a = 13
  · subst ha
    simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, hg1]
    by_cases hb : b = 10
    · subst hb; decide
    · simp [beq_eq_false_iff_ne.mpr hb]
  · simp [beq_eq_false_iff_ne.mpr ha]

end GoslingProofs.BitsRandomProps
