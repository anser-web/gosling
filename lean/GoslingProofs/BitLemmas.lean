-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Hiss

/-!
`BitVec`-level bridge lemmas for `Hiss` shifts and casts so `bv_decide` sees
concrete literal shifts rather than opaque `UInt32.ofNat` / `UInt64.ofNat` terms.
-/

namespace GoslingProofs.BitLemmas

open Hiss

theorem uint32_ext_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.toNat_inj.mp h

theorem uint64_ext_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.toNat_inj.mp h

theorem uint8_ext_toBitVec {a b : UInt8} (h : a.toBitVec = b.toBitVec) : a = b :=
  UInt8.eq_of_toBitVec_eq h

theorem uint16_ext_toBitVec {a b : UInt16} (h : a.toBitVec = b.toBitVec) : a = b :=
  UInt16.eq_of_toBitVec_eq h

theorem uint32_ext_toBitVec {a b : UInt32} (h : a.toBitVec = b.toBitVec) : a = b :=
  UInt32.eq_of_toBitVec_eq h

theorem uint64_ext_toBitVec {a b : UInt64} (h : a.toBitVec = b.toBitVec) : a = b :=
  UInt64.eq_of_toBitVec_eq h

theorem int32_ext_toInt {a b : Int32} (h : a.toInt = b.toInt) : a = b :=
  Int32.toBitVec_inj.mp (BitVec.eq_of_toInt_eq h)

theorem int64_ext_toInt {a b : Int64} (h : a.toInt = b.toInt) : a = b :=
  Int64.toBitVec_inj.mp (BitVec.eq_of_toInt_eq h)

theorem shr_u32_nat_bv (x : UInt32) (n : Nat) :
    (Hiss.shr x n).toBitVec = x.toBitVec >>> (n % 32) := by
  rw [Hiss.shr_u32_nat_eq]
  change (x.toBitVec >>> ((UInt32.ofNat (n % 32)).toBitVec % 32)) = x.toBitVec >>> (n % 32)
  have hm : ((UInt32.ofNat (n % 32)).toBitVec % 32).toNat = n % 32 := by
    change ((n % 32) % 2 ^ 32) % 32 = n % 32
    omega
  rw [BitVec.ushiftRight_eq', hm]

theorem shl_u32_nat_bv (x : UInt32) (n : Nat) :
    (Hiss.shl x n).toBitVec = x.toBitVec <<< (n % 32) := by
  rw [Hiss.shl_u32_nat_eq]
  change (x.toBitVec <<< ((UInt32.ofNat (n % 32)).toBitVec % 32)) = x.toBitVec <<< (n % 32)
  have hm : ((UInt32.ofNat (n % 32)).toBitVec % 32).toNat = n % 32 := by
    change ((n % 32) % 2 ^ 32) % 32 = n % 32
    omega
  rw [BitVec.shiftLeft_eq', hm]

theorem shr_u64_nat_bv (x : UInt64) (n : Nat) :
    (Hiss.shr x n).toBitVec = x.toBitVec >>> (n % 64) := by
  rw [Hiss.shr_u64_nat_eq]
  change (x.toBitVec >>> ((UInt64.ofNat (n % 64)).toBitVec % 64)) = x.toBitVec >>> (n % 64)
  have hm : ((UInt64.ofNat (n % 64)).toBitVec % 64).toNat = n % 64 := by
    change ((n % 64) % 2 ^ 64) % 64 = n % 64
    omega
  rw [BitVec.ushiftRight_eq', hm]

theorem shl_u64_nat_bv (x : UInt64) (n : Nat) :
    (Hiss.shl x n).toBitVec = x.toBitVec <<< (n % 64) := by
  rw [Hiss.shl_u64_nat_eq]
  change (x.toBitVec <<< ((UInt64.ofNat (n % 64)).toBitVec % 64)) = x.toBitVec <<< (n % 64)
  have hm : ((UInt64.ofNat (n % 64)).toBitVec % 64).toNat = n % 64 := by
    change ((n % 64) % 2 ^ 64) % 64 = n % 64
    omega
  rw [BitVec.shiftLeft_eq', hm]

theorem shl_u32_u32_bv (x b : UInt32) :
    (Hiss.shl x b).toBitVec = x.toBitVec <<< (b.toBitVec % 32) := by
  have h1 : Hiss.shl x b = Hiss.shl x b.toNat := rfl
  rw [h1, shl_u32_nat_bv, BitVec.shiftLeft_eq']
  have hm : (b.toBitVec % 32).toNat = b.toNat % 32 := by
    rw [BitVec.toNat_umod]; rfl
  rw [hm]

theorem shr_u32_u32_bv (x b : UInt32) :
    (Hiss.shr x b).toBitVec = x.toBitVec >>> (b.toBitVec % 32) := by
  have h1 : Hiss.shr x b = Hiss.shr x b.toNat := rfl
  rw [h1, shr_u32_nat_bv, BitVec.ushiftRight_eq']
  have hm : (b.toBitVec % 32).toNat = b.toNat % 32 := by
    rw [BitVec.toNat_umod]; rfl
  rw [hm]

theorem shl_u64_u64_bv (x b : UInt64) :
    (Hiss.shl x b).toBitVec = x.toBitVec <<< (b.toBitVec % 64) := by
  have h1 : Hiss.shl x b = Hiss.shl x b.toNat := rfl
  rw [h1, shl_u64_nat_bv, BitVec.shiftLeft_eq']
  have hm : (b.toBitVec % 64).toNat = b.toNat % 64 := by
    rw [BitVec.toNat_umod]; rfl
  rw [hm]

theorem shr_u64_u64_bv (x b : UInt64) :
    (Hiss.shr x b).toBitVec = x.toBitVec >>> (b.toBitVec % 64) := by
  have h1 : Hiss.shr x b = Hiss.shr x b.toNat := rfl
  rw [h1, shr_u64_nat_bv, BitVec.ushiftRight_eq']
  have hm : (b.toBitVec % 64).toNat = b.toNat % 64 := by
    rw [BitVec.toNat_umod]; rfl
  rw [hm]

theorem shl_u8_nat_bv (x : UInt8) (n : Nat) :
    (Hiss.shl x n).toBitVec = x.toBitVec <<< (n % 8) := by
  change BitVec.ofInt 8 ((x.toNat : Int) * ((2 ^ ((n : Int).emod (8 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< (n % 8)
  have he : ((n : Int).emod (8 : Nat)).toNat = n % 8 := by
    change ((n : Int) % (8 : Int)).toNat = n % 8; omega
  rw [he, ← Int.natCast_mul, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem shr_u16_nat_bv (x : UInt16) (n : Nat) :
    (Hiss.shr x n).toBitVec = x.toBitVec >>> (n % 16) := by
  change BitVec.ofInt 16 (Int.fdiv (x.toNat : Int) ((2 ^ ((n : Int).emod (16 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec >>> (n % 16)
  have he : ((n : Int).emod (16 : Nat)).toNat = n % 16 := by
    change ((n : Int) % (16 : Int)).toNat = n % 16; omega
  have hf : Int.fdiv (x.toNat : Int) ((2 ^ (n % 16) : Nat) : Int) = ((x.toNat / 2 ^ (n % 16) : Nat) : Int) := by
    cases hx : x.toNat with
    | zero => simp [Int.fdiv]
    | succ k => simp [Int.fdiv]
  rw [he, hf, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat / 2 ^ (n % 16) < 2 ^ 16 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toBitVec.isLt
  simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]

theorem shl_u16_nat_bv (x : UInt16) (n : Nat) :
    (Hiss.shl x n).toBitVec = x.toBitVec <<< (n % 16) := by
  change BitVec.ofInt 16 ((x.toNat : Int) * ((2 ^ ((n : Int).emod (16 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< (n % 16)
  have he : ((n : Int).emod (16 : Nat)).toNat = n % 16 := by
    change ((n : Int) % (16 : Int)).toNat = n % 16; omega
  rw [he, ← Int.natCast_mul, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem shr_i64_63_bv (x : Int64) :
    (Hiss.shr x 63).toBitVec = x.toBitVec.sshiftRight 63 := by
  change BitVec.ofInt 64 (Int.fdiv x.toBitVec.toInt (2 ^ 63 : Nat)) = x.toBitVec.sshiftRight 63
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sshiftRight]
  have h1 := x.toBitVec.toInt_lt
  have h2 := x.toBitVec.le_toInt
  have hdiv : Int.fdiv x.toBitVec.toInt (2 ^ 63 : Nat) = x.toBitVec.toInt / (2 ^ 63 : Int) := by
    exact Int.fdiv_eq_ediv_of_nonneg x.toBitVec.toInt (by omega)
  rw [hdiv]
  change Int.bmod (x.toBitVec.toInt / (2 ^ 63 : Int)) (2 ^ 64) = x.toBitVec.toInt >>> 63
  rw [Int.shiftRight_eq_div_pow]
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem shr_u32_31_bv (x : UInt32) : (Hiss.shr x 31).toBitVec = x.toBitVec >>> 31 :=
  shr_u32_nat_bv x 31

theorem shr_u64_63_bv (x : UInt64) : (Hiss.shr x 63).toBitVec = x.toBitVec >>> 63 :=
  shr_u64_nat_bv x 63

theorem cast_u8_u64_toNat (x : UInt8) : (Hiss.cast x : UInt64).toNat = x.toNat := by
  rw [Hiss.cast_u8_u64_eq]
  change (x.toBitVec.setWidth 64).toNat = x.toBitVec.toNat
  rw [BitVec.toNat_setWidth]
  have := x.toBitVec.isLt
  omega

theorem cast_u32_u64_toNat (x : UInt32) : (Hiss.cast x : UInt64).toNat = x.toNat := by
  rw [Hiss.cast_u32_u64_eq]
  change (x.toBitVec.setWidth 64).toNat = x.toBitVec.toNat
  rw [BitVec.toNat_setWidth]
  have := x.toBitVec.isLt
  omega

theorem bmod32_eq {x : Int} (h1 : -(2 ^ 31 : Int) ≤ x) (h2 : x < 2 ^ 31) :
    Int.bmod x (2 ^ 32) = x := by
  unfold Int.bmod
  have hm : x % (2 ^ 32 : Int) = if 0 ≤ x then x else x + 2 ^ 32 := by
    by_cases hn : 0 ≤ x
    · rw [ite_eq_left hn]; omega
    · rw [ite_eq_right hn]; omega
  rw [show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) by decide, hm]
  by_cases hn : 0 ≤ x
  · rw [ite_eq_left hn, ite_eq_left (by omega)]
  · rw [ite_eq_right hn, ite_eq_right (by omega)]; omega

theorem bmod64_eq {x : Int} (h1 : -(2 ^ 63 : Int) ≤ x) (h2 : x < 2 ^ 63) :
    Int.bmod x (2 ^ 64) = x := by
  unfold Int.bmod
  have hm : x % (2 ^ 64 : Int) = if 0 ≤ x then x else x + 2 ^ 64 := by
    by_cases hn : 0 ≤ x
    · rw [ite_eq_left hn]; omega
    · rw [ite_eq_right hn]; omega
  rw [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by decide, hm]
  by_cases hn : 0 ≤ x
  · rw [ite_eq_left hn, ite_eq_left (by omega)]
  · rw [ite_eq_right hn, ite_eq_right (by omega)]; omega

theorem bmod32_min : Int.bmod (2 ^ 31 : Int) (2 ^ 32) = -(2 ^ 31 : Int) := by decide
theorem bmod64_min : Int.bmod (2 ^ 63 : Int) (2 ^ 64) = -(2 ^ 63 : Int) := by decide

theorem toInt_eq_toNat_of_lt32 {x : BitVec 32} (h : x.toNat < 2 ^ 31) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_bmod]
  exact bmod32_eq (by omega) (by omega)

theorem toInt_eq_toNat_of_lt64 {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_bmod]
  exact bmod64_eq (by omega) (by omega)

end GoslingProofs.BitLemmas
