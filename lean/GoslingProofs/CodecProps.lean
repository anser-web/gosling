-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Leb128
import GoslingProofs.Gen.Bits
import GoslingProofs.Gen.Bytes
import GoslingProofs.Gen.Decode
import GoslingProofs.Gen.Types
import GoslingProofs.Gen.Random

namespace GoslingProofs.CodecProps

open GoslingProofs.BitLemmas

-- LEB128 decoder invariants (W3C WebAssembly Core Spec Section 5.2.2)

theorem decode_uleb_oob_neg (data : Array UInt8) (cursor max_bytes : Int64) (last_forbid : UInt8)
    (h : cursor < 0) :
    Gen.Leb128.decode_uleb data cursor max_bytes last_forbid = .ok (0, false, cursor) := by
  unfold Gen.Leb128.decode_uleb
  have hn : ¬ (cursor ≥ 0) := fun hg => absurd h (by
    have h1 := Int64.le_iff_toInt_le.mp hg
    have h2 := Int64.lt_iff_toInt_lt.mp h
    omega)
  simp [hn, pure, Except.pure]

theorem decode_uleb_oob_past_end (data : Array UInt8) (cursor max_bytes : Int64) (last_forbid : UInt8)
    (h : ¬ cursor < Hiss.len data) :
    Gen.Leb128.decode_uleb data cursor max_bytes last_forbid = .ok (0, false, cursor) := by
  unfold Gen.Leb128.decode_uleb
  simp [h, pure, Except.pure]

theorem decode_uleb_single_byte (data : Array UInt8) (cursor max_bytes : Int64) (last_forbid : UInt8)
    (hdata : data.size < 2 ^ 63)
    (h0 : 0 ≤ cursor.toInt) (hlt : cursor.toInt.toNat < data.size)
    (hb : (data[cursor.toInt.toNat] &&& 0x80) = 0) :
    Gen.Leb128.decode_uleb data cursor max_bytes last_forbid =
      .ok ((Hiss.cast data[cursor.toInt.toNat] : UInt64), true, cursor + 1) := by
  unfold Gen.Leb128.decode_uleb
  have hge : cursor ≥ 0 := Int64.le_iff_toInt_le.mpr h0
  have hlt' : cursor < Hiss.len data := by
    rw [Int64.lt_iff_toInt_lt, Hiss.len, Hiss.int64_toInt_ofNat_lt hdata]; omega
  have hidx : cursor.toNatClampNeg = cursor.toInt.toNat := by
    rw [Int64.toNatClampNeg]
  have hb' : (data[cursor.toNatClampNeg]'(by rw [hidx]; exact hlt)) &&& 0x80 = 0 := by
    have : data[cursor.toNatClampNeg]'(by rw [hidx]; exact hlt) = data[cursor.toInt.toNat] := by
      congr 1
    rw [this]; exact hb
  simp [hge, hlt', Hiss.get_of_bounds data cursor h0 hlt, hb', pure, Except.pure, bind, Except.bind]

theorem decode_u32_leb_single_byte (b : UInt8) (hb : b < 0x80) :
    Gen.Leb128.decode_u32_leb #[b] 0 = .ok ((Hiss.cast b : UInt32), true, 1) := by
  unfold Gen.Leb128.decode_u32_leb
  have hmask : b &&& 0x80 = 0 := by
    apply uint8_ext_toBitVec
    have hlt : b.toBitVec.ult 0x80 = true := BitVec.ult_iff_toNat_lt.mpr hb
    bv_decide
  have h := decode_uleb_single_byte #[b] 0 5 0xF0 (by simp) (by decide)
    (show (0 : Int64).toInt.toNat < #[b].size by simp) hmask
  dsimp only
  rw [h]
  simp only [bind, Except.bind, pure, Except.pure, Hiss.cast_u64_u32_eq, Hiss.cast_u8_u64_eq,
    Hiss.cast_u8_u32_eq]
  change Except.ok (UInt32.ofBitVec ((b.toBitVec.setWidth 64).setWidth 32), true, (1 : Int64)) = _
  apply congrArg (fun v => Except.ok (v, true, (1 : Int64)))
  apply uint32_ext_toBitVec
  bv_decide

theorem decode_i32_leb_single_pos (b : UInt8) (hb : b < 0x40) :
    Gen.Leb128.decode_i32_leb #[b] 0 = .ok ((Hiss.cast b : Int32), true, 1) := by
  unfold Gen.Leb128.decode_i32_leb Gen.Leb128.decode_sleb
  have hm80 : b &&& 0x80 = 0 := by
    apply uint8_ext_toBitVec
    have hlt : b.toBitVec.ult 0x40 = true := BitVec.ult_iff_toNat_lt.mpr hb
    bv_decide
  have hm40 : b &&& 0x40 = 0 := by
    apply uint8_ext_toBitVec
    have hlt : b.toBitVec.ult 0x40 = true := BitVec.ult_iff_toNat_lt.mpr hb
    bv_decide
  have hg0 : Hiss.get #[b] 0 = .ok b := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  simp only [Hiss.len, hg0, hm80, hm40, bind, Except.bind, pure, Except.pure,
    Hiss.cast_u8_u64_eq, Hiss.cast_u64_i64_eq, Hiss.cast_i64_i32_eq]
  simp only [show (0 : Int64) ≥ 0 by decide, show (0 : Int64) < Int64.ofNat #[b].size by simp,
    ↓reduceIte, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true]
  apply congrArg (fun v => Except.ok (v, true, (1 : Int64)))
  apply Int32.toBitVec_inj.mp
  dsimp only
  have hcb64 : (Hiss.cast b : Int64).toBitVec = b.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 64 (b.toNat : Int)).toNat = (b.toBitVec.setWidth 64).toNat
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; rfl
  have hcb32 : (Hiss.cast b : Int32).toBitVec = b.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 32 (b.toNat : Int)).toNat = (b.toBitVec.setWidth 32).toNat
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; rfl
  rw [Int32.toBitVec_ofBitVec, hcb64, hcb32]
  bv_decide

theorem decode_i32_leb_single_neg (b : UInt8) (hlo : 0x40 ≤ b) (hhi : b < 0x80) :
    (Gen.Leb128.decode_i32_leb #[b] 0) =
      .ok (Int32.ofBitVec (b.toBitVec.setWidth 32 ||| 0xFFFFFF80), true, 1) := by
  unfold Gen.Leb128.decode_i32_leb Gen.Leb128.decode_sleb
  have h1 : (0x40 : BitVec 8).ule b.toBitVec = true := BitVec.ule_iff_toNat_le.mpr hlo
  have h2 : b.toBitVec.ult 0x80 = true := BitVec.ult_iff_toNat_lt.mpr hhi
  have hm80 : b &&& 0x80 = 0 := by apply uint8_ext_toBitVec; bv_decide
  have hm40 : (b &&& 0x40 != 0) = true := by
    rw [bne_iff_ne]; intro hz
    have hbz := congrArg UInt8.toBitVec hz
    bv_decide
  have hg0 : Hiss.get #[b] 0 = .ok b := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  simp only [Hiss.len, hg0, hm80, hm40, bind, Except.bind, pure, Except.pure,
    Hiss.cast_u8_u64_eq, Hiss.cast_u64_i64_eq, Hiss.cast_i64_i32_eq,
    show (0 : Int64) ≥ 0 by decide, show (0 : Int64) < Int64.ofNat #[b].size by simp,
    ↓reduceIte, beq_self_eq_true]
  apply congrArg (fun v => Except.ok (v, true, (1 : Int64)))
  apply Int32.toBitVec_inj.mp
  bv_decide

theorem decode_u32_leb_2byte_exact (b0 b1 : UInt8) (h0 : 0x80 ≤ b0) (h1 : b1 < 0x80) :
    Gen.Leb128.decode_u32_leb #[b0, b1] 0 =
      .ok (UInt32.ofBitVec (((b0 &&& 0x7F).toBitVec.setWidth 32) |||
        ((b1.toBitVec.setWidth 32) <<< 7)), true, 2) := by
  have hm0 : (b0 &&& 0x80 == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro hz
    have hbz := congrArg UInt8.toBitVec hz
    have hge : (0x80 : BitVec 8).ule b0.toBitVec = true := BitVec.ule_iff_toNat_le.mpr h0
    bv_decide
  have hm1 : b1 &&& 0x80 = 0 := by
    apply uint8_ext_toBitVec
    have hlt : b1.toBitVec.ult 0x80 = true := BitVec.ult_iff_toNat_lt.mpr h1
    bv_decide
  have hm1_7f : b1 &&& 0x7F = b1 := by
    apply uint8_ext_toBitVec
    have hlt : b1.toBitVec.ult 0x80 = true := BitVec.ult_iff_toNat_lt.mpr h1
    bv_decide
  have hg0 : Hiss.get #[b0, b1] 0 = .ok b0 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hsz : #[b0, b1].size = 2 := by simp
  have hsl : Hiss.slice #[b0, b1] (0 + 1) 2 = .ok #[b1] := by
    rw [Hiss.slice_of_bounds _ _ _ (by decide) (by decide) (by simp)]; rfl
  have hfor : ∀ (x : UInt8)
      (init : Option (UInt64 × Bool × Int64) × Int64 × UInt64 × UInt32)
      (f : (UInt8 × Nat) → (Option (UInt64 × Bool × Int64) × Int64 × UInt64 × UInt32) →
        Hiss.Res (ForInStep (Option (UInt64 × Bool × Int64) × Int64 × UInt64 × UInt32))),
      (forIn #[x].zipIdx init f : Hiss.Res _) =
        f (x, 0) init >>= fun step => match step with | .done r | .yield r => pure r := by
    intro x init f
    change (forIn ([(x, 0)] : List (UInt8 × Nat)) init f : Hiss.Res _) = _
    simp only [List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    cases f (x, 0) init with
    | error e => rfl
    | ok s => cases s <;> rfl
  unfold Gen.Leb128.decode_u32_leb Gen.Leb128.decode_uleb
  simp only [Hiss.len, hg0, hsz, show Hiss.min (0 + 1 + 5 - 1) (Int64.ofNat 2) = 2 by decide,
    show (0 : Int64) ≥ 0 by decide, show (0 : Int64) < Int64.ofNat 2 by decide,
    show (0 + 1 : Int64) ≥ 0 by decide, show (0 + 1 : Int64) ≤ 2 by decide,
    show (2 : Int64) ≤ Int64.ofNat 2 by decide,
    hsl, hm0, Bool.and_self, decide_true, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true, bind, Except.bind, pure, Except.pure, hfor,
    Hiss.cast_u8_u64_eq, Hiss.cast_u64_u32_eq]
  rw [ite_eq_right (by
    simp only [Bool.and_eq_true, show (Int64.ofNat 0 + 2 == 5) = false by decide,
      Bool.false_eq_true, false_and, not_false_eq_true])]
  simp only [hm1, hm1_7f, beq_self_eq_true, ↓reduceIte,
    show ((0 : Int64) + 1 + Int64.ofNat 0 + 1) = 2 by decide,
    Hiss.shl_u64_u32_eq,
    show (UInt64.ofNat ((7 : UInt32).toNat % 64)) = 7 by decide]
  apply congrArg (fun v => Except.ok (v, true, (2 : Int64)))
  apply uint32_ext_toBitVec
  have hsh7 : ∀ y : UInt64, (y <<< (7 : UInt64)).toBitVec = y.toBitVec <<< 7 := fun y => by
    change y.toBitVec <<< ((7 : BitVec 64) % 64) = y.toBitVec <<< 7
    rw [BitVec.shiftLeft_eq']; rfl
  simp only [UInt64.toBitVec_or, hsh7]
  bv_decide

-- W3C WebAssembly LEB128 boundary and overflow vectors
theorem decode_u32_leb_max :
    Gen.Leb128.decode_u32_leb #[0xFF, 0xFF, 0xFF, 0xFF, 0x0F] 0 = .ok (0xFFFFFFFF, true, 5) := by
  decide

theorem decode_u32_leb_overflow_bits :
    Gen.Leb128.decode_u32_leb #[0x80, 0x80, 0x80, 0x80, 0x10] 0 = .ok (0, false, 0) := by
  decide

theorem decode_u32_leb_too_long :
    Gen.Leb128.decode_u32_leb #[0x80, 0x80, 0x80, 0x80, 0x80, 0x00] 0 = .ok (0, false, 0) := by
  decide

theorem decode_u32_leb_truncated :
    Gen.Leb128.decode_u32_leb #[0x80, 0x80] 0 = .ok (0, false, 0) := by
  decide

theorem decode_i32_leb_min :
    Gen.Leb128.decode_i32_leb #[0x80, 0x80, 0x80, 0x80, 0x78] 0 = .ok (Int32.minValue, true, 5) := by
  decide

theorem decode_i32_leb_max :
    Gen.Leb128.decode_i32_leb #[0xFF, 0xFF, 0xFF, 0xFF, 0x07] 0 = .ok (2147483647, true, 5) := by
  decide

theorem decode_i32_leb_bad_pos_signext :
    Gen.Leb128.decode_i32_leb #[0x80, 0x80, 0x80, 0x80, 0x08] 0 = .ok (0, false, 0) := by
  decide

theorem decode_i32_leb_bad_neg_signext :
    Gen.Leb128.decode_i32_leb #[0xFF, 0xFF, 0xFF, 0xFF, 0x77] 0 = .ok (0, false, 0) := by
  decide

theorem decode_u64_leb_max :
    Gen.Leb128.decode_u64_leb
      #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01] 0 =
      .ok (0xFFFFFFFFFFFFFFFF, true, 10) := by
  decide

theorem decode_u64_leb_overflow :
    Gen.Leb128.decode_u64_leb
      #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02] 0 =
      .ok (0, false, 0) := by
  decide

theorem decode_i64_leb_min :
    Gen.Leb128.decode_i64_leb
      #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7F] 0 =
      .ok (Int64.minValue, true, 10) := by
  decide

theorem decode_i64_leb_max :
    Gen.Leb128.decode_i64_leb
      #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x00] 0 =
      .ok (9223372036854775807, true, 10) := by
  decide

theorem decode_i64_leb_bad_signext :
    Gen.Leb128.decode_i64_leb
      #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01] 0 =
      .ok (0, false, 0) := by
  decide

theorem decode_i64_leb_neg_one :
    Gen.Leb128.decode_i64_leb #[0x7F] 0 = .ok (-1, true, 1) := by
  decide

-- Endian readers & bswap duality (core/math/bits.goose)

theorem read_le_be_u16_bswap (b0 b1 : UInt8) :
    Gen.Bits.bswap16 <$> Gen.Bits.read_le_u16 #[b0, b1] 0 =
      Gen.Bits.read_be_u16 #[b0, b1] 0 := by
  unfold Gen.Bits.read_le_u16 Gen.Bits.read_be_u16 Gen.Bits.bswap16
  have h1 : Hiss.slice #[b0, b1] 0 (0 + 2) = .ok #[b0, b1] := by
    rw [Hiss.slice_of_bounds _ _ _ (by decide) (by decide) (by simp)]; rfl
  simp only [h1, Id.run, pure, bind, Except.bind, Functor.map, Except.map, Hiss.cast_u8_u16_eq]
  have hg0 : Hiss.get #[b0, b1] 0 = .ok b0 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg1 : Hiss.get #[b0, b1] 1 = .ok b1 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  simp only [hg0, hg1]
  apply congrArg Except.ok
  apply uint16_ext_toBitVec
  simp only [UInt16.toBitVec_or, shl_u16_nat_bv, shr_u16_nat_bv]
  bv_decide

private theorem bswap32_le_eq_be (a0 a1 a2 a3 : UInt8) :
    let le (x0 x1 x2 x3 : UInt8) : UInt32 :=
      (Hiss.cast x0 : UInt32) ||| Hiss.shl (Hiss.cast x1 : UInt32) 8 |||
        Hiss.shl (Hiss.cast x2 : UInt32) 16 ||| Hiss.shl (Hiss.cast x3 : UInt32) 24
    let be (x0 x1 x2 x3 : UInt8) : UInt32 :=
      Hiss.shl (Hiss.cast x0 : UInt32) 24 ||| Hiss.shl (Hiss.cast x1 : UInt32) 16 |||
        Hiss.shl (Hiss.cast x2 : UInt32) 8 ||| (Hiss.cast x3 : UInt32)
    Gen.Bits.bswap32 (le a0 a1 a2 a3) = be a0 a1 a2 a3 := by
  apply uint32_ext_toBitVec
  unfold Gen.Bits.bswap32
  simp only [Id.run, pure, UInt32.toBitVec_or, UInt32.toBitVec_and, shl_u32_nat_bv,
    shr_u32_nat_bv, Hiss.cast_u8_u32_eq, UInt32.toBitVec_ofNat]
  bv_decide

theorem read_le_be_u32_bswap (b0 b1 b2 b3 : UInt8) :
    Gen.Bits.bswap32 <$> Gen.Bits.read_le_u32 #[b0, b1, b2, b3] 0 =
      Gen.Bits.read_be_u32 #[b0, b1, b2, b3] 0 := by
  unfold Gen.Bits.read_le_u32 Gen.Bits.read_be_u32
  have h1 : Hiss.slice #[b0, b1, b2, b3] 0 (0 + 4) = .ok #[b0, b1, b2, b3] := by
    rw [Hiss.slice_of_bounds _ _ _ (by decide) (by decide) (by simp)]; rfl
  have hg0 : Hiss.get #[b0, b1, b2, b3] 0 = .ok b0 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg1 : Hiss.get #[b0, b1, b2, b3] 1 = .ok b1 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg2 : Hiss.get #[b0, b1, b2, b3] 2 = .ok b2 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg3 : Hiss.get #[b0, b1, b2, b3] 3 = .ok b3 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  rw [h1]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]
  rw [hg0, hg1, hg2, hg3]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]
  exact congrArg Except.ok (bswap32_le_eq_be b0 b1 b2 b3)

theorem read_le_be_u64_bswap (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Gen.Bits.bswap64 <$> Gen.Bits.read_le_u64 #[b0, b1, b2, b3, b4, b5, b6, b7] 0 =
      Gen.Bits.read_be_u64 #[b0, b1, b2, b3, b4, b5, b6, b7] 0 := by
  have h1 : Hiss.slice #[b0, b1, b2, b3, b4, b5, b6, b7] 0 (0 + 8) =
      .ok #[b0, b1, b2, b3, b4, b5, b6, b7] := by
    rw [Hiss.slice_of_bounds _ _ _ (by decide) (by decide) (by simp)]; rfl
  have hg0 : Hiss.get #[b0, b1, b2, b3, b4, b5, b6, b7] 0 = .ok b0 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg1 : Hiss.get #[b0, b1, b2, b3, b4, b5, b6, b7] 1 = .ok b1 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg2 : Hiss.get #[b0, b1, b2, b3, b4, b5, b6, b7] 2 = .ok b2 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg3 : Hiss.get #[b0, b1, b2, b3, b4, b5, b6, b7] 3 = .ok b3 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg4 : Hiss.get #[b0, b1, b2, b3, b4, b5, b6, b7] 4 = .ok b4 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg5 : Hiss.get #[b0, b1, b2, b3, b4, b5, b6, b7] 5 = .ok b5 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg6 : Hiss.get #[b0, b1, b2, b3, b4, b5, b6, b7] 6 = .ok b6 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg7 : Hiss.get #[b0, b1, b2, b3, b4, b5, b6, b7] 7 = .ok b7 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hsplit_le : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : UInt8,
      let w : UInt64 :=
        (Hiss.cast a0 : UInt64) ||| Hiss.shl (Hiss.cast a1 : UInt64) 8 |||
          Hiss.shl (Hiss.cast a2 : UInt64) 16 ||| Hiss.shl (Hiss.cast a3 : UInt64) 24 |||
          Hiss.shl (Hiss.cast a4 : UInt64) 32 ||| Hiss.shl (Hiss.cast a5 : UInt64) 40 |||
          Hiss.shl (Hiss.cast a6 : UInt64) 48 ||| Hiss.shl (Hiss.cast a7 : UInt64) 56
      let le (x0 x1 x2 x3 : UInt8) : UInt32 :=
        (Hiss.cast x0 : UInt32) ||| Hiss.shl (Hiss.cast x1 : UInt32) 8 |||
          Hiss.shl (Hiss.cast x2 : UInt32) 16 ||| Hiss.shl (Hiss.cast x3 : UInt32) 24
      (Hiss.cast (w &&& 0xFFFFFFFF) : UInt32) = le a0 a1 a2 a3 ∧
        (Hiss.cast (Hiss.shr w 32) : UInt32) = le a4 a5 a6 a7 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    constructor <;> (
      apply uint32_ext_toBitVec
      simp only [Hiss.cast_u64_u32_eq, Hiss.cast_u8_u64_eq, Hiss.cast_u8_u32_eq,
        UInt64.toBitVec_and, UInt64.toBitVec_or, UInt32.toBitVec_or,
        shl_u64_nat_bv, shr_u64_nat_bv, shl_u32_nat_bv, UInt64.toBitVec_ofNat]
      bv_decide)
  have hjoin_be : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : UInt8,
      let be (x0 x1 x2 x3 : UInt8) : UInt32 :=
        Hiss.shl (Hiss.cast x0 : UInt32) 24 ||| Hiss.shl (Hiss.cast x1 : UInt32) 16 |||
          Hiss.shl (Hiss.cast x2 : UInt32) 8 ||| (Hiss.cast x3 : UInt32)
      Hiss.shl (Hiss.cast (be a0 a1 a2 a3) : UInt64) 32 ||| (Hiss.cast (be a4 a5 a6 a7) : UInt64) =
        Hiss.shl (Hiss.cast a0 : UInt64) 56 ||| Hiss.shl (Hiss.cast a1 : UInt64) 48 |||
          Hiss.shl (Hiss.cast a2 : UInt64) 40 ||| Hiss.shl (Hiss.cast a3 : UInt64) 32 |||
          Hiss.shl (Hiss.cast a4 : UInt64) 24 ||| Hiss.shl (Hiss.cast a5 : UInt64) 16 |||
          Hiss.shl (Hiss.cast a6 : UInt64) 8 ||| (Hiss.cast a7 : UInt64) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    apply uint64_ext_toBitVec
    simp only [Hiss.cast_u32_u64_eq, Hiss.cast_u8_u32_eq, Hiss.cast_u8_u64_eq,
      UInt64.toBitVec_or, UInt32.toBitVec_or, shl_u64_nat_bv, shl_u32_nat_bv]
    bv_decide
  unfold Gen.Bits.read_le_u64 Gen.Bits.read_be_u64 Gen.Bits.bswap64
  rw [h1]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]
  rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, Id.run]
  obtain ⟨hlo, hhi⟩ := hsplit_le b0 b1 b2 b3 b4 b5 b6 b7
  rw [hlo, hhi, bswap32_le_eq_be, bswap32_le_eq_be]
  exact congrArg Except.ok (hjoin_be b0 b1 b2 b3 b4 b5 b6 b7)

theorem read_le_u24_lt_2p24 (b0 b1 b2 : UInt8) :
    ∃ v, Gen.Bits.read_le_u24 #[b0, b1, b2] 0 = .ok v ∧ v.toNat < 2 ^ 24 := by
  unfold Gen.Bits.read_le_u24
  have h1 : Hiss.slice #[b0, b1, b2] 0 (0 + 3) = .ok #[b0, b1, b2] := by
    rw [Hiss.slice_of_bounds _ _ _ (by decide) (by decide) (by simp)]; rfl
  have hg0 : Hiss.get #[b0, b1, b2] 0 = .ok b0 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg1 : Hiss.get #[b0, b1, b2] 1 = .ok b1 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg2 : Hiss.get #[b0, b1, b2] 2 = .ok b2 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  rw [h1]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hg0, hg1, hg2]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [Hiss.cast_u8_u32_eq]
  refine ⟨_, rfl, ?_⟩
  have h0lt : (b0.toBitVec.setWidth 32).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_setWidth]; have := b0.toBitVec.isLt; omega
  have h1lt : ((b1.toBitVec.setWidth 32) <<< 8).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have := b1.toBitVec.isLt; omega
  have h2lt : ((b2.toBitVec.setWidth 32) <<< 16).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have := b2.toBitVec.isLt; omega
  change (((UInt32.ofBitVec (b0.toBitVec.setWidth 32)).toBitVec |||
    (Hiss.shl (UInt32.ofBitVec (b1.toBitVec.setWidth 32)) 8).toBitVec) |||
    (Hiss.shl (UInt32.ofBitVec (b2.toBitVec.setWidth 32)) 16).toBitVec).toNat < 2 ^ 24
  simp only [shl_u32_nat_bv, show 8 % 32 = 8 by omega, show 16 % 32 = 16 by omega, BitVec.toNat_or]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow h0lt h1lt) h2lt

theorem read_be_u24_lt_2p24 (b0 b1 b2 : UInt8) :
    ∃ v, Gen.Bits.read_be_u24 #[b0, b1, b2] 0 = .ok v ∧ v.toNat < 2 ^ 24 := by
  unfold Gen.Bits.read_be_u24
  have h1 : Hiss.slice #[b0, b1, b2] 0 (0 + 3) = .ok #[b0, b1, b2] := by
    rw [Hiss.slice_of_bounds _ _ _ (by decide) (by decide) (by simp)]; rfl
  have hg0 : Hiss.get #[b0, b1, b2] 0 = .ok b0 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg1 : Hiss.get #[b0, b1, b2] 1 = .ok b1 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg2 : Hiss.get #[b0, b1, b2] 2 = .ok b2 := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  rw [h1]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hg0, hg1, hg2]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [Hiss.cast_u8_u32_eq]
  refine ⟨_, rfl, ?_⟩
  have h0lt : ((b0.toBitVec.setWidth 32) <<< 16).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have := b0.toBitVec.isLt; omega
  have h1lt : ((b1.toBitVec.setWidth 32) <<< 8).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have := b1.toBitVec.isLt; omega
  have h2lt : (b2.toBitVec.setWidth 32).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_setWidth]; have := b2.toBitVec.isLt; omega
  change (((Hiss.shl (UInt32.ofBitVec (b0.toBitVec.setWidth 32)) 16).toBitVec |||
    (Hiss.shl (UInt32.ofBitVec (b1.toBitVec.setWidth 32)) 8).toBitVec) |||
    (UInt32.ofBitVec (b2.toBitVec.setWidth 32)).toBitVec).toNat < 2 ^ 24
  simp only [shl_u32_nat_bv, show 8 % 32 = 8 by omega, show 16 % 32 = 16 by omega, BitVec.toNat_or]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow h0lt h1lt) h2lt

-- General next_pow2_u32 / next_pow2_u64 specifications (using public Hiss.clzAux from v0.3.0)

private theorem clzAux_pos_bounds (n bit acc : Nat) (hpos : 0 < n) (hlt : n < 2 ^ bit) :
    let d := Hiss.clzAux n bit acc - acc
    d < bit ∧ 2 ^ (bit - d - 1) ≤ n ∧ n < 2 ^ (bit - d) := by
  induction bit generalizing acc with
  | zero =>
      simp at hlt; omega
  | succ b ih =>
      unfold Hiss.clzAux
      have hdiv : n >>> b = n / 2 ^ b := Nat.shiftRight_eq_div_pow n b
      have hbit_lt : n / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by
        rwa [← Nat.pow_succ])
      by_cases hz : (n >>> b) &&& 1 = 0
      · have hb0 : n / 2 ^ b = 0 := by
          rw [hdiv, Nat.and_one_is_mod] at hz
          generalize n / 2 ^ b = q at hbit_lt hz; omega
        have hn_lt : n < 2 ^ b := Nat.lt_of_div_eq_zero (Nat.pow_pos (by omega)) hb0
        have hif : ((n >>> b) &&& 1 == 0) = true := beq_iff_eq.mpr hz
        simp only [hif, ↓reduceIte]
        have hge : acc + 1 ≤ Hiss.clzAux n b (acc + 1) := Hiss.clzAux_ge n b (acc + 1)
        obtain ⟨hd_lt, hlo, hhi⟩ := ih (acc + 1) hn_lt
        have hd_eq : Hiss.clzAux n b (acc + 1) - acc = (Hiss.clzAux n b (acc + 1) - (acc + 1)) + 1 := by
          omega
        refine ⟨by omega, ?_, ?_⟩
        · have : b + 1 - (Hiss.clzAux n b (acc + 1) - acc) - 1 =
              b - (Hiss.clzAux n b (acc + 1) - (acc + 1)) - 1 := by omega
          rw [this]; exact hlo
        · have : b + 1 - (Hiss.clzAux n b (acc + 1) - acc) =
              b - (Hiss.clzAux n b (acc + 1) - (acc + 1)) := by omega
          rw [this]; exact hhi
      · have hb1 : n / 2 ^ b = 1 := by
          rw [hdiv, Nat.and_one_is_mod] at hz
          generalize n / 2 ^ b = q at hbit_lt hz; omega
        have hif : ((n >>> b) &&& 1 == 0) = false := beq_eq_false_iff_ne.mpr hz
        simp only [hif, Bool.false_eq_true, ↓reduceIte]
        have hge_pow : 2 ^ b ≤ n := by
          have := Nat.div_mul_le_self n (2 ^ b)
          rw [hb1, Nat.one_mul] at this; exact this
        simp only [Nat.sub_self, Nat.sub_zero]
        exact ⟨by omega, hge_pow, hlt⟩

private theorem clz_shift_bounds_64 (n : Nat) (kmax : Nat) (hk : 1 ≤ kmax) (hkm : kmax ≤ 63)
    (hpos : 0 < n) (hlt : n < 2 ^ kmax) :
    let lz := Hiss.clz (UInt64.ofNat n)
    let k := 64 - lz.toInt.toNat
    1 ≤ k ∧ k ≤ kmax ∧ 2 ^ (k - 1) ≤ n ∧ n < 2 ^ k := by
  have hpow_le : 2 ^ kmax ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt64 : n < 2 ^ 64 := by omega
  have htoNat : (UInt64.ofNat n).toNat = n := by
    change n % 2 ^ 64 = n; exact Nat.mod_eq_of_lt hlt64
  have hge := Hiss.clzAux_ge n 64 0
  have hle := Hiss.clzAux_le n 64 0
  have hlz_int : (Hiss.clz (UInt64.ofNat n)).toInt = (Hiss.clzAux n 64 0 : Int) := by
    unfold Hiss.clz; rw [htoNat]
    exact Hiss.int64_toInt_ofNat_lt (by omega)
  obtain ⟨hd_lt, hlo, hhi⟩ := clzAux_pos_bounds n 64 0 hpos hlt64
  simp only [Nat.sub_zero] at hd_lt hlo hhi
  have hlz_nat : (Hiss.clz (UInt64.ofNat n)).toInt.toNat = Hiss.clzAux n 64 0 := by
    rw [hlz_int]; omega
  refine ⟨by rw [hlz_nat]; omega, ?_, ?_, ?_⟩
  · by_cases hgt : kmax < 64 - Hiss.clzAux n 64 0
    · exfalso
      have : 2 ^ kmax ≤ 2 ^ (64 - Hiss.clzAux n 64 0 - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · rw [hlz_nat]; omega
  · rw [hlz_nat]; exact hlo
  · rw [hlz_nat]; exact hhi

private theorem pow2_u32_shl_eq (k : Nat) (hk : k ≤ 31) :
    (Hiss.shl (1 : UInt32) (UInt32.ofNat k)).toNat = 2 ^ k := by
  have h := congrArg BitVec.toNat (shl_u32_u32_bv (1 : UInt32) (UInt32.ofNat k))
  change (Hiss.shl (1 : UInt32) (UInt32.ofNat k)).toNat =
    ((1 : BitVec 32) <<< ((UInt32.ofNat k).toBitVec % 32).toNat).toNat at h
  have hkmod : ((UInt32.ofNat k).toBitVec % 32).toNat = k := by
    rw [BitVec.toNat_umod]; change (k % 2 ^ 32) % 32 = k
    rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  rw [h, hkmod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (1 * 2 ^ k) % 2 ^ 32 = 2 ^ k
  rw [Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))

private theorem pow2_u64_shl_eq (k : Nat) (hk : k ≤ 63) :
    (Hiss.shl (1 : UInt64) (UInt64.ofNat k)).toNat = 2 ^ k := by
  have h := congrArg BitVec.toNat (shl_u64_u64_bv (1 : UInt64) (UInt64.ofNat k))
  change (Hiss.shl (1 : UInt64) (UInt64.ofNat k)).toNat =
    ((1 : BitVec 64) <<< ((UInt64.ofNat k).toBitVec % 64).toNat).toNat at h
  have hkmod : ((UInt64.ofNat k).toBitVec % 64).toNat = k := by
    rw [BitVec.toNat_umod]; change (k % 2 ^ 64) % 64 = k
    rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  rw [h, hkmod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (1 * 2 ^ k) % 2 ^ 64 = 2 ^ k
  rw [Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))

theorem next_pow2_u32_spec (x : UInt32) (hlo : 2 ≤ x.toNat) (hhi : x.toNat ≤ 0x80000000) :
    let r := Gen.Bits.next_pow2_u32 x
    x.toNat ≤ r.toNat ∧ r.toNat < 2 * x.toNat ∧ Gen.Bits.is_pow2_u32 r = true := by
  have hn1 : ¬ (x ≤ 1) := fun h => by
    have := UInt32.le_iff_toNat_le.mp h; change x.toNat ≤ 1 at this; omega
  have hn2 : ¬ (x > 0x80000000) := fun h => by
    have := UInt32.lt_iff_toNat_lt.mp h; change 0x80000000 < x.toNat at this; omega
  have hsub : (x - 1).toNat = x.toNat - 1 := by
    change (x.toBitVec - 1#32).toNat = x.toNat - 1
    rw [BitVec.toNat_sub]
    have hx := x.toBitVec.isLt
    change (2 ^ 32 - 1 + x.toNat) % 2 ^ 32 = x.toNat - 1
    omega
  have hcast : (Hiss.cast (x - 1) : UInt64) = UInt64.ofNat (x.toNat - 1) := by
    apply uint64_ext_toNat
    rw [Hiss.cast_u32_u64_eq]
    change ((x - 1).toBitVec.setWidth 64).toNat = (x.toNat - 1) % 2 ^ 64
    rw [BitVec.toNat_setWidth]; change (x - 1).toNat % 2 ^ 64 = _; rw [hsub]
  have hlt31 : x.toNat - 1 < 2 ^ 31 := by omega
  obtain ⟨hk1, hk31, hklo, hkhi⟩ :=
    clz_shift_bounds_64 (x.toNat - 1) 31 (by omega) (by omega) (by omega) hlt31
  let lz := Hiss.clz (UInt64.ofNat (x.toNat - 1))
  let k := 64 - lz.toInt.toNat
  have hlz_bounds : 0 ≤ lz.toInt ∧ lz.toInt ≤ 64 :=
    Hiss.clz_toInt_bounds (UInt64.ofNat (x.toNat - 1))
  have hk_def : k = 64 - lz.toInt.toNat := rfl
  have hk1' : 1 ≤ k := hk1
  have hk31' : k ≤ 31 := hk31
  have hklo' : 2 ^ (k - 1) ≤ x.toNat - 1 := hklo
  have hkhi' : x.toNat - 1 < 2 ^ k := hkhi
  have hcast_k : (Hiss.cast ((64 : Int64) - lz) : UInt32) = UInt32.ofNat k := by
    apply uint32_ext_toNat
    have hdiff : ((64 : Int64) - lz).toInt = (k : Int) := by
      rw [Int64.toInt_sub]
      change (64 - lz.toInt).bmod (2 ^ 64) = (k : Int)
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    have hnat64 : ((64 : Int64) - lz).toBitVec.toNat = k := by
      have hlt_64 : ((64 : Int64) - lz).toBitVec.toNat < 2 ^ 64 := ((64 : Int64) - lz).toBitVec.isLt
      change ((64 : Int64) - lz).toBitVec.toInt = (k : Int) at hdiff
      rw [BitVec.toInt_eq_toNat_bmod] at hdiff
      unfold Int.bmod at hdiff
      dsimp only at hdiff
      split at hdiff <;> omega
    have hclz_eq : (Hiss.cast ((64 : Int64) - lz) : UInt32) = UInt32.ofBitVec (BitVec.ofInt 32 (k : Int)) := by
      change UInt32.ofBitVec (BitVec.ofInt 32 (((64 : Int64) - lz).toInt)) = _
      rw [hdiff]
    have hnat32 : (UInt32.ofBitVec (BitVec.ofInt 32 (k : Int))).toNat = (UInt32.ofNat k).toNat := by
      change (BitVec.ofInt 32 (k : Int)).toNat = k % 2 ^ 32
      rw [BitVec.toNat_ofInt]; omega
    exact (congrArg UInt32.toNat hclz_eq).trans hnat32
  have hr_eq : Gen.Bits.next_pow2_u32 x = Hiss.shl (1 : UInt32) (UInt32.ofNat k) := by
    unfold Gen.Bits.next_pow2_u32
    simp only [Id.run, pure, ite_eq_right hn1, ite_eq_right hn2, hcast]
    exact congrArg (Hiss.shl (1 : UInt32)) hcast_k
  have hr_nat : (Gen.Bits.next_pow2_u32 x).toNat = 2 ^ k := by
    rw [hr_eq]; exact pow2_u32_shl_eq k hk31'
  refine ⟨by rw [hr_nat]; omega, ?_, ?_⟩
  · rw [hr_nat]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      calc 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) hk_eq
        _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
        _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ _
    rw [hpow]; omega
  · unfold Gen.Bits.is_pow2_u32
    have hne : Gen.Bits.next_pow2_u32 x ≠ 0 := by
      intro hz; rw [hz] at hr_nat
      have hp := Nat.pow_pos (a := 2) (n := k) (by omega)
      change 0 = 2 ^ k at hr_nat; omega
    have hand : (Gen.Bits.next_pow2_u32 x &&& (Gen.Bits.next_pow2_u32 x - 1)) = 0 := by
      apply uint32_ext_toNat
      have hrsub : (Gen.Bits.next_pow2_u32 x - 1).toNat = 2 ^ k - 1 := by
        change ((Gen.Bits.next_pow2_u32 x).toBitVec - 1#32).toNat = 2 ^ k - 1
        rw [BitVec.toNat_sub]
        change (2 ^ 32 - 1 + (Gen.Bits.next_pow2_u32 x).toNat) % 2 ^ 32 = 2 ^ k - 1
        rw [hr_nat]
        have hp := Nat.pow_pos (a := 2) (n := k) (by omega)
        have hle32 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [show 2 ^ 32 - 1 + 2 ^ k = (2 ^ k - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      change (Gen.Bits.next_pow2_u32 x).toNat &&& (Gen.Bits.next_pow2_u32 x - 1).toNat = 0
      rw [hr_nat, hrsub, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
    simp [hne, hand]

theorem next_pow2_u64_spec (x : UInt64) (hlo : 2 ≤ x.toNat) (hhi : x.toNat ≤ 0x8000000000000000) :
    let r := Gen.Bits.next_pow2_u64 x
    x.toNat ≤ r.toNat ∧ r.toNat < 2 * x.toNat ∧ Gen.Bits.is_pow2_u64 r = true := by
  have hn1 : ¬ (x ≤ 1) := fun h => by
    have := UInt64.le_iff_toNat_le.mp h; change x.toNat ≤ 1 at this; omega
  have hn2 : ¬ (x > 0x8000000000000000) := fun h => by
    have := UInt64.lt_iff_toNat_lt.mp h; change 0x8000000000000000 < x.toNat at this; omega
  have hsub : x - 1 = UInt64.ofNat (x.toNat - 1) := by
    apply uint64_ext_toNat
    change (x.toBitVec - 1#64).toNat = (x.toNat - 1) % 2 ^ 64
    rw [BitVec.toNat_sub]
    have hx := x.toBitVec.isLt
    change (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = (x.toNat - 1) % 2 ^ 64
    omega
  have hlt63 : x.toNat - 1 < 2 ^ 63 := by omega
  obtain ⟨hk1, hk63, hklo, hkhi⟩ :=
    clz_shift_bounds_64 (x.toNat - 1) 63 (by omega) (by omega) (by omega) hlt63
  let lz := Hiss.clz (UInt64.ofNat (x.toNat - 1))
  let k := 64 - lz.toInt.toNat
  have hlz_bounds : 0 ≤ lz.toInt ∧ lz.toInt ≤ 64 :=
    Hiss.clz_toInt_bounds (UInt64.ofNat (x.toNat - 1))
  have hk_def : k = 64 - lz.toInt.toNat := rfl
  have hk1' : 1 ≤ k := hk1
  have hk63' : k ≤ 63 := hk63
  have hklo' : 2 ^ (k - 1) ≤ x.toNat - 1 := hklo
  have hkhi' : x.toNat - 1 < 2 ^ k := hkhi
  have hcast_k : (Hiss.cast ((64 : Int64) - lz) : UInt64) = UInt64.ofNat k := by
    apply uint64_ext_toNat
    have hdiff : ((64 : Int64) - lz).toInt = (k : Int) := by
      rw [Int64.toInt_sub]
      change (64 - lz.toInt).bmod (2 ^ 64) = (k : Int)
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    have hnat64 : ((64 : Int64) - lz).toBitVec.toNat = k := by
      have hlt_64 : ((64 : Int64) - lz).toBitVec.toNat < 2 ^ 64 := ((64 : Int64) - lz).toBitVec.isLt
      change ((64 : Int64) - lz).toBitVec.toInt = (k : Int) at hdiff
      rw [BitVec.toInt_eq_toNat_bmod] at hdiff
      unfold Int.bmod at hdiff
      dsimp only at hdiff
      split at hdiff <;> omega
    have hclz_eq : (Hiss.cast ((64 : Int64) - lz) : UInt64).toNat =
        ((64 : Int64) - lz).toBitVec.toNat := by
      rw [Hiss.cast_i64_u64_eq]; rfl
    rw [hclz_eq, hnat64]
    exact (Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)).symm
  have hr_eq : Gen.Bits.next_pow2_u64 x = Hiss.shl (1 : UInt64) (UInt64.ofNat k) := by
    unfold Gen.Bits.next_pow2_u64
    simp only [Id.run, pure, ite_eq_right hn1, ite_eq_right hn2, hsub]
    exact congrArg (Hiss.shl (1 : UInt64)) hcast_k
  have hr_nat : (Gen.Bits.next_pow2_u64 x).toNat = 2 ^ k := by
    rw [hr_eq]; exact pow2_u64_shl_eq k hk63'
  refine ⟨by rw [hr_nat]; omega, ?_, ?_⟩
  · rw [hr_nat]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      calc 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) hk_eq
        _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
        _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ _
    rw [hpow]; omega
  · unfold Gen.Bits.is_pow2_u64
    have hne : Gen.Bits.next_pow2_u64 x ≠ 0 := by
      intro hz; rw [hz] at hr_nat
      have hp := Nat.pow_pos (a := 2) (n := k) (by omega)
      change 0 = 2 ^ k at hr_nat; omega
    have hand : (Gen.Bits.next_pow2_u64 x &&& (Gen.Bits.next_pow2_u64 x - 1)) = 0 := by
      apply uint64_ext_toNat
      have hrsub : (Gen.Bits.next_pow2_u64 x - 1).toNat = 2 ^ k - 1 := by
        change ((Gen.Bits.next_pow2_u64 x).toBitVec - 1#64).toNat = 2 ^ k - 1
        rw [BitVec.toNat_sub]
        change (2 ^ 64 - 1 + (Gen.Bits.next_pow2_u64 x).toNat) % 2 ^ 64 = 2 ^ k - 1
        rw [hr_nat]
        have hp := Nat.pow_pos (a := 2) (n := k) (by omega)
        have hle64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [show 2 ^ 64 - 1 + 2 ^ k = (2 ^ k - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      change (Gen.Bits.next_pow2_u64 x).toNat &&& (Gen.Bits.next_pow2_u64 x - 1).toNat = 0
      rw [hr_nat, hrsub, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
    simp [hne, hand]

-- next_pow2_u32 / next_pow2_u64 clamping & boundary specs

theorem next_pow2_u32_le_one (x : UInt32) (h : x ≤ 1) :
    Gen.Bits.next_pow2_u32 x = 1 := by
  unfold Gen.Bits.next_pow2_u32
  simp only [Id.run, pure, ite_eq_left h]

theorem next_pow2_u32_saturates_high (x : UInt32) (h : 0x80000000 < x) :
    Gen.Bits.next_pow2_u32 x = 0x80000000 := by
  have hn : ¬ x ≤ 1 := by
    intro hle
    have h1 := UInt32.le_iff_toNat_le.mp hle
    have h2 := UInt32.lt_iff_toNat_lt.mp h
    change 0x80000000 < x.toNat at h2; change x.toNat ≤ 1 at h1; omega
  unfold Gen.Bits.next_pow2_u32
  simp only [Id.run, pure, ite_eq_right hn, ite_eq_left h]

theorem next_pow2_u32_boundaries :
    Gen.Bits.next_pow2_u32 0 = 1 ∧
    Gen.Bits.next_pow2_u32 1 = 1 ∧
    Gen.Bits.next_pow2_u32 2 = 2 ∧
    Gen.Bits.next_pow2_u32 3 = 4 ∧
    Gen.Bits.next_pow2_u32 5 = 8 ∧
    Gen.Bits.next_pow2_u32 0x40000001 = 0x80000000 ∧
    Gen.Bits.next_pow2_u32 0x80000000 = 0x80000000 ∧
    Gen.Bits.next_pow2_u32 0xFFFFFFFF = 0x80000000 := by
  decide

theorem next_pow2_u64_le_one (x : UInt64) (h : x ≤ 1) :
    Gen.Bits.next_pow2_u64 x = 1 := by
  unfold Gen.Bits.next_pow2_u64
  simp only [Id.run, pure, ite_eq_left h]

theorem next_pow2_u64_saturates_high (x : UInt64) (h : 0x8000000000000000 < x) :
    Gen.Bits.next_pow2_u64 x = 0x8000000000000000 := by
  have hn : ¬ x ≤ 1 := by
    intro hle
    have h1 := UInt64.le_iff_toNat_le.mp hle
    have h2 := UInt64.lt_iff_toNat_lt.mp h
    change 0x8000000000000000 < x.toNat at h2; change x.toNat ≤ 1 at h1; omega
  unfold Gen.Bits.next_pow2_u64
  simp only [Id.run, pure, ite_eq_right hn, ite_eq_left h]

theorem next_pow2_u64_boundaries :
    Gen.Bits.next_pow2_u64 0 = 1 ∧
    Gen.Bits.next_pow2_u64 1 = 1 ∧
    Gen.Bits.next_pow2_u64 2 = 2 ∧
    Gen.Bits.next_pow2_u64 3 = 4 ∧
    Gen.Bits.next_pow2_u64 5 = 8 ∧
    Gen.Bits.next_pow2_u64 0x4000000000000001 = 0x8000000000000000 ∧
    Gen.Bits.next_pow2_u64 0x8000000000000000 = 0x8000000000000000 ∧
    Gen.Bits.next_pow2_u64 0xFFFFFFFFFFFFFFFF = 0x8000000000000000 := by
  decide

-- UTF-8 & ASCII validation early-exit invariants (core/bytes/utf8.goose, --bounded-loops)

theorem is_pure_ascii_empty : Gen.Bytes.is_pure_ascii #[] = .ok true := by
  decide

theorem validate_utf8_empty : Gen.Bytes.validate_utf8 #[] = .ok true := by
  decide

-- Wasm 3.0 section order (wasm/decode.goose, Wasm Core Spec §5.5.2)

theorem section_order_strictly_increasing :
    let order : List UInt8 := [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11]
    order.map Gen.Decode.section_order_rank = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by
  decide

private def section_order_rank_inv (r : Int32) : UInt8 :=
  if r == 6 then 13
  else if r == 7 then 6
  else if r == 8 then 7
  else if r == 9 then 8
  else if r == 10 then 9
  else if r == 11 then 12
  else if r == 12 then 10
  else if r == 13 then 11
  else Hiss.cast r

theorem section_order_rank_injective_on_known (a b : UInt8)
    (ha : 1 ≤ a ∧ a ≤ 13) (hb : 1 ≤ b ∧ b ≤ 13)
    (heq : Gen.Decode.section_order_rank a = Gen.Decode.section_order_rank b) :
    a = b := by
  have hinv : ∀ x : UInt8, 1 ≤ x → x ≤ 13 →
      section_order_rank_inv (Gen.Decode.section_order_rank x) = x := by
    intro x h1 h2
    have h1' : 1 ≤ x.toNat := UInt8.le_iff_toNat_le.mp h1
    have h2' : x.toNat ≤ 13 := UInt8.le_iff_toNat_le.mp h2
    have hv : x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨ x.toNat = 5 ∨
        x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨
        x.toNat = 11 ∨ x.toNat = 12 ∨ x.toNat = 13 := by omega
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [UInt8.toNat_inj.mp (show x.toNat = (1 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (2 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (3 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (4 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (5 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (6 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (7 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (8 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (9 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (10 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (11 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (12 : UInt8).toNat from h)]; decide
    · rw [UInt8.toNat_inj.mp (show x.toNat = (13 : UInt8).toNat from h)]; decide
  calc a = section_order_rank_inv (Gen.Decode.section_order_rank a) := (hinv a ha.1 ha.2).symm
    _ = section_order_rank_inv (Gen.Decode.section_order_rank b) := by rw [heq]
    _ = b := hinv b hb.1 hb.2

-- Wasm value type decoding (wasm/types.goose)

theorem parse_val_type_valid_iff (b : UInt8) :
    (Gen.Types.parse_val_type b).2 = true ↔
      b ∈ ([0x7F, 0x7E, 0x7D, 0x7C, 0x7B, 0x70, 0x6F, 0x69, 0x40] : List UInt8) := by
  unfold Gen.Types.parse_val_type
  simp only [Id.run, pure, List.mem_cons, List.not_mem_nil, or_false]
  repeat' (split; try (simp_all [beq_iff_eq]; try decide; done))
  simp_all [beq_iff_eq]

theorem parse_val_type_ref_types :
    let refs : List UInt8 := [0x70, 0x6F, 0x69]
    ∀ b ∈ refs, (Gen.Types.parse_val_type b).2 = true ∧
      Gen.Types.is_ref_type (Gen.Types.parse_val_type b).1 = true := by
  decide

-- WyRand seeding invariant (core/math/random.goose)

theorem new_wyrand_nonzero (seed : UInt64) : (Gen.Random.new_wyrand seed).state ≠ 0 := by
  unfold Gen.Random.new_wyrand
  simp only [Id.run, pure]
  by_cases h : seed = 0
  · subst h; decide
  · have hbf : (seed == 0) = false := beq_eq_false_iff_ne.mpr h
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact h

end GoslingProofs.CodecProps
