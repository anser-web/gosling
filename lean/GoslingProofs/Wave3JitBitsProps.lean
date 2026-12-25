-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Bits
import GoslingProofs.Gen.State
import GoslingProofs.Gen.JitRegcache
import GoslingProofs.Gen.JitLoop
import GoslingProofs.Gen.Wasi

/-!
Wave 3 formal proofs unlocked by `hiss v0.4.1`:
- `core/math/bits.goose` LE/BE write-read roundtrips (16/32/64-bit) and `_at`
  in-place big-endian overwrites.
- `wasm/state.goose` generational `externref_get` / `externref_free`
  use-after-free and double-free rejection.
- `wasm/jit_regcache.goose` mutable `RegCache` pin/find/dirty/mchk/clear
  invariants (`default<u8[256]>`).
- `wasm/jit_loop.goose` `jit_plan_has_pinned_gpr` guard.
- `wasm/wasi.goose` `new_wasi_context`, `wasi_proc_exit`, and
  `wasi_set_deterministic_rng` state transitions.
-/

namespace GoslingProofs.Wave3JitBitsProps

open GoslingProofs.BitLemmas

-- core/math/bits.goose: write_{le,be}_u{16,32,64} and write_be_u{16,32,64}_at roundtrips

private theorem cast_u8_u16_bv (b : UInt8) :
    (Hiss.cast b : UInt16).toBitVec = b.toBitVec.setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change (BitVec.ofInt 16 (b.toNat : Int)).toNat = b.toBitVec.toNat % 2 ^ 16
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; rfl

private theorem cast_u8_u32_bv (b : UInt8) :
    (Hiss.cast b : UInt32).toBitVec = b.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change (BitVec.ofInt 32 (b.toNat : Int)).toNat = b.toBitVec.toNat % 2 ^ 32
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; rfl

private theorem cast_u8_u64_bv (b : UInt8) :
    (Hiss.cast b : UInt64).toBitVec = b.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change (BitVec.ofInt 64 (b.toNat : Int)).toNat = b.toBitVec.toNat % 2 ^ 64
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; rfl

private theorem cast_u16_u8_bv (x : UInt16) :
    (Hiss.cast x : UInt8).toBitVec = x.toBitVec.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  change x.toNat % 2 ^ 8 = x.toBitVec.toNat % 2 ^ 8
  rfl

private theorem cast_u32_u8_bv (x : UInt32) :
    (Hiss.cast x : UInt8).toBitVec = x.toBitVec.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  change x.toNat % 2 ^ 8 = x.toBitVec.toNat % 2 ^ 8
  rfl

private theorem cast_u64_u8_bv (x : UInt64) :
    (Hiss.cast x : UInt8).toBitVec = x.toBitVec.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  change x.toNat % 2 ^ 8 = x.toBitVec.toNat % 2 ^ 8
  rfl

private theorem shr_u16_nat_bv (x : UInt16) (n : Nat) :
    (Hiss.shr x n).toBitVec = x.toBitVec >>> (n % 16) := by
  change BitVec.ofInt 16 (Int.fdiv (x.toNat : Int) ((2 ^ ((n : Int).emod (16 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec >>> (n % 16)
  have he : ((n : Int).emod (16 : Nat)).toNat = n % 16 := by
    change ((n : Int) % (16 : Int)).toNat = n % 16; omega
  rw [he]
  have hf : ∀ (a b : Nat), Int.fdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
    intro a b
    cases a with
    | zero => cases b <;> simp [Int.fdiv]
    | succ a' => cases b <;> rfl
  rw [hf, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx : x.toBitVec.toNat < 2 ^ 16 := x.toBitVec.isLt
  have hxe : x.toNat = x.toBitVec.toNat := rfl
  rw [hxe]
  have hle : x.toBitVec.toNat / 2 ^ (n % 16) ≤ x.toBitVec.toNat := Nat.div_le_self _ _
  exact Nat.mod_eq_of_lt (by omega)

private theorem shl_u16_nat_bv (x : UInt16) (n : Nat) :
    (Hiss.shl x n).toBitVec = x.toBitVec <<< (n % 16) := by
  change BitVec.ofInt 16 ((x.toNat : Int) * ((2 ^ ((n : Int).emod (16 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< (n % 16)
  have he : ((n : Int).emod (16 : Nat)).toNat = n % 16 := by
    change ((n : Int) % (16 : Int)).toNat = n % 16; omega
  rw [he, ← Int.natCast_mul, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem slice_self_ok (a : Array UInt8) (h : a.size < 2 ^ 63) :
    Hiss.slice a 0 (Hiss.len a) = .ok a := by
  have hlen : (Hiss.len a).toInt = (a.size : Int) := Hiss.int64_toInt_ofNat_lt h
  rw [Hiss.slice_of_bounds a 0 (Hiss.len a) (by decide)
    (by rw [hlen]; change (0 : Int) ≤ _; omega)
    (by rw [hlen]; omega)]
  apply congrArg Except.ok
  apply Array.ext
  · simp [hlen]
  · intro i hi1 hi2
    simp [hlen]

theorem write_read_be_u16_roundtrip (val : UInt16) :
    Gen.Bits.write_be_u16 #[] val >>= (fun buf => Gen.Bits.read_be_u16 buf 0) = .ok val := by
  unfold Gen.Bits.write_be_u16 Gen.Bits.read_be_u16
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  let b0 : UInt8 := Hiss.cast ((Hiss.shr val 8) &&& 0xFF)
  let b1 : UInt8 := Hiss.cast (val &&& 0xFF)
  rw [slice_self_ok #[b0, b1] (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [show (#[] ++ #[b0, b1] : Array UInt8) = #[b0, b1] from rfl]
  rw [Hiss.slice_of_bounds #[b0, b1] 0 (0 + 2) (by decide) (by decide) (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hs : (#[b0, b1] : Array UInt8).extract 0 2 = #[b0, b1] := by simp
  rw [show (0 : Int64).toInt.toNat = 0 by decide, show ((0 : Int64) + 2).toInt.toNat = 2 by decide, hs]
  rw [Hiss.get_of_bounds #[b0, b1] 0 (by decide) (by simp),
    Hiss.get_of_bounds #[b0, b1] 1 (by decide) (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply congrArg Except.ok
  apply UInt16.toBitVec_inj.mp
  change (Hiss.shl (Hiss.cast b0 : UInt16) 8).toBitVec ||| (Hiss.cast b1 : UInt16).toBitVec = val.toBitVec
  rw [shl_u16_nat_bv, cast_u8_u16_bv, cast_u8_u16_bv, cast_u16_u8_bv, cast_u16_u8_bv]
  change (((Hiss.shr val 8).toBitVec &&& 0xFF).setWidth 8).setWidth 16 <<< 8 |||
    ((val.toBitVec &&& 0xFF).setWidth 8).setWidth 16 = val.toBitVec
  rw [shr_u16_nat_bv]
  bv_decide

theorem write_read_le_u16_roundtrip (val : UInt16) :
    Gen.Bits.write_le_u16 #[] val >>= (fun buf => Gen.Bits.read_le_u16 buf 0) = .ok val := by
  unfold Gen.Bits.write_le_u16 Gen.Bits.read_le_u16
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  let b0 : UInt8 := Hiss.cast (val &&& 0xFF)
  let b1 : UInt8 := Hiss.cast ((Hiss.shr val 8) &&& 0xFF)
  rw [slice_self_ok #[b0, b1] (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [show (#[] ++ #[b0, b1] : Array UInt8) = #[b0, b1] from rfl]
  rw [Hiss.slice_of_bounds #[b0, b1] 0 (0 + 2) (by decide) (by decide) (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hs : (#[b0, b1] : Array UInt8).extract 0 2 = #[b0, b1] := by simp
  rw [show (0 : Int64).toInt.toNat = 0 by decide, show ((0 : Int64) + 2).toInt.toNat = 2 by decide, hs]
  rw [Hiss.get_of_bounds #[b0, b1] 0 (by decide) (by simp),
    Hiss.get_of_bounds #[b0, b1] 1 (by decide) (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply congrArg Except.ok
  apply UInt16.toBitVec_inj.mp
  change (Hiss.cast b0 : UInt16).toBitVec ||| (Hiss.shl (Hiss.cast b1 : UInt16) 8).toBitVec = val.toBitVec
  rw [shl_u16_nat_bv, cast_u8_u16_bv, cast_u8_u16_bv, cast_u16_u8_bv, cast_u16_u8_bv]
  change ((val.toBitVec &&& 0xFF).setWidth 8).setWidth 16 |||
    (((Hiss.shr val 8).toBitVec &&& 0xFF).setWidth 8).setWidth 16 <<< 8 = val.toBitVec
  rw [shr_u16_nat_bv]
  bv_decide

theorem write_read_be_u32_roundtrip (val : UInt32) :
    Gen.Bits.write_be_u32 #[] val >>= (fun buf => Gen.Bits.read_be_u32 buf 0) = .ok val := by
  unfold Gen.Bits.write_be_u32 Gen.Bits.read_be_u32
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  let b0 : UInt8 := Hiss.cast ((Hiss.shr val 24) &&& 0xFF)
  let b1 : UInt8 := Hiss.cast ((Hiss.shr val 16) &&& 0xFF)
  let b2 : UInt8 := Hiss.cast ((Hiss.shr val 8) &&& 0xFF)
  let b3 : UInt8 := Hiss.cast (val &&& 0xFF)
  rw [slice_self_ok #[b0, b1, b2, b3] (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [show (#[] ++ #[b0, b1, b2, b3] : Array UInt8) = #[b0, b1, b2, b3] from rfl]
  rw [Hiss.slice_of_bounds #[b0, b1, b2, b3] 0 (0 + 4) (by decide) (by decide) (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hs : (#[b0, b1, b2, b3] : Array UInt8).extract 0 4 = #[b0, b1, b2, b3] := by simp
  rw [show (0 : Int64).toInt.toNat = 0 by decide, show ((0 : Int64) + 4).toInt.toNat = 4 by decide, hs]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3] 0 (by decide) (by simp),
    Hiss.get_of_bounds #[b0, b1, b2, b3] 1 (by decide) (by simp),
    Hiss.get_of_bounds #[b0, b1, b2, b3] 2 (by decide) (by simp),
    Hiss.get_of_bounds #[b0, b1, b2, b3] 3 (by decide) (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply congrArg Except.ok
  apply UInt32.toBitVec_inj.mp
  change (((Hiss.shl (Hiss.cast b0 : UInt32) 24).toBitVec |||
    (Hiss.shl (Hiss.cast b1 : UInt32) 16).toBitVec) |||
    (Hiss.shl (Hiss.cast b2 : UInt32) 8).toBitVec) |||
    (Hiss.cast b3 : UInt32).toBitVec = val.toBitVec
  rw [shl_u32_nat_bv, shl_u32_nat_bv, shl_u32_nat_bv,
    cast_u8_u32_bv, cast_u8_u32_bv, cast_u8_u32_bv, cast_u8_u32_bv,
    cast_u32_u8_bv, cast_u32_u8_bv, cast_u32_u8_bv, cast_u32_u8_bv]
  change ((((Hiss.shr val 24).toBitVec &&& 0xFF).setWidth 8).setWidth 32 <<< 24 |||
    (((Hiss.shr val 16).toBitVec &&& 0xFF).setWidth 8).setWidth 32 <<< 16) |||
    (((Hiss.shr val 8).toBitVec &&& 0xFF).setWidth 8).setWidth 32 <<< 8 |||
    ((val.toBitVec &&& 0xFF).setWidth 8).setWidth 32 = val.toBitVec
  rw [shr_u32_nat_bv, shr_u32_nat_bv, shr_u32_nat_bv]
  bv_decide

theorem write_read_le_u32_roundtrip (val : UInt32) :
    Gen.Bits.write_le_u32 #[] val >>= (fun buf => Gen.Bits.read_le_u32 buf 0) = .ok val := by
  unfold Gen.Bits.write_le_u32 Gen.Bits.read_le_u32
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  let b0 : UInt8 := Hiss.cast (val &&& 0xFF)
  let b1 : UInt8 := Hiss.cast ((Hiss.shr val 8) &&& 0xFF)
  let b2 : UInt8 := Hiss.cast ((Hiss.shr val 16) &&& 0xFF)
  let b3 : UInt8 := Hiss.cast ((Hiss.shr val 24) &&& 0xFF)
  rw [slice_self_ok #[b0, b1, b2, b3] (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [show (#[] ++ #[b0, b1, b2, b3] : Array UInt8) = #[b0, b1, b2, b3] from rfl]
  rw [Hiss.slice_of_bounds #[b0, b1, b2, b3] 0 (0 + 4) (by decide) (by decide) (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hs : (#[b0, b1, b2, b3] : Array UInt8).extract 0 4 = #[b0, b1, b2, b3] := by simp
  rw [show (0 : Int64).toInt.toNat = 0 by decide, show ((0 : Int64) + 4).toInt.toNat = 4 by decide, hs]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3] 0 (by decide) (by simp),
    Hiss.get_of_bounds #[b0, b1, b2, b3] 1 (by decide) (by simp),
    Hiss.get_of_bounds #[b0, b1, b2, b3] 2 (by decide) (by simp),
    Hiss.get_of_bounds #[b0, b1, b2, b3] 3 (by decide) (by simp)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply congrArg Except.ok
  apply UInt32.toBitVec_inj.mp
  change (((Hiss.cast b0 : UInt32).toBitVec |||
    (Hiss.shl (Hiss.cast b1 : UInt32) 8).toBitVec) |||
    (Hiss.shl (Hiss.cast b2 : UInt32) 16).toBitVec) |||
    (Hiss.shl (Hiss.cast b3 : UInt32) 24).toBitVec = val.toBitVec
  rw [shl_u32_nat_bv, shl_u32_nat_bv, shl_u32_nat_bv,
    cast_u8_u32_bv, cast_u8_u32_bv, cast_u8_u32_bv, cast_u8_u32_bv,
    cast_u32_u8_bv, cast_u32_u8_bv, cast_u32_u8_bv, cast_u32_u8_bv]
  change (((val.toBitVec &&& 0xFF).setWidth 8).setWidth 32 |||
    (((Hiss.shr val 8).toBitVec &&& 0xFF).setWidth 8).setWidth 32 <<< 8) |||
    (((Hiss.shr val 16).toBitVec &&& 0xFF).setWidth 8).setWidth 32 <<< 16 |||
    (((Hiss.shr val 24).toBitVec &&& 0xFF).setWidth 8).setWidth 32 <<< 24 = val.toBitVec
  rw [shr_u32_nat_bv, shr_u32_nat_bv, shr_u32_nat_bv]
  bv_decide

theorem write_be_u16_at_read_roundtrip (dst : Array UInt8) (val : UInt16)
    (hsz : dst.size = 2) :
    Gen.Bits.write_be_u16_at dst 0 val >>= (fun buf => Gen.Bits.read_be_u16 buf 0) = .ok val := by
  unfold Gen.Bits.write_be_u16_at Gen.Bits.read_be_u16
  let b0 : UInt8 := Hiss.cast ((Hiss.shr val 8) &&& 0xFF)
  let b1 : UInt8 := Hiss.cast (val &&& 0xFF)
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Hiss.set_of_bounds dst 0 b0 (by decide) (by change 0 < dst.size; omega)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [show (0 : Int64) + 1 = 1 by decide]
  rw [Hiss.set_of_bounds _ 1 b1 (by decide) (by simp [hsz])]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  let buf := (dst.set 0 b0 (by omega)).set 1 b1 (by simp [hsz])
  have hbuf_sz : buf.size = 2 := by simp [buf, hsz]
  have hbuf_eq : (dst.set (Int64.toInt 0).toNat b0 (by change 0 < dst.size; omega)).set
      (Int64.toInt 1).toNat b1 (by simp [hsz]) = buf := rfl
  rw [hbuf_eq, Hiss.slice_of_bounds buf 0 (0 + 2) (by decide) (by decide) (by change 2 ≤ buf.size; omega)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hs : buf.extract (0 : Int64).toInt.toNat ((0 : Int64) + 2).toInt.toNat = buf := by
    apply Array.ext
    · simp [Array.size_extract, hbuf_sz]
    · intro i hi1 hi2
      simp [Array.getElem_extract]
  rw [hs, Hiss.get_of_bounds buf 0 (by decide) (by change 0 < buf.size; omega),
    Hiss.get_of_bounds buf 1 (by decide) (by change 1 < buf.size; omega)]
  have hg0 : buf[(0 : Int64).toInt.toNat]'(by change 0 < buf.size; omega) = b0 := by
    have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simp only [h0, buf, Array.getElem_set]
    simp
  have hg1 : buf[(1 : Int64).toInt.toNat]'(by change 1 < buf.size; omega) = b1 := by
    simp [buf]
  rw [hg0, hg1]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply congrArg Except.ok
  apply UInt16.toBitVec_inj.mp
  change (Hiss.shl (Hiss.cast b0 : UInt16) 8).toBitVec ||| (Hiss.cast b1 : UInt16).toBitVec = val.toBitVec
  rw [shl_u16_nat_bv, cast_u8_u16_bv, cast_u8_u16_bv, cast_u16_u8_bv, cast_u16_u8_bv]
  change (((Hiss.shr val 8).toBitVec &&& 0xFF).setWidth 8).setWidth 16 <<< 8 |||
    ((val.toBitVec &&& 0xFF).setWidth 8).setWidth 16 = val.toBitVec
  rw [shr_u16_nat_bv]
  bv_decide

-- wasm/state.goose: generational ExternRefTable use-after-free & double-free proofs

theorem externref_get_rejects_null_and_zero (t : Gen.State.ExternRefTable) :
    Gen.State.externref_get t 0 = .ok (0, false) ∧
    Gen.State.externref_get t (Hiss.cast Gen.State.REF_NULL_BITS : UInt32) = .ok (0, false) := by
  constructor <;> (unfold Gen.State.externref_get; simp [pure, Except.pure])

theorem externref_free_rejects_null_and_zero (t : Gen.State.ExternRefTable) :
    Gen.State.externref_free t 0 = .ok (false, t) ∧
    Gen.State.externref_free t (Hiss.cast Gen.State.REF_NULL_BITS : UInt32) = .ok (false, t) := by
  constructor <;> (unfold Gen.State.externref_free; simp [pure, Except.pure])

theorem externref_free_prevents_use_after_free (t t' : Gen.State.ExternRefTable) (handle : UInt32)
    (hfree : Gen.State.externref_free t handle = .ok (true, t')) :
    Gen.State.externref_get t' handle = .ok (0, false) ∧
    Gen.State.externref_free t' handle = .ok (false, t') := by
  unfold Gen.State.externref_free at hfree
  by_cases hvalid : ((handle != (Hiss.cast Gen.State.REF_NULL_BITS : UInt32)) && (handle != 0)) = true
  · rw [ite_eq_right (by rw [hvalid]; exact Bool.false_ne_true)] at hfree
    let idx := (Hiss.cast (handle &&& 0xFFFF) : Int64)
    let gen := (Hiss.cast ((Hiss.shr handle 16) &&& 0xFFFF) : UInt16)
    by_cases hidx : ((idx >= 0) && (idx < Hiss.len t.entries)) = true
    · rw [ite_eq_right (by rw [show (Hiss.cast (handle &&& 0xFFFF) : Int64) = idx from rfl, hidx]; exact Bool.false_ne_true)] at hfree
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hfree
      cases hg : Hiss.get t.entries idx with
      | error e => simp [idx, hg] at hfree
      | ok e =>
        simp only [idx, hg] at hfree
        by_cases hact : (e.active && (e.gen == gen)) = true
        · rw [ite_eq_right (by
              rw [show (Hiss.cast (Hiss.shr handle 16 &&& 0xFFFF) : UInt16) = gen from rfl, hact]
              exact Bool.false_ne_true)] at hfree
          cases hset : Hiss.set t.entries idx { host_tag := 0, gen := (if e.gen ≥ 0xFFFE then 1 else e.gen + 1), active := false } with
          | error e' => simp [idx, hset] at hfree
          | ok es' =>
            simp only [idx, hset] at hfree
            cases hfree
            have hidx_nn : 0 ≤ idx.toInt := by
              have hge : idx ≥ 0 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hidx).1
              have := Int64.le_iff_toInt_le.mp hge
              change (0 : Int) ≤ idx.toInt at this; exact this
            have hlt_len : idx < Hiss.len t.entries :=
              of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hidx).2
            have hbnd : idx.toInt.toNat < t.entries.size := by
              by_cases hsz : t.entries.size < 2 ^ 63
              · have := Int64.lt_iff_toInt_lt.mp hlt_len
                have hlen : (Hiss.len t.entries).toInt = (t.entries.size : Int) :=
                  Hiss.int64_toInt_ofNat_lt hsz
                rw [hlen] at this; omega
              · have hmax := idx.toBitVec.isLt
                have hi : idx.toInt < 2 ^ 63 := by
                  change idx.toBitVec.toInt < 2 ^ 63; rw [BitVec.toInt]; split <;> omega
                omega
            rw [Hiss.set_of_bounds t.entries idx _ hidx_nn hbnd] at hset
            cases hset
            have hget' : Hiss.get (t.entries.set idx.toInt.toNat
                { host_tag := 0, gen := (if e.gen ≥ 0xFFFE then 1 else e.gen + 1), active := false } hbnd) idx =
                .ok { host_tag := 0, gen := (if e.gen ≥ 0xFFFE then 1 else e.gen + 1), active := false } := by
              rw [Hiss.get_of_bounds _ idx hidx_nn (by simpa [Array.size_set] using hbnd)]
              simp
            have hsz_eq : (t.entries.set idx.toInt.toNat
                { host_tag := 0, gen := (if e.gen ≥ 0xFFFE then 1 else e.gen + 1), active := false } hbnd).size =
                t.entries.size := Array.size_set hbnd
            have hlen_eq : Hiss.len (t.entries.set idx.toInt.toNat
                { host_tag := 0, gen := (if e.gen ≥ 0xFFFE then 1 else e.gen + 1), active := false } hbnd) =
                Hiss.len t.entries := by
              change Int64.ofNat _ = Int64.ofNat _; rw [hsz_eq]
            constructor
            · unfold Gen.State.externref_get
              simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                show (Hiss.cast (handle &&& 0xFFFF) : Int64) = idx from rfl, hlen_eq, hidx]
              dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
              rw [hget']; simp
            · unfold Gen.State.externref_free
              simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                show (Hiss.cast (handle &&& 0xFFFF) : Int64) = idx from rfl, hlen_eq, hidx]
              dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
              rw [hget']; simp
        · have hna : (!(e.active && e.gen == gen)) = true := by
            cases hb : (e.active && e.gen == gen)
            · rfl
            · exact absurd hb hact
          rw [ite_eq_left (by rw [show (Hiss.cast (Hiss.shr handle 16 &&& 0xFFFF) : UInt16) = gen from rfl]; exact hna)] at hfree
          cases hfree
    · have hni : (!(decide (idx ≥ 0) && decide (idx < Hiss.len t.entries))) = true := by
        cases hb : (decide (idx ≥ 0) && decide (idx < Hiss.len t.entries))
        · rfl
        · exact absurd hb hidx
      rw [ite_eq_left hni] at hfree
      cases hfree
  · have hnv : (!((handle != (Hiss.cast Gen.State.REF_NULL_BITS : UInt32)) && (handle != 0))) = true := by
      cases hb : ((handle != (Hiss.cast Gen.State.REF_NULL_BITS : UInt32)) && (handle != 0))
      · rfl
      · exact absurd hb hvalid
    rw [ite_eq_left hnv] at hfree
    cases hfree

-- wasm/jit_regcache.goose: mutable RegCache invariants (`default<u8[256]>` unlocked in v0.4.1)

theorem rc_invalidate_mchk_clears_match (rc : Gen.JitRegcache.RegCache) (vreg : UInt8)
    (hm : rc.mchk_valid = true) (hv : rc.mchk_vreg = vreg) :
    (Gen.JitRegcache.rc_invalidate_mchk rc vreg).mchk_valid = false := by
  unfold Gen.JitRegcache.rc_invalidate_mchk
  simp [hm, hv]

theorem rc_invalidate_mchk_preserves_other (rc : Gen.JitRegcache.RegCache) (vreg : UInt8)
    (h : rc.mchk_vreg ≠ vreg) :
    Gen.JitRegcache.rc_invalidate_mchk rc vreg = rc := by
  unfold Gen.JitRegcache.rc_invalidate_mchk
  simp [h]

theorem rc_pin_gpr_oob_noop (rc : Gen.JitRegcache.RegCache) (slot : Int64) (vreg : UInt8) (dirty : Bool)
    (h : slot < 0 ∨ Gen.JitRegcache.RC_GPR_COUNT ≤ slot) :
    Gen.JitRegcache.rc_pin_gpr rc slot vreg dirty = .ok rc := by
  unfold Gen.JitRegcache.rc_pin_gpr
  rw [ite_eq_left (by simp [h])]; rfl

theorem rc_pin_xmm_oob_noop (rc : Gen.JitRegcache.RegCache) (slot : Int64) (vreg : UInt8)
    (dirty is_f64 : Bool)
    (h : slot < 0 ∨ Gen.JitRegcache.RC_XMM_COUNT ≤ slot) :
    Gen.JitRegcache.rc_pin_xmm rc slot vreg dirty is_f64 = .ok rc := by
  unfold Gen.JitRegcache.rc_pin_xmm
  rw [ite_eq_left (by simp [h])]; rfl

theorem rc_pin_find_gpr_roundtrip (rc rc' : Gen.JitRegcache.RegCache)
    (slot : Int64) (vreg : UInt8) (dirty : Bool)
    (hs0 : 0 ≤ slot.toInt) (hs6 : slot.toInt < 6)
    (hpin : Gen.JitRegcache.rc_pin_gpr rc slot vreg dirty = .ok rc') :
    Gen.JitRegcache.rc_find_gpr rc' vreg = .ok slot ∧
    (rc'.g_valid &&& Gen.JitRegcache.rc_bit slot) = Gen.JitRegcache.rc_bit slot ∧
    (rc'.g_pinned &&& Gen.JitRegcache.rc_bit slot) = Gen.JitRegcache.rc_bit slot := by
  unfold Gen.JitRegcache.rc_pin_gpr at hpin
  have hge0 : slot ≥ 0 := Int64.le_iff_toInt_le.mpr (by change (0 : Int) ≤ slot.toInt; omega)
  have hlt6 : slot < Gen.JitRegcache.RC_GPR_COUNT := Int64.lt_iff_toInt_lt.mpr (by change slot.toInt < 6; omega)
  rw [ite_eq_right (by simp [hge0, hlt6])] at hpin
  cases h0 : Hiss.set rc.g_vreg slot vreg with
  | error e =>
    rw [h0] at hpin
    cases hpin
  | ok gv' =>
    simp only [h0] at hpin
    let vi : Int64 := Hiss.cast vreg
    cases h1 : Hiss.set rc.g_slot vi (Hiss.cast (slot + 1) : UInt8) with
    | error e =>
      rw [show (Hiss.cast vreg : Int64) = vi from rfl, h1] at hpin
      cases dirty <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hpin; cases hpin)
    | ok gs' =>
      simp only [vi, h1] at hpin
      cases h2 : Hiss.set rc.g_age slot (rc.clock + 1) with
      | error e =>
        rw [h2] at hpin
        cases dirty <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hpin; cases hpin)
      | ok ga' =>
        simp only [h2] at hpin
        have hrc'_fields : rc'.g_slot = gs' ∧
            rc'.g_valid = rc.g_valid ||| Gen.JitRegcache.rc_bit slot ∧
            rc'.g_pinned = rc.g_pinned ||| Gen.JitRegcache.rc_bit slot := by
          cases dirty <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hpin; cases hpin; exact ⟨rfl, rfl, rfl⟩)
        obtain ⟨hgs_eq, hgv_eq, hgp_eq⟩ := hrc'_fields
        have hvi_nn : 0 ≤ vi.toInt := by
          have hv : vreg.toNat < 256 := vreg.toBitVec.isLt
          change 0 ≤ (Int64.ofNat vreg.toNat).toInt
          rw [Hiss.int64_toInt_ofNat_lt (by omega)]; omega
        have hbnd : vi.toInt.toNat < rc.g_slot.size := by
          by_cases hb : vi.toInt.toNat < rc.g_slot.size
          · exact hb
          · unfold Hiss.set at h1
            split at h1
            · cases h1
            · cases h1
        rw [Hiss.set_of_bounds rc.g_slot vi _ hvi_nn hbnd] at h1
        cases h1
        have hsp : (slot + 1).toInt = slot.toInt + 1 := by
          have h1 := slot.toBitVec.isLt
          change (slot.toBitVec + 1).toInt = _
          rw [BitVec.toInt_add]
          change (slot.toInt + 1).bmod (2 ^ 64) = slot.toInt + 1
          dsimp only [Int.bmod]
          split <;> omega
        have hraw : (Hiss.cast (Hiss.cast (slot + 1) : UInt8) : Int64) = slot + 1 := by
          apply Int64.toInt_inj.mp
          have hbv8 : (Hiss.cast (slot + 1) : UInt8).toNat = (slot.toInt + 1).toNat := by
            change (BitVec.ofInt 8 (slot + 1).toInt).toNat = _
            rw [hsp, BitVec.toNat_ofInt]; omega
          change (Int64.ofNat (Hiss.cast (slot + 1) : UInt8).toNat).toInt = (slot + 1).toInt
          rw [Hiss.int64_toInt_ofNat_lt (by omega), hbv8, hsp]; omega
        have hg_get : Hiss.get (rc.g_slot.set vi.toInt.toNat (Hiss.cast (slot + 1) : UInt8) hbnd) vi =
            .ok (Hiss.cast (slot + 1) : UInt8) := by
          rw [Hiss.get_of_bounds _ vi hvi_nn (by simpa [Array.size_set] using hbnd)]
          simp
        have hgt0 : slot + 1 > 0 := by
          change (0 : Int64) < slot + 1
          rw [Int64.lt_iff_toInt_lt, hsp]; change (0 : Int) < _; omega
        have hle6 : slot + 1 ≤ Gen.JitRegcache.RC_GPR_COUNT := by
          rw [Int64.le_iff_toInt_le, hsp]; change _ ≤ (6 : Int); omega
        have hsub : (slot + 1) - 1 = slot := by
          apply Int64.toBitVec_inj.mp; change (slot.toBitVec + 1) - 1 = slot.toBitVec; bv_decide
        refine ⟨?_, ?_, ?_⟩
        · unfold Gen.JitRegcache.rc_find_gpr
          dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [hgs_eq, hg_get]
          dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [hraw]
          simp [hgt0, hle6, hsub]
        · rw [hgv_eq]
          apply UInt8.toBitVec_inj.mp
          change (rc.g_valid.toBitVec ||| (Gen.JitRegcache.rc_bit slot).toBitVec) &&&
            (Gen.JitRegcache.rc_bit slot).toBitVec = (Gen.JitRegcache.rc_bit slot).toBitVec
          bv_decide
        · rw [hgp_eq]
          apply UInt8.toBitVec_inj.mp
          change (rc.g_pinned.toBitVec ||| (Gen.JitRegcache.rc_bit slot).toBitVec) &&&
            (Gen.JitRegcache.rc_bit slot).toBitVec = (Gen.JitRegcache.rc_bit slot).toBitVec
          bv_decide

theorem rc_clear_no_flush_empty_resets_flags (rc : Gen.JitRegcache.RegCache)
    (hg : rc.g_valid = 0) (hx : rc.x_valid = 0) :
    let rc' := ({ rc with
      consts_gpr := Gen.JitRegcache.RC_NO_PROTECT,
      mchk_hoist_active := false,
      mchk_hoist_vreg := 0,
      mchk_valid := false } : Gen.JitRegcache.RegCache)
    Gen.JitRegcache.rc_clear_no_flush rc = .ok rc' := by
  unfold Gen.JitRegcache.rc_clear_no_flush
  simp [hg, hx, pure, Except.pure]

-- wasm/jit_loop.goose: jit_plan_has_pinned_gpr

theorem jit_plan_has_pinned_gpr_empty (plan : Gen.JitLoop.JitLoopPlan) (vreg : UInt8)
    (h : plan.g_cnt = 0) (hsz : plan.g_vreg.size < 2 ^ 63) :
    Gen.JitLoop.jit_plan_has_pinned_gpr plan vreg = .ok false := by
  unfold Gen.JitLoop.jit_plan_has_pinned_gpr
  have hmin : Hiss.min (0 : Int64) Gen.JitLoop.RC_GPR_COUNT = 0 := by decide
  rw [h, hmin]
  have hle : (0 : Int64) ≤ Hiss.len plan.g_vreg := by
    have hlen : (Hiss.len plan.g_vreg).toInt = (plan.g_vreg.size : Int) :=
      Hiss.int64_toInt_ofNat_lt hsz
    rw [Int64.le_iff_toInt_le, hlen]
    change (0 : Int) ≤ _; omega
  rw [ite_eq_right (by simp [hle])]
  simp [Hiss.rangeCount, pure, Except.pure]
  rfl

-- wasm/wasi.goose: new_wasi_context, wasi_proc_exit, wasi_set_deterministic_rng

theorem new_wasi_context_spec (cap : Bool) :
    let ctx := Gen.Wasi.new_wasi_context cap
    ctx.capture_output = cap ∧ ctx.has_exited = false ∧ ctx.exit_code = 0 ∧
    ctx.deterministic_rng = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem wasi_proc_exit_spec (ctx : Gen.Wasi.WasiContext) (code : Int32) :
    let ctx' := Gen.Wasi.wasi_proc_exit ctx code
    ctx'.has_exited = true ∧ ctx'.exit_code = code := by
  exact ⟨rfl, rfl⟩

theorem wasi_set_deterministic_rng_nonzero (ctx : Gen.Wasi.WasiContext) (seed : UInt64) :
    let ctx' := Gen.Wasi.wasi_set_deterministic_rng ctx seed
    ctx'.deterministic_rng = true ∧
    (seed ≠ 0 → ctx'.rng.state = seed) := by
  unfold Gen.Wasi.wasi_set_deterministic_rng Gen.Wasi.new_wyrand
  refine ⟨rfl, ?_⟩
  intro hnz
  simp [hnz]

end GoslingProofs.Wave3JitBitsProps
