-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Arithmetic
import GoslingProofs.Gen.Random
import GoslingProofs.Gen.Module
import GoslingProofs.Gen.Decode
import GoslingProofs.Gen.Host
import GoslingProofs.Gen.Vfs
import GoslingProofs.Gen.IrBuilder

/-!
Wave 3 formal proofs covering `mul_wide_u64`/`wymum`, 64-bit WyRand and
Lemire range helpers, `defer`-guarded binary decoders (`parse_limits`,
`decode_val_type_ext`, `parse_global_type`), `host_lookup_handler`,
`vfs_check_iovs`, and `ctrl_branch_arity`.
-/

namespace GoslingProofs.Wave3RuntimeProps

open GoslingProofs.BitLemmas

private theorem len_toInt {α : Type} (a : Array α) (h : a.size < 2 ^ 63) :
    (Hiss.len a).toInt = (a.size : Int) :=
  Hiss.int64_toInt_ofNat_lt h

-- core/math/arithmetic.goose: mul_wide_u64, wymum

theorem mul_wide_u64_exact (a b : UInt64) :
    let (lo, hi) := Gen.Arithmetic.mul_wide_u64 a b
    lo.toNat + hi.toNat * 2 ^ 64 = a.toNat * b.toNat := by
  unfold Gen.Arithmetic.mul_wide_u64
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact Hiss.mul_wide_u64_spec a b

private theorem mul_wide_pair (a b : UInt64) :
    (a * b).toNat + (Hiss.mulhi_u64 a b).toNat * 2 ^ 64 = a.toNat * b.toNat := by
  have h := Hiss.mul_wide_u64_spec a b
  have hlo : (a * b).toNat = (UInt64.ofNat (a.toNat * b.toNat)).toNat := by
    rw [UInt64.toNat_mul]; rfl
  rw [hlo]
  simpa only [Hiss.mul_wide_u64, Hiss.mulhi_u64] using h

theorem mul_wide_u64_comm (a b : UInt64) :
    Gen.Arithmetic.mul_wide_u64 a b = Gen.Arithmetic.mul_wide_u64 b a := by
  have h1 := mul_wide_pair a b
  have h2 := mul_wide_pair b a
  unfold Gen.Arithmetic.mul_wide_u64
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hlo1 : (a * b).toNat < 2 ^ 64 := (a * b).toBitVec.isLt
  have hlo2 : (b * a).toNat < 2 ^ 64 := (b * a).toBitVec.isLt
  have heq : (a * b).toNat + (Hiss.mulhi_u64 a b).toNat * 2 ^ 64 =
      (b * a).toNat + (Hiss.mulhi_u64 b a).toNat * 2 ^ 64 := by
    rw [h1, h2, Nat.mul_comm]
  have hlo_eq : a * b = b * a :=
    UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      change (a * b).toNat = (b * a).toNat; omega))
  have hhi_eq : Hiss.mulhi_u64 a b = Hiss.mulhi_u64 b a :=
    UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      change (Hiss.mulhi_u64 a b).toNat = (Hiss.mulhi_u64 b a).toNat; omega))
  rw [hlo_eq, hhi_eq]

theorem wymum_comm (a b : UInt64) :
    Gen.Arithmetic.wymum a b = Gen.Arithmetic.wymum b a := by
  unfold Gen.Arithmetic.wymum
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [mul_wide_u64_comm]

theorem mul_wide_u64_zero_left (b : UInt64) :
    Gen.Arithmetic.mul_wide_u64 0 b = (0, 0) := by
  have h := mul_wide_pair 0 b
  have h0 : (0 : UInt64).toNat * b.toNat = 0 := by simp
  rw [h0] at h
  unfold Gen.Arithmetic.mul_wide_u64
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hhi : Hiss.mulhi_u64 0 b = 0 :=
    UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      change (Hiss.mulhi_u64 0 b).toNat = 0; omega))
  rw [hhi]; simp

-- core/math/random.goose: next_u64, w1rand_next, fast_range_biased_u64, fast_range_unbiased_u64

theorem next_u64_advances_state (rng : Gen.Random.WyRand) :
    (Gen.Random.next_u64 rng).2.state = rng.state + Gen.Random.WYP0_V42 := by
  rfl

theorem w1rand_next_advances_state (state : UInt64) :
    (Gen.Random.w1rand_next state).2 = state + Gen.Random.WYP0_V42 := by
  rfl

theorem fast_range_biased_u64_lt_range (word range : UInt64) (hr : 0 < range.toNat) :
    (Gen.Random.fast_range_biased_u64 word range).toNat < range.toNat := by
  unfold Gen.Random.fast_range_biased_u64 Gen.Random.mul_wide_u64
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hspec := mul_wide_pair word range
  have hw : word.toNat < 2 ^ 64 := word.toBitVec.isLt
  have hlt : word.toNat * range.toNat < 2 ^ 64 * range.toNat :=
    Nat.mul_lt_mul_of_pos_right hw hr
  have hhi_mul : (Hiss.mulhi_u64 word range).toNat * 2 ^ 64 < range.toNat * 2 ^ 64 := by
    rw [Nat.mul_comm range.toNat (2 ^ 64)]
    omega
  exact Nat.lt_of_mul_lt_mul_right hhi_mul

theorem fast_range_biased_u64_zero_range (word : UInt64) :
    Gen.Random.fast_range_biased_u64 word 0 = 0 := by
  unfold Gen.Random.fast_range_biased_u64 Gen.Random.mul_wide_u64
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hspec := mul_wide_pair word 0
  have h0 : word.toNat * (0 : UInt64).toNat = 0 := by simp
  rw [h0] at hspec
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (Hiss.mulhi_u64 word 0).toNat = 0
  omega

theorem fast_range_unbiased_u64_le_one (rng : Gen.Random.WyRand) (range : UInt64)
    (h : range ≤ 1) :
    Gen.Random.fast_range_unbiased_u64 rng range = .ok (0, rng) := by
  unfold Gen.Random.fast_range_unbiased_u64
  simp [h, pure, Except.pure]

-- wasm/module.goose (`defer` rollback decoders)

theorem parse_limits_oob_rollback (data : Array UInt8) (cursor : Int64)
    (allow_mem64 allow_shared : Bool)
    (h : cursor < 0 ∨ Hiss.len data ≤ cursor) :
    Gen.Module.parse_limits data cursor allow_mem64 allow_shared = .ok ({}, false, cursor) := by
  unfold Gen.Module.parse_limits
  rw [ite_eq_left (by simp [h])]; rfl

theorem parse_limits_rejects_mem64_when_disabled (data : Array UInt8) (cursor : Int64)
    (allow_shared : Bool)
    (hpos : 0 ≤ cursor.toInt) (hlt : cursor.toInt.toNat < data.size) (hsz : data.size < 2 ^ 63)
    (hflag : data[cursor.toInt.toNat]'hlt = 0x04 ∨ data[cursor.toInt.toNat]'hlt = 0x05) :
    Gen.Module.parse_limits data cursor false allow_shared = .ok ({}, false, cursor) := by
  unfold Gen.Module.parse_limits
  have hlen := len_toInt data hsz
  have hge0 : cursor ≥ 0 := Int64.le_iff_toInt_le.mpr (by change (0 : Int) ≤ cursor.toInt; omega)
  have hlt_len : cursor < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by rw [hlen]; omega)
  rw [ite_eq_right (by simp [hge0, hlt_len])]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Hiss.get_of_bounds data cursor hpos hlt]
  rcases hflag with h4 | h5
  · rw [h4]; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp only [show ((0x04 : UInt8) == 0x00) = false by decide,
      show ((0x04 : UInt8) == 0x01) = false by decide,
      show ((0x04 : UInt8) == 0x03) = false by decide,
      Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  · rw [h5]; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp only [show ((0x05 : UInt8) == 0x00) = false by decide,
      show ((0x05 : UInt8) == 0x01) = false by decide,
      show ((0x05 : UInt8) == 0x03) = false by decide,
      Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]

theorem parse_limits_rejects_invalid_flag_rollback (data : Array UInt8) (cursor : Int64)
    (allow_mem64 allow_shared : Bool)
    (hpos : 0 ≤ cursor.toInt) (hlt : cursor.toInt.toNat < data.size) (hsz : data.size < 2 ^ 63)
    (hflag : data[cursor.toInt.toNat]'hlt ≠ 0x00 ∧ data[cursor.toInt.toNat]'hlt ≠ 0x01 ∧
      data[cursor.toInt.toNat]'hlt ≠ 0x03 ∧ data[cursor.toInt.toNat]'hlt ≠ 0x04 ∧
      data[cursor.toInt.toNat]'hlt ≠ 0x05 ∧ data[cursor.toInt.toNat]'hlt ≠ 0x07) :
    Gen.Module.parse_limits data cursor allow_mem64 allow_shared = .ok ({}, false, cursor) := by
  unfold Gen.Module.parse_limits
  have hlen := len_toInt data hsz
  have hge0 : cursor ≥ 0 := Int64.le_iff_toInt_le.mpr (by change (0 : Int) ≤ cursor.toInt; omega)
  have hlt_len : cursor < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by rw [hlen]; omega)
  rw [ite_eq_right (by simp [hge0, hlt_len])]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Hiss.get_of_bounds data cursor hpos hlt]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  obtain ⟨h0, h1, h3, h4, h5, h7⟩ := hflag
  have hb0 : (data[cursor.toInt.toNat]'hlt == 0x00) = false := beq_eq_false_iff_ne.mpr h0
  have hb1 : (data[cursor.toInt.toNat]'hlt == 0x01) = false := beq_eq_false_iff_ne.mpr h1
  have hb3 : (data[cursor.toInt.toNat]'hlt == 0x03) = false := beq_eq_false_iff_ne.mpr h3
  have hb4 : (data[cursor.toInt.toNat]'hlt == 0x04) = false := beq_eq_false_iff_ne.mpr h4
  have hb5 : (data[cursor.toInt.toNat]'hlt == 0x05) = false := beq_eq_false_iff_ne.mpr h5
  have hb7 : (data[cursor.toInt.toNat]'hlt == 0x07) = false := beq_eq_false_iff_ne.mpr h7
  simp only [hb0, hb1, hb3, hb4, hb5, hb7, Bool.or_false, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, Bool.not_false]

theorem parse_limits_u32_no_max_single (min_b : UInt8) (h : min_b.toNat < 128) :
    Gen.Module.parse_limits #[0x00, min_b] 0 false false =
      .ok ({ min := Hiss.cast min_b, max := 0, min64 := Hiss.cast min_b, max64 := 0,
             has_max := false, is_mem64 := false, is_shared := false }, true, 2) := by
  unfold Gen.Module.parse_limits Gen.Module.decode_u32_leb Gen.Module.decode_uleb
  have h80 : min_b &&& 0x80 = 0 := by
    apply UInt8.toBitVec_inj.mp
    have hlt_bv : min_b.toBitVec < (128 : BitVec 8) := BitVec.lt_def.mpr h
    bv_decide
  have hlen2 : (Hiss.len (#[0x00, min_b] : Array UInt8)).toInt = 2 := by
    exact Hiss.int64_toInt_ofNat_lt (by simp)
  have hget0 : Hiss.get #[0x00, min_b] 0 = .ok 0x00 := by
    rw [Hiss.get_of_bounds #[0x00, min_b] 0 (by decide) (by simp)]; rfl
  have hget1 : Hiss.get #[0x00, min_b] 1 = .ok min_b := by
    rw [Hiss.get_of_bounds #[0x00, min_b] 1 (by decide) (by simp)]; rfl
  have hlt0 : (0 : Int64) < Hiss.len (#[0x00, min_b] : Array UInt8) :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hlen2]; decide)
  have hlt1 : (1 : Int64) < Hiss.len (#[0x00, min_b] : Array UInt8) :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hlen2]; decide)
  have hcu64 : (Hiss.cast (Hiss.cast min_b : UInt32) : UInt64) = (Hiss.cast min_b : UInt64) := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    have hb := min_b.toBitVec.isLt
    change (min_b.toNat % 2 ^ 32) % 2 ^ 64 = min_b.toNat % 2 ^ 64; omega
  have hcu32 : (Hiss.cast (Hiss.cast min_b : UInt64) : UInt32) = (Hiss.cast min_b : UInt32) := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    have hb := min_b.toBitVec.isLt
    change (min_b.toNat % 2 ^ 64) % 2 ^ 32 = min_b.toNat % 2 ^ 32; omega
  rw [ite_eq_right (by simp [hlt0])]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hget0]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [BEq.rfl, Bool.true_or, ↓reduceIte, show (0 : Int64) + 1 = 1 by decide]
  rw [ite_eq_right (by simp [hlt1])]
  rw [hget1]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [h80, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show ((0x00 : UInt8) == 0x01) = false by decide,
    show ((0x00 : UInt8) == 0x03) = false by decide,
    Bool.or_false,
    show (1 : Int64) + 1 = 2 by decide, hcu32, hcu64]

theorem parse_limits_u32_rejects_min_gt_max_rollback :
    Gen.Module.parse_limits #[0x01, 5, 4] 0 false false = .ok ({}, false, 0) := by
  decide

theorem parse_limits_u32_with_max_valid :
    Gen.Module.parse_limits #[0x01, 2, 8] 0 false false =
      .ok ({ min := 2, max := 8, min64 := 2, max64 := 8, has_max := true, is_mem64 := false,
             is_shared := false },
           true, 3) := by
  decide

theorem parse_limits_shared_with_max_valid :
    Gen.Module.parse_limits #[0x03, 1, 4] 0 false true =
      .ok ({ min := 1, max := 4, min64 := 1, max64 := 4, has_max := true, is_mem64 := false,
             is_shared := true },
           true, 3) := by
  decide

theorem parse_limits_shared_rejects_no_max_rollback :
    Gen.Module.parse_limits #[0x02, 1] 0 false true = .ok ({}, false, 0) := by
  decide

theorem parse_limits_mem64_with_max_valid :
    Gen.Module.parse_limits #[0x05, 1, 10] 0 true false =
      .ok ({ min := 1, max := 10, min64 := 1, max64 := 10, has_max := true, is_mem64 := true,
             is_shared := false },
           true, 3) := by
  decide

theorem parse_limits_mem64_rejects_min_gt_max_rollback :
    Gen.Module.parse_limits #[0x05, 10, 9] 0 true false = .ok ({}, false, 0) := by
  decide

theorem decode_val_type_ext_oob_rollback (data : Array UInt8) (cursor num_types : Int64)
    (h : cursor < 0 ∨ Hiss.len data ≤ cursor) :
    Gen.Module.decode_val_type_ext data cursor num_types =
      .ok (.EmptyBlock, 0, false, cursor) := by
  unfold Gen.Module.decode_val_type_ext
  rw [ite_eq_left (by simp [h])]; rfl

theorem decode_val_type_ext_rejects_empty_block_rollback :
    Gen.Module.decode_val_type_ext #[0x40] 0 0 = .ok (.EmptyBlock, 0, false, 0) := by
  decide

theorem decode_val_type_ext_rejects_oob_concrete_rollback :
    Gen.Module.decode_val_type_ext #[0x64, 0x01] 0 1 = .ok (.EmptyBlock, 0, false, 0) := by
  decide

theorem decode_val_type_ext_non_null_concrete :
    Gen.Module.decode_val_type_ext #[0x64, 0x02] 0 3 =
      .ok (.FuncRef, Gen.Module.REFQ_NON_NULL ||| Gen.Module.REFQ_CONCRETE ||| 2, true, 2) := by
  decide

theorem parse_global_type_rejects_bad_mut :
    Gen.Decode.parse_global_type #[0x7F, 0x02] 0 0 = .ok ({}, .InvalidCodeBody, 2) := by
  decide

theorem parse_global_type_valid_mut_i32 :
    Gen.Decode.parse_global_type #[0x7F, 0x01] 0 0 =
      .ok ({ val_type := .I32, ref_qual := 0, is_mut := true }, .Ok, 2) := by
  decide

-- wasm/host.goose: host_lookup_handler

theorem host_lookup_handler_oob (table : Gen.Host.HostBindingTable) (idx : UInt32)
    (hsz : table.handler_ids.size < 2 ^ 63) (hoob : table.handler_ids.size ≤ idx.toNat) :
    Gen.Host.host_lookup_handler table idx = .ok (Gen.Host.HOST_HANDLER_UNBOUND, false) := by
  unfold Gen.Host.host_lookup_handler
  have hcast : (Hiss.cast idx : Int64).toInt = (idx.toNat : Int) := by
    have : idx.toNat < 2 ^ 32 := idx.toBitVec.isLt
    change (Int64.ofNat idx.toNat).toInt = _
    exact Hiss.int64_toInt_ofNat_lt (by omega)
  have hlt : ¬ ((Hiss.cast idx : Int64) < Hiss.len table.handler_ids) := by
    intro h
    have := Int64.lt_iff_toInt_lt.mp h
    rw [hcast, len_toInt table.handler_ids hsz] at this; omega
  simp [hlt, pure, Except.pure]

theorem host_lookup_handler_in_bounds (table : Gen.Host.HostBindingTable) (idx : UInt32)
    (hsz : table.handler_ids.size < 2 ^ 63) (hin : idx.toNat < table.handler_ids.size) :
    Gen.Host.host_lookup_handler table idx =
      .ok (table.handler_ids[idx.toNat],
           table.handler_ids[idx.toNat] != Gen.Host.HOST_HANDLER_UNBOUND) := by
  unfold Gen.Host.host_lookup_handler
  have hcast : (Hiss.cast idx : Int64).toInt = (idx.toNat : Int) := by
    have : idx.toNat < 2 ^ 32 := idx.toBitVec.isLt
    change (Int64.ofNat idx.toNat).toInt = _
    exact Hiss.int64_toInt_ofNat_lt (by omega)
  have hnn : 0 ≤ (Hiss.cast idx : Int64).toInt := by rw [hcast]; omega
  have hge0 : (Hiss.cast idx : Int64) ≥ 0 :=
    Int64.le_iff_toInt_le.mpr (by rw [hcast]; change (0 : Int) ≤ _; omega)
  have hlt : (Hiss.cast idx : Int64) < Hiss.len table.handler_ids :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hcast, len_toInt table.handler_ids hsz]; omega)
  have hnat : (Hiss.cast idx : Int64).toInt.toNat = idx.toNat := by rw [hcast]; omega
  have hbnd : (Hiss.cast idx : Int64).toInt.toNat < table.handler_ids.size := by rw [hnat]; exact hin
  rw [ite_eq_right (by simp [hge0, hlt])]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Hiss.get_of_bounds table.handler_ids (Hiss.cast idx : Int64) hnn hbnd]
  have heq : table.handler_ids[(Hiss.cast idx : Int64).toInt.toNat]'hbnd =
      table.handler_ids[idx.toNat] := by
    congr 1
  rw [heq]

-- wasm/vfs.goose: vfs_check_iovs

theorem vfs_check_iovs_neg_len (mem : Gen.Vfs.Memory) (iovs_ptr iovs_len out_ptr : Int32)
    (hneg : iovs_len < 0) :
    Gen.Vfs.vfs_check_iovs mem iovs_ptr iovs_len out_ptr =
      (0, 0, 0, Gen.Vfs.WASI_ERRNO_INVAL) := by
  unfold Gen.Vfs.vfs_check_iovs
  have hnot : ¬ (iovs_len ≥ 0) := by
    intro hge
    have h1 := Int32.lt_iff_toInt_lt.mp hneg
    have h2 := Int32.le_iff_toInt_le.mp hge
    omega
  simp [hnot]

theorem vfs_check_iovs_mul8_no_overflow (iovs_len : Int32) (hnn : 0 ≤ iovs_len.toInt) :
    ((Hiss.cast iovs_len : UInt64) * 8).toNat = iovs_len.toInt.toNat * 8 ∧
    iovs_len.toInt.toNat * 8 < 2 ^ 34 := by
  have hi := iovs_len.toBitVec.isLt
  have hmax : iovs_len.toInt < 2 ^ 31 := by
    change iovs_len.toBitVec.toInt < 2 ^ 31
    rw [BitVec.toInt]; split <;> omega
  have hcast : (Hiss.cast iovs_len : UInt64).toNat = iovs_len.toInt.toNat := by
    change (BitVec.ofInt 64 iovs_len.toInt).toNat = iovs_len.toInt.toNat
    have := BitVec.toNat_ofInt (n := 64) iovs_len.toInt
    rw [this]; omega
  constructor
  · change ((Hiss.cast iovs_len : UInt64).toBitVec * (8 : BitVec 64)).toNat = _
    rw [BitVec.toNat_mul, show (Hiss.cast iovs_len : UInt64).toBitVec.toNat =
      iovs_len.toInt.toNat from hcast, show (8 : BitVec 64).toNat = 8 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  · omega

-- wasm/ir_builder.goose: ctrl_branch_arity

theorem ctrl_branch_arity_loop (cf : Gen.IrBuilder.CompCtrl)
    (h : cf.kind = Gen.IrBuilder.CTRL_KIND_LOOP) :
    Gen.IrBuilder.ctrl_branch_arity cf = (Hiss.cast cf.params_arity : Int64) := by
  unfold Gen.IrBuilder.ctrl_branch_arity
  simp [h]

theorem ctrl_branch_arity_non_loop (cf : Gen.IrBuilder.CompCtrl)
    (h : cf.kind ≠ Gen.IrBuilder.CTRL_KIND_LOOP) :
    Gen.IrBuilder.ctrl_branch_arity cf = (Hiss.cast cf.results_arity : Int64) := by
  unfold Gen.IrBuilder.ctrl_branch_arity
  simp [h]

end GoslingProofs.Wave3RuntimeProps
