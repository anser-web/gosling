-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Interp
import GoslingProofs.Gen.InterpCold
import GoslingProofs.Gen.IrBuilder
import GoslingProofs.Gen.Jit
import GoslingProofs.Gen.Linker
import GoslingProofs.Gen.Types

namespace GoslingProofs.InterpProps

open GoslingProofs.BitLemmas

-- wasm/interp.goose: interp_const64

theorem interp_const64_fast_path (c256 consts : Array UInt64) (idx : UInt32)
    (hc : c256.size = 256) (hi : idx.toNat < 256) :
    Gen.Interp.interp_const64 c256 consts idx = .ok c256[idx.toNat] := by
  unfold Gen.Interp.interp_const64
  have hlen : (Hiss.len c256).toInt = 256 := by
    change (Int64.ofNat c256.size).toInt = 256
    rw [Hiss.int64_toInt_ofNat_lt (by omega : c256.size < 2 ^ 63), hc]; rfl
  have hlen_eq : (Hiss.len c256 == (256 : Int64)) = true := by
    apply beq_iff_eq.mpr
    apply Int64.toInt_inj.mp
    rw [hlen]; decide
  have hcast : (Hiss.cast idx : Int64).toInt = (idx.toNat : Int) := by
    have hlt := idx.toBitVec.isLt
    change (Int64.ofNat idx.toNat).toInt = (idx.toNat : Int)
    exact Hiss.int64_toInt_ofNat_lt (by change idx.toBitVec.toNat < 2 ^ 63; omega)
  have hlt : (Hiss.cast idx : Int64) < (256 : Int64) :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hcast]; change (idx.toNat : Int) < 256; omega)
  have hidx_cast : (Hiss.cast (Hiss.cast idx : UInt8) : Int64).toInt = (idx.toNat : Int) := by
    have hu8 : (Hiss.cast idx : UInt8).toNat = idx.toNat := by
      change idx.toNat % 256 = idx.toNat
      exact Nat.mod_eq_of_lt hi
    change (Int64.ofNat (Hiss.cast idx : UInt8).toNat).toInt = (idx.toNat : Int)
    rw [hu8]
    exact Hiss.int64_toInt_ofNat_lt (by omega)
  have hget : Hiss.get c256 (Hiss.cast (Hiss.cast idx : UInt8) : Int64) = .ok c256[idx.toNat] := by
    have hnn : 0 ≤ (Hiss.cast (Hiss.cast idx : UInt8) : Int64).toInt := by rw [hidx_cast]; omega
    have hbn : (Hiss.cast (Hiss.cast idx : UInt8) : Int64).toInt.toNat < c256.size := by
      rw [hidx_cast]; omega
    rw [Hiss.get_of_bounds c256 _ hnn hbn]
    have hnat : (Hiss.cast (Hiss.cast idx : UInt8) : Int64).toInt.toNat = idx.toNat := by
      rw [hidx_cast]; omega
    have heq_elem : c256[(Hiss.cast (Hiss.cast idx : UInt8) : Int64).toInt.toNat]'hbn = c256[idx.toNat] := by
      congr 1
    exact congrArg Except.ok heq_elem
  simp only [hlt, decide_true, hlen_eq, Bool.and_self, ↓reduceIte]
  exact hget

theorem interp_const64_oob_zero (c256 consts : Array UInt64) (idx : UInt32)
    (hfast : ¬ (idx.toNat < 256 ∧ c256.size = 256))
    (hc : c256.size < 2 ^ 63) (hcs : consts.size < 2 ^ 63)
    (hoob : consts.size ≤ idx.toNat) :
    Gen.Interp.interp_const64 c256 consts idx = .ok 0 := by
  unfold Gen.Interp.interp_const64
  have hcast : (Hiss.cast idx : Int64).toInt = (idx.toNat : Int) := by
    have hlt := idx.toBitVec.isLt
    change (Int64.ofNat idx.toNat).toInt = (idx.toNat : Int)
    exact Hiss.int64_toInt_ofNat_lt (by change idx.toBitVec.toNat < 2 ^ 63; omega)
  have hclen : (Hiss.len c256).toInt = (c256.size : Int) := Hiss.int64_toInt_ofNat_lt hc
  have hklen : (Hiss.len consts).toInt = (consts.size : Int) := Hiss.int64_toInt_ofNat_lt hcs
  have hnf : ¬ ((Hiss.cast idx : Int64) < (256 : Int64) ∧ Hiss.len c256 == (256 : Int64)) := by
    rintro ⟨hlt, heq⟩
    apply hfast
    constructor
    · have := Int64.lt_iff_toInt_lt.mp hlt; rw [hcast] at this; change (idx.toNat : Int) < 256 at this; omega
    · have := congrArg Int64.toInt (beq_iff_eq.mp heq); rw [hclen] at this
      change (c256.size : Int) = 256 at this; omega
  have hnb : ¬ ((Hiss.cast idx : Int64) < Hiss.len consts) := by
    intro hlt
    have := Int64.lt_iff_toInt_lt.mp hlt
    rw [hcast, hklen] at this; omega
  have hnf_b : (decide ((Hiss.cast idx : Int64) < (256 : Int64)) &&
      (Hiss.len c256 == (256 : Int64))) = false := by
    by_cases h1 : (Hiss.cast idx : Int64) < (256 : Int64)
    · have h2 : (Hiss.len c256 == (256 : Int64)) = false := by
        cases hb : (Hiss.len c256 == (256 : Int64))
        · rfl
        · exact absurd ⟨h1, hb⟩ hnf
      simp [h1, h2]
    · simp [h1]
  simp only [hnf_b, Bool.false_eq_true, ↓reduceIte, hnb, decide_false, Bool.and_false,
    Bool.not_false]
  rfl

-- wasm/interp_cold.goose: charge_bulk_fuel & fail_exec

theorem charge_bulk_fuel_disabled (exec : Gen.InterpCold.ExecState) (count : UInt32)
    (h : exec.fuel_on = false) :
    Gen.InterpCold.charge_bulk_fuel exec count = (true, exec) := by
  unfold Gen.InterpCold.charge_bulk_fuel
  simp [h]

theorem charge_bulk_fuel_small_free (exec : Gen.InterpCold.ExecState) (count : UInt32)
    (h : count.toNat < 64) :
    Gen.InterpCold.charge_bulk_fuel exec count = (true, exec) := by
  unfold Gen.InterpCold.charge_bulk_fuel
  have hcost : Hiss.shr (Hiss.cast count : UInt64) 6 = 0 := by
    apply uint64_ext_toBitVec
    rw [shr_u64_nat_bv, Hiss.cast_u32_u64_eq]
    apply BitVec.eq_of_toNat_eq
    change ((count.toBitVec.setWidth 64).toNat >>> (6 % 64)) = 0
    have hlt := count.toBitVec.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : count.toBitVec.toNat < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
    change count.toNat / 64 = 0
    omega
  rw [hcost]
  simp

theorem charge_bulk_fuel_sufficient (exec : Gen.InterpCold.ExecState) (count : UInt32)
    (hon : exec.fuel_on = true) (hge : Hiss.shr (Hiss.cast count : UInt64) 6 ≤ exec.fuel) :
    let cost := Hiss.shr (Hiss.cast count : UInt64) 6
    Gen.InterpCold.charge_bulk_fuel exec count =
      (true, { exec with fuel := exec.fuel - cost }) := by
  unfold Gen.InterpCold.charge_bulk_fuel
  have hnlt : ¬ (exec.fuel < Hiss.shr (Hiss.cast count : UInt64) 6) := by
    intro hlt
    exact absurd hge (by
      have := UInt64.lt_iff_toNat_lt.mp hlt
      intro hg; have := UInt64.le_iff_toNat_le.mp hg; omega)
  by_cases h0 : Hiss.shr (Hiss.cast count : UInt64) 6 = 0
  · simp only [Id.run, pure, hon, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0,
      beq_self_eq_true, UInt64.sub_zero]
    cases exec; simp at hon; subst hon; rfl
  · have hb0 : (Hiss.shr (Hiss.cast count : UInt64) 6 == 0) = false := beq_eq_false_iff_ne.mpr h0
    simp only [Id.run, pure, hon, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb0, hnlt]

theorem charge_bulk_fuel_insufficient (exec : Gen.InterpCold.ExecState) (count : UInt32)
    (hon : exec.fuel_on = true) (hlt : exec.fuel < Hiss.shr (Hiss.cast count : UInt64) 6) :
    Gen.InterpCold.charge_bulk_fuel exec count = (false, exec) := by
  unfold Gen.InterpCold.charge_bulk_fuel
  have hne : Hiss.shr (Hiss.cast count : UInt64) 6 ≠ 0 := by
    intro hz; rw [hz] at hlt
    have := UInt64.lt_iff_toNat_lt.mp hlt
    change exec.fuel.toNat < 0 at this; omega
  have hne_b : (Hiss.shr (Hiss.cast count : UInt64) 6 == 0) = false := beq_eq_false_iff_ne.mpr hne
  simp only [Id.run, pure, hon, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne_b, hlt]

theorem fail_exec_deactivates_and_traps (exec : Gen.InterpCold.ExecState)
    (trap : Gen.InterpCold.TrapCode) :
    Gen.InterpCold.fail_exec exec trap =
      ({ kind := Gen.InterpCold.StepKind.Trap, trap := trap }, { exec with active := false }) := by
  rfl

-- wasm/linker.goose: map_u32

theorem map_u32_oob_identity (tbl : Array UInt32) (idx : UInt32)
    (ht : tbl.size < 2 ^ 63) (hoob : tbl.size ≤ idx.toNat) :
    Gen.Linker.map_u32 tbl idx = .ok idx := by
  unfold Gen.Linker.map_u32
  have hcast : (Hiss.cast idx : Int64).toInt = (idx.toNat : Int) := by
    have hlt := idx.toBitVec.isLt
    change (Int64.ofNat idx.toNat).toInt = (idx.toNat : Int)
    exact Hiss.int64_toInt_ofNat_lt (by change idx.toBitVec.toNat < 2 ^ 63; omega)
  have hlen : (Hiss.len tbl).toInt = (tbl.size : Int) := Hiss.int64_toInt_ofNat_lt ht
  have hnlt : ¬ ((Hiss.cast idx : Int64) < Hiss.len tbl) := by
    intro hlt; have := Int64.lt_iff_toInt_lt.mp hlt; rw [hcast, hlen] at this; omega
  simp [hnlt, pure, Except.pure]

theorem map_u32_in_bounds (tbl : Array UInt32) (idx : UInt32)
    (ht : tbl.size < 2 ^ 63) (hib : idx.toNat < tbl.size) :
    Gen.Linker.map_u32 tbl idx = .ok tbl[idx.toNat] := by
  unfold Gen.Linker.map_u32
  have hcast : (Hiss.cast idx : Int64).toInt = (idx.toNat : Int) := by
    have hlt := idx.toBitVec.isLt
    change (Int64.ofNat idx.toNat).toInt = (idx.toNat : Int)
    exact Hiss.int64_toInt_ofNat_lt (by change idx.toBitVec.toNat < 2 ^ 63; omega)
  have hlen : (Hiss.len tbl).toInt = (tbl.size : Int) := Hiss.int64_toInt_ofNat_lt ht
  have hge : (Hiss.cast idx : Int64) ≥ (0 : Int64) :=
    Int64.le_iff_toInt_le.mpr (by rw [hcast]; change (0 : Int) ≤ idx.toNat; omega)
  have hlt : (Hiss.cast idx : Int64) < Hiss.len tbl :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hcast, hlen]; omega)
  have hget : Hiss.get tbl (Hiss.cast idx : Int64) = .ok tbl[idx.toNat] := by
    rw [Hiss.get_of_bounds tbl _ (by rw [hcast]; omega) (by rw [hcast]; omega)]
    exact congrArg Except.ok (by congr 1; rw [hcast]; omega)
  simp only [hge, hlt, decide_true, Bool.and_self, Bool.not_true]
  exact hget

-- wasm/jit.goose: jit_is_leader & jit_is_loop_head

theorem jit_is_leader_neg_defaults_true (bits : Array UInt64) (pc : Int64)
    (h : pc < 0) :
    Gen.Jit.jit_is_leader bits pc = .ok true := by
  unfold Gen.Jit.jit_is_leader
  have hng : ¬ (pc ≥ 0) := fun hg => absurd h (by
    have := Int64.le_iff_toInt_le.mp hg
    have := Int64.lt_iff_toInt_lt.mp h; omega)
  simp [hng, pure, Except.pure]

theorem jit_is_loop_head_neg_defaults_false (bits : Array UInt64) (pc : Int64)
    (h : pc < 0) :
    Gen.Jit.jit_is_loop_head bits pc = .ok false := by
  unfold Gen.Jit.jit_is_loop_head
  have hng : ¬ (pc ≥ 0) := fun hg => absurd h (by
    have := Int64.le_iff_toInt_le.mp hg
    have := Int64.lt_iff_toInt_lt.mp h; omega)
  simp [hng, pure, Except.pure]

theorem jit_is_leader_eq_loop_head_in_bounds (bits : Array UInt64) (pc : Int64)
    (hge : pc ≥ 0) (hlt : Hiss.shr pc 6 < Hiss.len bits) :
    Gen.Jit.jit_is_leader bits pc = Gen.Jit.jit_is_loop_head bits pc := by
  unfold Gen.Jit.jit_is_leader Gen.Jit.jit_is_loop_head
  simp [hge, hlt]

-- wasm/types.goose: val/as roundtrips & func_type_equals

theorem as_u32_val_u32 (v : UInt32) :
    Gen.Types.as_u32 (Gen.Types.val_u32 v) = v := by
  apply uint32_ext_toBitVec
  unfold Gen.Types.as_u32 Gen.Types.val_u32
  simp only [Id.run, pure, Hiss.cast_u32_u64_eq, Hiss.cast_u64_u32_eq,
    UInt32.toBitVec_ofBitVec]
  bv_decide

theorem as_u64_val_u64 (v : UInt64) :
    Gen.Types.as_u64 (Gen.Types.val_u64 v) = v := rfl

theorem as_i32_val_i32 (v : Int32) :
    Gen.Types.as_i32 (Gen.Types.val_i32 v) = v := by
  unfold Gen.Types.as_i32 Gen.Types.val_i32
  apply Int32.toBitVec_inj.mp
  simp only [Id.run, pure, Hiss.cast_i32_u32_eq, Hiss.cast_u32_u64_eq,
    Hiss.cast_u64_u32_eq, Hiss.cast_u32_i32_eq]
  change (v.toBitVec.setWidth 64).setWidth 32 = v.toBitVec
  bv_decide

theorem as_i64_val_i64 (v : Int64) :
    Gen.Types.as_i64 (Gen.Types.val_i64 v) = v := by
  unfold Gen.Types.as_i64 Gen.Types.val_i64
  apply Int64.toBitVec_inj.mp
  simp only [Id.run, pure, Hiss.cast_i64_u64_eq, Hiss.cast_u64_i64_eq]
  rfl

theorem func_type_equals_refl (type_vals : Array Gen.Types.ValType) (a : Gen.Types.FuncType)
    (hvals : type_vals.size < 2 ^ 63)
    (hp : a.param_start.toNat + a.param_len.toNat ≤ type_vals.size)
    (hr : a.result_start.toNat + a.result_len.toNat ≤ type_vals.size) :
    Gen.Types.func_type_equals type_vals a a = .ok true := by
  unfold Gen.Types.func_type_equals
  have hlen : (Hiss.len type_vals).toInt = (type_vals.size : Int) := Hiss.int64_toInt_ofNat_lt hvals
  have hps : (Hiss.cast a.param_start : Int64).toInt = (a.param_start.toNat : Int) := by
    change (Int64.ofNat a.param_start.toNat).toInt = (a.param_start.toNat : Int)
    exact Hiss.int64_toInt_ofNat_lt (by omega)
  have hpl : (Hiss.cast a.param_len : Int64).toInt = (a.param_len.toNat : Int) := by
    change (Int64.ofNat a.param_len.toNat).toInt = (a.param_len.toNat : Int)
    exact Hiss.int64_toInt_ofNat_lt (by omega)
  have hrs : (Hiss.cast a.result_start : Int64).toInt = (a.result_start.toNat : Int) := by
    change (Int64.ofNat a.result_start.toNat).toInt = (a.result_start.toNat : Int)
    exact Hiss.int64_toInt_ofNat_lt (by omega)
  have hrl : (Hiss.cast a.result_len : Int64).toInt = (a.result_len.toNat : Int) := by
    change (Int64.ofNat a.result_len.toNat).toInt = (a.result_len.toNat : Int)
    exact Hiss.int64_toInt_ofNat_lt (by omega)
  have hpe_int : ((Hiss.cast a.param_start : Int64) + (Hiss.cast a.param_len : Int64)).toInt =
      (a.param_start.toNat + a.param_len.toNat : Int) := by
    rw [Int64.toInt_add, hps, hpl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hre_int : ((Hiss.cast a.result_start : Int64) + (Hiss.cast a.result_len : Int64)).toInt =
      (a.result_start.toNat + a.result_len.toNat : Int) := by
    rw [Int64.toInt_add, hrs, hrl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hps_ge : (Hiss.cast a.param_start : Int64) ≥ 0 :=
    Int64.le_iff_toInt_le.mpr (by rw [hps]; change (0 : Int) ≤ _; omega)
  have hps_le : (Hiss.cast a.param_start : Int64) ≤
      (Hiss.cast a.param_start : Int64) + (Hiss.cast a.param_len : Int64) :=
    Int64.le_iff_toInt_le.mpr (by rw [hps, hpe_int]; omega)
  have hpe_le : (Hiss.cast a.param_start : Int64) + (Hiss.cast a.param_len : Int64) ≤
      Hiss.len type_vals := Int64.le_iff_toInt_le.mpr (by rw [hpe_int, hlen]; omega)
  have hrs_ge : (Hiss.cast a.result_start : Int64) ≥ 0 :=
    Int64.le_iff_toInt_le.mpr (by rw [hrs]; change (0 : Int) ≤ _; omega)
  have hrs_le : (Hiss.cast a.result_start : Int64) ≤
      (Hiss.cast a.result_start : Int64) + (Hiss.cast a.result_len : Int64) :=
    Int64.le_iff_toInt_le.mpr (by rw [hrs, hre_int]; omega)
  have hre_le : (Hiss.cast a.result_start : Int64) + (Hiss.cast a.result_len : Int64) ≤
      Hiss.len type_vals := Int64.le_iff_toInt_le.mpr (by rw [hre_int, hlen]; omega)
  have hsp : Hiss.slice type_vals (Hiss.cast a.param_start : Int64)
      ((Hiss.cast a.param_start : Int64) + (Hiss.cast a.param_len : Int64)) =
      .ok (type_vals.extract a.param_start.toNat (a.param_start.toNat + a.param_len.toNat)) := by
    rw [Hiss.slice_of_bounds type_vals _ _ (by rw [hps]; omega) (by rw [hps, hpe_int]; omega)
      (by rw [hpe_int]; omega)]
    exact congrArg Except.ok (by congr 1 <;> omega)
  have hsr : Hiss.slice type_vals (Hiss.cast a.result_start : Int64)
      ((Hiss.cast a.result_start : Int64) + (Hiss.cast a.result_len : Int64)) =
      .ok (type_vals.extract a.result_start.toNat (a.result_start.toNat + a.result_len.toNat)) := by
    rw [Hiss.slice_of_bounds type_vals _ _ (by rw [hrs]; omega) (by rw [hrs, hre_int]; omega)
      (by rw [hre_int]; omega)]
    exact congrArg Except.ok (by congr 1 <;> omega)
  simp only [beq_self_eq_true, Bool.and_self, Bool.not_true,
    hps_ge, hps_le, hpe_le, hrs_ge, hrs_le, hre_le, decide_true]
  rw [hsp]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [beq_self_eq_true, Bool.not_true]
  rw [hsr]
  simp

theorem func_type_equals_param_len_mismatch (type_vals : Array Gen.Types.ValType)
    (a b : Gen.Types.FuncType) (h : a.param_len ≠ b.param_len) :
    Gen.Types.func_type_equals type_vals a b = .ok false := by
  unfold Gen.Types.func_type_equals
  simp [beq_eq_false_iff_ne.mpr h, pure, Except.pure]

theorem func_type_equals_result_len_mismatch (type_vals : Array Gen.Types.ValType)
    (a b : Gen.Types.FuncType) (h : a.result_len ≠ b.result_len) :
    Gen.Types.func_type_equals type_vals a b = .ok false := by
  unfold Gen.Types.func_type_equals
  simp [beq_eq_false_iff_ne.mpr h, pure, Except.pure]

-- wasm/ir_builder.goose: decode_memarg

theorem decode_memarg_rejects_bad_align_raw (memories : Array Gen.IrBuilder.MemoryType)
    (align_byte : UInt8) (h : 128 ≤ align_byte.toNat) :
    Gen.IrBuilder.decode_memarg memories #[align_byte, 1, 0] 0 3 = .ok (0, 0, false, false, 2) := by
  have hlen : Hiss.len (#[align_byte, 1, 0] : Array UInt8) = 3 := by simp [Hiss.len]
  have hg : Hiss.get (#[align_byte, 1, 0] : Array UInt8) 0 = .ok align_byte := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hhi : (align_byte &&& 0x80) ≠ 0 := by
    intro hz
    have hbit : align_byte.toBitVec &&& 0x80#8 = 0#8 := congrArg UInt8.toBitVec hz
    have hule : (128#8 : BitVec 8) ≤ align_byte.toBitVec := BitVec.le_def.mpr h
    have hbv : ∀ x : BitVec 8, 128#8 ≤ x → (x &&& 0x80#8) ≠ 0#8 := by bv_decide
    exact hbv align_byte.toBitVec hule hbit
  have hne : (align_byte &&& 0x80 == 0) = false := beq_eq_false_iff_ne.mpr hhi
  have hs : Hiss.slice (#[align_byte, 1, 0] : Array UInt8) 1 3 = .ok #[1, 0] := by
    rw [Hiss.slice_of_bounds _ _ _ (by decide) (by decide) (by simp)]; rfl
  have hge128 : ¬ ((Hiss.cast (align_byte.toUInt64 &&& 127 ||| 128) : UInt32) < 128) := by
    intro hlt
    have hbv := UInt32.lt_iff_toBitVec_lt.mp hlt
    rw [Hiss.cast_u64_u32_eq] at hbv
    have hbv' : ((align_byte.toBitVec.setWidth 64 &&& 127#64 ||| 128#64).setWidth 32) < 128#32 := by
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt8.toBitVec_toUInt64,
        show UInt64.toBitVec 127 = 127#64 from rfl,
        show UInt64.toBitVec 128 = 128#64 from rfl,
        show UInt32.toBitVec 128 = 128#32 from rfl] at hbv
      exact hbv
    have hge : ∀ x : BitVec 8, ¬ (((x.setWidth 64 &&& 127#64 ||| 128#64).setWidth 32) < 128#32) := by
      bv_decide
    exact hge align_byte.toBitVec hbv'
  have hge128' : ¬ ((Hiss.cast ((Hiss.cast (align_byte &&& 0x7F) : UInt64) |||
      Hiss.shl (Hiss.cast ((1 : UInt8) &&& 0x7F) : UInt64) 7) : UInt32) < 128) := by
    have heq : (Hiss.cast (align_byte &&& 0x7F) : UInt64) |||
        Hiss.shl (Hiss.cast ((1 : UInt8) &&& 0x7F) : UInt64) 7 =
        align_byte.toUInt64 &&& 127 ||| 128 := by
      apply uint64_ext_toBitVec
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, Hiss.cast_u8_u64_eq,
        shl_u64_nat_bv, UInt8.toBitVec_and, UInt8.toBitVec_toUInt64]
      bv_decide
    rw [heq]; exact hge128
  have hzip : (#[(1 : UInt8), 0] : Array UInt8).zipIdx = #[(1, 0), (0, 1)] := by decide
  have huleb : Gen.IrBuilder.decode_uleb #[align_byte, 1, 0] 0 5 0xF0 =
      .ok ((Hiss.cast (align_byte &&& 0x7F) : UInt64) |||
        Hiss.shl (Hiss.cast ((1 : UInt8) &&& 0x7F) : UInt64) 7, true, 2) := by
    unfold Gen.IrBuilder.decode_uleb
    simp only [hlen, show (0 : Int64) ≥ 0 by decide, show (0 : Int64) < 3 by decide,
      decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure, hg, hne,
      show (0 + 1 : Int64) = 1 by decide,
      show Hiss.min ((1 : Int64) + 5 - 1) 3 = (3 : Int64) by decide,
      show (1 : Int64) ≥ 0 by decide, show (1 : Int64) ≤ 3 by decide,
      show (3 : Int64) ≤ 3 by decide]
    rw [hs]
    dsimp only
    rw [hzip]
    simp [forIn, Bind.bind, Except.bind, Pure.pure, Except.pure,
      show (1 : UInt64) &&& 127 = 1 by decide]
    rfl
  have hu32 : Gen.IrBuilder.decode_u32_leb #[align_byte, 1, 0] 0 =
      .ok ((Hiss.cast ((Hiss.cast (align_byte &&& 0x7F) : UInt64) |||
        Hiss.shl (Hiss.cast ((1 : UInt8) &&& 0x7F) : UInt64) 7) : UInt32), true, 2) := by
    unfold Gen.IrBuilder.decode_u32_leb
    dsimp only
    rw [huleb]; rfl
  unfold Gen.IrBuilder.decode_memarg
  dsimp only
  rw [hu32]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact ite_eq_left (by
    simp
    apply UInt32.le_iff_toBitVec_le.mpr
    have : ∀ x : BitVec 8, 128#32 ≤ (x.setWidth 32 &&& 127#32 ||| 128#32) := by bv_decide
    exact this align_byte.toBitVec)

theorem decode_memarg_mem0_valid_32 (align : UInt8) (off : UInt8)
    (ha : align.toNat ≤ 3) (ho : off.toNat < 128) :
    Gen.IrBuilder.decode_memarg #[{ limits := { is_mem64 := false } }] #[align, off] 0 3 =
      .ok (0, UInt64.ofNat off.toNat, false, true, 2) := by
  unfold Gen.IrBuilder.decode_memarg Gen.IrBuilder.decode_u32_leb Gen.IrBuilder.decode_uleb
  have ha_low : (align &&& 0x80) = 0 := by
    apply uint8_ext_toBitVec
    have : ∀ x : BitVec 8, x ≤ 3#8 → (x &&& 0x80#8) = 0#8 := by bv_decide
    exact this align.toBitVec (BitVec.le_def.mpr ha)
  have ho_low : (off &&& 0x80) = 0 := by
    apply uint8_ext_toBitVec
    have : ∀ x : BitVec 8, x < 128#8 → (x &&& 0x80#8) = 0#8 := by bv_decide
    exact this off.toBitVec (BitVec.lt_def.mpr ho)
  have hlen : Hiss.len (#[align, off] : Array UInt8) = 2 := by simp [Hiss.len]
  have hmlen : Hiss.len #[({ limits := { is_mem64 := false } } : Gen.IrBuilder.MemoryType)] = 1 := by
    simp [Hiss.len]
  have hg0 : Hiss.get (#[align, off] : Array UInt8) 0 = .ok align := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hg1 : Hiss.get (#[align, off] : Array UInt8) 1 = .ok off := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hm0 : Hiss.get #[({ limits := { is_mem64 := false } } : Gen.IrBuilder.MemoryType)] 0 =
      .ok { limits := { is_mem64 := false } } := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  have hau_eq : (Hiss.cast (Hiss.cast align : UInt64) : UInt32) = (Hiss.cast align : UInt32) := by
    apply uint32_ext_toBitVec
    rw [Hiss.cast_u64_u32_eq, Hiss.cast_u8_u64_eq, Hiss.cast_u8_u32_eq]
    bv_decide
  have hau_lt : (Hiss.cast align : UInt32) < 128 := by
    apply UInt32.lt_iff_toNat_lt.mpr
    rw [Hiss.cast_u8_u32_eq]
    change (align.toBitVec.setWidth 32).toNat < 128
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := align.toBitVec.isLt; omega : align.toBitVec.toNat < 2 ^ 32)]
    change align.toNat < 128; omega
  have h64z : ((Hiss.cast align : UInt32) &&& 0x40 == 0) = true := by
    apply beq_iff_eq.mpr; apply uint32_ext_toBitVec
    rw [UInt32.toBitVec_and, Hiss.cast_u8_u32_eq]
    have : ∀ x : BitVec 8, x ≤ 3#8 → (x.setWidth 32 &&& 0x40#32) = 0#32 := by bv_decide
    exact this align.toBitVec (BitVec.le_def.mpr ha)
  have hle3 : ((Hiss.cast align : UInt32) &&& 0x3F) ≤ 3 := by
    apply UInt32.le_iff_toBitVec_le.mpr
    rw [UInt32.toBitVec_and, Hiss.cast_u8_u32_eq]
    have : ∀ x : BitVec 8, x ≤ 3#8 → (x.setWidth 32 &&& 0x3F#32) ≤ 3#32 := by bv_decide
    exact this align.toBitVec (BitVec.le_def.mpr ha)
  have h64_bne : ((Hiss.cast align : UInt32) &&& 64 != 0) = false := by
    have hz : (Hiss.cast align : UInt32) &&& 64 = 0 := beq_iff_eq.mp h64z
    rw [hz]; decide
  simp only [hlen, hmlen, show (0 : Int64) ≥ 0 by decide, show (0 : Int64) < 2 by decide,
    show (1 : Int64) ≥ 0 by decide, show (1 : Int64) < 2 by decide,
    decide_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
    hg0, ha_low, beq_self_eq_true, hau_eq, hau_lt, hle3, h64_bne, hg1, ho_low,
    show (0 : Int64) + 1 = 1 by decide, show (Hiss.cast (0 : UInt32) : Int64) = 0 by decide, hm0]
  simp

theorem decode_memarg_rejects_align_gt_max :
    Gen.IrBuilder.decode_memarg #[{ limits := { is_mem64 := false } }] #[4, 0] 0 3 =
      .ok (0, 0, false, false, 1) := by decide

theorem decode_memarg_rejects_oob_mem_idx :
    Gen.IrBuilder.decode_memarg #[] #[0, 0] 0 3 = .ok (0, 0, false, false, 1) := by decide

theorem decode_memarg_mem64_flag :
    Gen.IrBuilder.decode_memarg #[{ limits := { is_mem64 := true } }] #[0, 0x80, 0x01] 0 3 =
      .ok (0, 128, true, true, 3) := by decide

end GoslingProofs.InterpProps
