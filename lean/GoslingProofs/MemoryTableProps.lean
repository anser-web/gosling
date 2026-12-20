-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Memory
import GoslingProofs.Gen.Table
import GoslingProofs.Gen.Stack
import GoslingProofs.Gen.Snapshot
import GoslingProofs.Gen.Exec

/-!
Wave 3 formal proofs for `wasm/memory.goose`, `wasm/table.goose`,
`wasm/stack.goose`, `wasm/snapshot.goose`, and `wasm/exec.goose`, unlocked by
`hiss v0.4.0` mutable `Struct&` with slice/buffer fields and `Hiss.set`.
-/

namespace GoslingProofs.MemoryTableProps

open GoslingProofs.BitLemmas

private theorem u64_isLt (x : UInt64) : x.toNat < 2 ^ 64 := x.toBitVec.isLt

private theorem len_toInt {α : Type} (a : Array α) (h : a.size < 2 ^ 63) :
    (Hiss.len a).toInt = (a.size : Int) :=
  Hiss.int64_toInt_ofNat_lt h

private theorem cast_u64_i64_toInt_of_lt (addr : UInt64) (h : addr.toNat < 2 ^ 63) :
    (Hiss.cast addr : Int64).toInt = (addr.toNat : Int) := by
  have heq : (Hiss.cast addr : Int64) = Int64.ofBitVec addr.toBitVec := Hiss.cast_u64_i64_eq addr
  rw [heq]
  change (addr.toBitVec).toInt = (addr.toNat : Int)
  rw [BitVec.toInt]
  have hlt : addr.toBitVec.toNat < 2 ^ 63 := h
  change (if 2 * addr.toBitVec.toNat < 2 ^ 64 then (addr.toBitVec.toNat : Int)
    else (addr.toBitVec.toNat : Int) - (2 ^ 64 : Int)) = (addr.toBitVec.toNat : Int)
  split <;> omega

private theorem cast_u32_i64_toInt (idx : UInt32) :
    (Hiss.cast idx : Int64).toInt = (idx.toNat : Int) := by
  have hlt : idx.toNat < 2 ^ 32 := idx.toBitVec.isLt
  change (Int64.ofNat idx.toNat).toInt = (idx.toNat : Int)
  exact Hiss.int64_toInt_ofNat_lt (by omega)

-- wasm/memory.goose

theorem memory_size_eq (mem : Gen.Memory.Memory) :
    Gen.Memory.memory_size mem = mem.pages := by
  rfl

private theorem u64_sub_toNat (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have hbv : (a - b).toNat = (a.toBitVec - b.toBitVec).toNat := rfl
  rw [hbv, BitVec.toNat_sub]
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hae : a.toBitVec.toNat = a.toNat := rfl
  have hbe : b.toBitVec.toNat = b.toNat := rfl
  rw [hae, hbe]
  have hrew : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem check_bounds_iff (mem : Gen.Memory.Memory) (offset size : UInt64) :
    Gen.Memory.check_bounds mem offset size = true ↔
      offset.toNat + size.toNat ≤ mem.byte_length.toNat := by
  unfold Gen.Memory.check_bounds
  simp only [Id.run, Pure.pure, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hsub⟩
    have h1 : offset.toNat ≤ mem.byte_length.toNat := UInt64.le_iff_toNat_le.mp hle
    have h2 : size.toNat ≤ (mem.byte_length - offset).toNat := UInt64.le_iff_toNat_le.mp hsub
    rw [u64_sub_toNat mem.byte_length offset h1] at h2
    omega
  · intro hsum
    have h1 : offset.toNat ≤ mem.byte_length.toNat := by omega
    refine ⟨UInt64.le_iff_toNat_le.mpr h1, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [u64_sub_toNat mem.byte_length offset h1]
    omega

theorem check_bounds_no_wrap (mem : Gen.Memory.Memory) (offset size : UInt64)
    (h : Gen.Memory.check_bounds mem offset size = true) :
    offset.toNat + size.toNat < 2 ^ 64 := by
  have hle := (check_bounds_iff mem offset size).mp h
  have hb := u64_isLt mem.byte_length
  omega

theorem load_u8_oob_traps (mem : Gen.Memory.Memory) (addr : UInt64)
    (hoob : mem.byte_length.toNat < addr.toNat + 1) :
    Gen.Memory.load_u8 mem addr = .ok (0, .MemoryOutOfBounds) := by
  unfold Gen.Memory.load_u8
  have hcb : Gen.Memory.check_bounds mem addr 1 = false := by
    cases hb : Gen.Memory.check_bounds mem addr 1
    · rfl
    · have := (check_bounds_iff mem addr 1).mp hb
      change addr.toNat + 1 ≤ mem.byte_length.toNat at this
      omega
  simp [hcb, pure, Except.pure]

theorem load_i8_s_oob_traps (mem : Gen.Memory.Memory) (addr : UInt64)
    (hoob : mem.byte_length.toNat < addr.toNat + 1) :
    Gen.Memory.load_i8_s mem addr = .ok (0, .MemoryOutOfBounds) := by
  unfold Gen.Memory.load_i8_s
  rw [load_u8_oob_traps mem addr hoob]
  rfl

theorem load_u16_le_oob_traps (mem : Gen.Memory.Memory) (addr : UInt64)
    (hoob : mem.byte_length.toNat < addr.toNat + 2) :
    Gen.Memory.load_u16_le mem addr = .ok (0, .MemoryOutOfBounds) := by
  unfold Gen.Memory.load_u16_le
  have hcb : Gen.Memory.check_bounds mem addr 2 = false := by
    cases hb : Gen.Memory.check_bounds mem addr 2
    · rfl
    · have := (check_bounds_iff mem addr 2).mp hb
      change addr.toNat + 2 ≤ mem.byte_length.toNat at this
      omega
  simp [hcb, pure, Except.pure]

theorem load_u32_le_oob_traps (mem : Gen.Memory.Memory) (addr : UInt64)
    (hoob : mem.byte_length.toNat < addr.toNat + 4) :
    Gen.Memory.load_u32_le mem addr = .ok (0, .MemoryOutOfBounds) := by
  unfold Gen.Memory.load_u32_le
  have hcb : Gen.Memory.check_bounds mem addr 4 = false := by
    cases hb : Gen.Memory.check_bounds mem addr 4
    · rfl
    · have := (check_bounds_iff mem addr 4).mp hb
      change addr.toNat + 4 ≤ mem.byte_length.toNat at this
      omega
  simp [hcb, pure, Except.pure]

theorem load_u64_le_oob_traps (mem : Gen.Memory.Memory) (addr : UInt64)
    (hoob : mem.byte_length.toNat < addr.toNat + 8) :
    Gen.Memory.load_u64_le mem addr = .ok (0, .MemoryOutOfBounds) := by
  unfold Gen.Memory.load_u64_le
  have hcb : Gen.Memory.check_bounds mem addr 8 = false := by
    cases hb : Gen.Memory.check_bounds mem addr 8
    · rfl
    · have := (check_bounds_iff mem addr 8).mp hb
      change addr.toNat + 8 ≤ mem.byte_length.toNat at this
      omega
  simp [hcb, pure, Except.pure]

theorem load_v128_oob_traps (mem : Gen.Memory.Memory) (addr : UInt64)
    (hoob : mem.byte_length.toNat < addr.toNat + 16) :
    Gen.Memory.load_v128 mem addr = .ok (0, 0, .MemoryOutOfBounds) := by
  unfold Gen.Memory.load_v128
  have hcb : Gen.Memory.check_bounds mem addr 16 = false := by
    cases hb : Gen.Memory.check_bounds mem addr 16
    · rfl
    · have := (check_bounds_iff mem addr 16).mp hb
      change addr.toNat + 16 ≤ mem.byte_length.toNat at this
      omega
  simp [hcb, pure, Except.pure]

theorem store_u8_oob_traps_unchanged (mem : Gen.Memory.Memory) (addr : UInt64) (val : UInt8)
    (hoob : mem.byte_length.toNat < addr.toNat + 1) :
    Gen.Memory.store_u8 mem addr val = .ok (.MemoryOutOfBounds, mem) := by
  unfold Gen.Memory.store_u8
  have hcb : Gen.Memory.check_bounds mem addr 1 = false := by
    cases hb : Gen.Memory.check_bounds mem addr 1
    · rfl
    · have := (check_bounds_iff mem addr 1).mp hb
      change addr.toNat + 1 ≤ mem.byte_length.toNat at this
      omega
  simp [hcb, pure, Except.pure]

theorem store_u8_in_bounds (mem : Gen.Memory.Memory) (addr : UInt64) (val : UInt8)
    (hbl : addr.toNat + 1 ≤ mem.byte_length.toNat)
    (hsz : addr.toNat < mem.bytes.size)
    (hlt : mem.bytes.size < 2 ^ 63) :
    ∃ (bytes' : Array UInt8) (hsz' : bytes'.size = mem.bytes.size),
      Gen.Memory.store_u8 mem addr val = .ok (.None, { mem with bytes := bytes' }) ∧
      bytes'[addr.toNat]'(by omega) = val ∧
      ∀ (j : Nat) (hj : j < mem.bytes.size), j ≠ addr.toNat →
        bytes'[j]'(by omega) = mem.bytes[j]'hj := by
  unfold Gen.Memory.store_u8
  have hcb : Gen.Memory.check_bounds mem addr 1 = true :=
    (check_bounds_iff mem addr 1).mpr hbl
  have hoff_int : (Hiss.cast addr : Int64).toInt = (addr.toNat : Int) :=
    cast_u64_i64_toInt_of_lt addr (by omega)
  have hlen_int : (Hiss.len mem.bytes).toInt = (mem.bytes.size : Int) := len_toInt mem.bytes hlt
  have hnn : 0 ≤ (Hiss.cast addr : Int64).toInt := by rw [hoff_int]; omega
  have hge0 : (Hiss.cast addr : Int64) ≥ 0 :=
    Int64.le_iff_toInt_le.mpr (by rw [hoff_int]; change (0 : Int) ≤ _; omega)
  have hlt_len : (Hiss.cast addr : Int64) < Hiss.len mem.bytes :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hoff_int, hlen_int]; omega)
  have hnat : (Hiss.cast addr : Int64).toInt.toNat = addr.toNat := by rw [hoff_int]; omega
  have hbnd : (Hiss.cast addr : Int64).toInt.toNat < mem.bytes.size := by rw [hnat]; exact hsz
  refine ⟨mem.bytes.set (Hiss.cast addr : Int64).toInt.toNat val hbnd, Array.size_set hbnd, ?_, ?_, ?_⟩
  · simp only [hcb, ↓reduceIte, hge0, hlt_len, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true]
    rw [Hiss.set_of_bounds mem.bytes (Hiss.cast addr : Int64) val hnn hbnd]
    rfl
  · rw [Array.getElem_set]
    rw [ite_eq_left (show (Hiss.cast addr : Int64).toInt.toNat = addr.toNat from hnat)]
  · intro j hj hne
    rw [Array.getElem_set]
    rw [ite_eq_right (show (Hiss.cast addr : Int64).toInt.toNat ≠ j by rw [hnat]; exact Ne.symm hne)]

theorem store_load_u8_roundtrip (mem : Gen.Memory.Memory) (addr : UInt64) (val : UInt8)
    (hbl : addr.toNat + 1 ≤ mem.byte_length.toNat)
    (hsz : addr.toNat < mem.bytes.size)
    (hlt : mem.bytes.size < 2 ^ 63) :
    ∃ mem', Gen.Memory.store_u8 mem addr val = .ok (.None, mem') ∧
      Gen.Memory.load_u8 mem' addr = .ok (val, .None) := by
  obtain ⟨bytes', hsz', hst, hget, _⟩ := store_u8_in_bounds mem addr val hbl hsz hlt
  refine ⟨{ mem with bytes := bytes' }, hst, ?_⟩
  unfold Gen.Memory.load_u8
  have hcb : Gen.Memory.check_bounds { mem with bytes := bytes' } addr 1 = true :=
    (check_bounds_iff { mem with bytes := bytes' } addr 1).mpr hbl
  have hoff_int : (Hiss.cast addr : Int64).toInt = (addr.toNat : Int) :=
    cast_u64_i64_toInt_of_lt addr (by omega)
  have hlen_int : (Hiss.len bytes').toInt = (bytes'.size : Int) :=
    len_toInt bytes' (by omega)
  have hnn : 0 ≤ (Hiss.cast addr : Int64).toInt := by rw [hoff_int]; omega
  have hge0 : (Hiss.cast addr : Int64) ≥ 0 :=
    Int64.le_iff_toInt_le.mpr (by rw [hoff_int]; change (0 : Int) ≤ _; omega)
  have hlt_len : (Hiss.cast addr : Int64) < Hiss.len bytes' :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hoff_int, hlen_int]; omega)
  have hnat : (Hiss.cast addr : Int64).toInt.toNat = addr.toNat := by rw [hoff_int]; omega
  have hbnd : (Hiss.cast addr : Int64).toInt.toNat < bytes'.size := by rw [hnat]; omega
  simp only [hcb, ↓reduceIte, hge0, hlt_len, decide_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true]
  rw [Hiss.get_of_bounds bytes' (Hiss.cast addr : Int64) hnn hbnd]
  have hclamp : addr.toInt64.toNatClampNeg = addr.toNat := by
    have : (Hiss.cast addr : Int64) = addr.toInt64 := Hiss.cast_u64_i64_eq addr
    rw [← this]
    change (Hiss.cast addr : Int64).toInt.toNat = addr.toNat
    exact hnat
  have helem : bytes'[(Hiss.cast addr : Int64).toInt.toNat]'hbnd = val := by
    simpa [hnat, hclamp] using hget
  rw [helem]
  rfl

theorem store_load_u8_disjoint (mem : Gen.Memory.Memory) (a1 a2 : UInt64) (val : UInt8)
    (hbl1 : a1.toNat + 1 ≤ mem.byte_length.toNat)
    (hsz1 : a1.toNat < mem.bytes.size)
    (hbl2 : a2.toNat + 1 ≤ mem.byte_length.toNat)
    (hsz2 : a2.toNat < mem.bytes.size)
    (hlt : mem.bytes.size < 2 ^ 63)
    (hne : a1 ≠ a2) :
    ∃ mem', Gen.Memory.store_u8 mem a1 val = .ok (.None, mem') ∧
      Gen.Memory.load_u8 mem' a2 = Gen.Memory.load_u8 mem a2 := by
  obtain ⟨bytes', hsz', hst, _, hother⟩ := store_u8_in_bounds mem a1 val hbl1 hsz1 hlt
  refine ⟨{ mem with bytes := bytes' }, hst, ?_⟩
  unfold Gen.Memory.load_u8
  have hcb1 : Gen.Memory.check_bounds { mem with bytes := bytes' } a2 1 = true :=
    (check_bounds_iff { mem with bytes := bytes' } a2 1).mpr hbl2
  have hcb2 : Gen.Memory.check_bounds mem a2 1 = true :=
    (check_bounds_iff mem a2 1).mpr hbl2
  have hoff_int : (Hiss.cast a2 : Int64).toInt = (a2.toNat : Int) :=
    cast_u64_i64_toInt_of_lt a2 (by omega)
  have hlen1 : (Hiss.len bytes').toInt = (bytes'.size : Int) := len_toInt bytes' (by omega)
  have hlen2 : (Hiss.len mem.bytes).toInt = (mem.bytes.size : Int) := len_toInt mem.bytes hlt
  have hnn : 0 ≤ (Hiss.cast a2 : Int64).toInt := by rw [hoff_int]; omega
  have hge0 : (Hiss.cast a2 : Int64) ≥ 0 :=
    Int64.le_iff_toInt_le.mpr (by rw [hoff_int]; change (0 : Int) ≤ _; omega)
  have hlt1 : (Hiss.cast a2 : Int64) < Hiss.len bytes' :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hoff_int, hlen1]; omega)
  have hlt2 : (Hiss.cast a2 : Int64) < Hiss.len mem.bytes :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hoff_int, hlen2]; omega)
  have hnat : (Hiss.cast a2 : Int64).toInt.toNat = a2.toNat := by rw [hoff_int]; omega
  have hbnd1 : (Hiss.cast a2 : Int64).toInt.toNat < bytes'.size := by rw [hnat]; omega
  have hbnd2 : (Hiss.cast a2 : Int64).toInt.toNat < mem.bytes.size := by rw [hnat]; omega
  have hna : a2.toNat ≠ a1.toNat :=
    fun heq => hne (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq heq.symm))
  simp only [hcb1, hcb2, ↓reduceIte, hge0, hlt1, hlt2, decide_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true]
  rw [Hiss.get_of_bounds bytes' (Hiss.cast a2 : Int64) hnn hbnd1,
    Hiss.get_of_bounds mem.bytes (Hiss.cast a2 : Int64) hnn hbnd2]
  have hclamp : a2.toInt64.toNatClampNeg = a2.toNat := by
    have : (Hiss.cast a2 : Int64) = a2.toInt64 := Hiss.cast_u64_i64_eq a2
    rw [← this]
    change (Hiss.cast a2 : Int64).toInt.toNat = a2.toNat
    exact hnat
  have heq : bytes'[(Hiss.cast a2 : Int64).toInt.toNat]'hbnd1 =
      mem.bytes[(Hiss.cast a2 : Int64).toInt.toNat]'hbnd2 := by
    simpa [hnat, hclamp] using hother a2.toNat hsz2 hna
  rw [heq]

theorem mem_load_by_kind_invalid_traps (mem : Gen.Memory.Memory) (kind : UInt8) (addr : UInt64)
    (hgt : 13 < kind.toNat) :
    Gen.Memory.mem_load_by_kind mem kind addr = .ok (0, .UnsupportedOpcode) := by
  unfold Gen.Memory.mem_load_by_kind
  have hne : ∀ k : UInt8, k.toNat ≤ 13 → (kind == k) = false := by
    intro k hk
    apply beq_eq_false_iff_ne.mpr
    intro heq; rw [heq] at hgt; omega
  simp [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
    hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
    hne 8 (by decide), hne 9 (by decide), hne 10 (by decide), hne 11 (by decide),
    hne 12 (by decide), hne 13 (by decide), pure, Except.pure]

-- wasm/table.goose

theorem table_size_eq (t : Gen.Table.Table) :
    Gen.Table.table_size t = t.size := by
  rfl

theorem table_get_raw_oob_traps (t : Gen.Table.Table) (idx : UInt32)
    (hsz : t.elements.size < 2 ^ 63) (hoob : t.elements.size ≤ idx.toNat) :
    Gen.Table.table_get_raw t idx = .ok (Gen.Table.TABLE_UNINITIALIZED, .TableOutOfBounds) := by
  unfold Gen.Table.table_get_raw
  have hlt : ¬ ((Hiss.cast idx : Int64) < Hiss.len t.elements) := by
    intro h
    have := Int64.lt_iff_toInt_lt.mp h
    rw [cast_u32_i64_toInt, len_toInt t.elements hsz] at this
    omega
  simp [hlt, pure, Except.pure]

theorem table_get_oob_traps (t : Gen.Table.Table) (idx : UInt32)
    (hsz : t.elements.size < 2 ^ 63) (hoob : t.elements.size ≤ idx.toNat) :
    Gen.Table.table_get t idx = .ok (0, .TableOutOfBounds) := by
  unfold Gen.Table.table_get
  have hlt : ¬ ((Hiss.cast idx : Int64) < Hiss.len t.elements) := by
    intro h
    have := Int64.lt_iff_toInt_lt.mp h
    rw [cast_u32_i64_toInt, len_toInt t.elements hsz] at this
    omega
  simp [hlt, pure, Except.pure]

theorem table_set_oob_unchanged (t : Gen.Table.Table) (idx func_idx : UInt32)
    (hsz : t.elements.size < 2 ^ 63) (hoob : t.elements.size ≤ idx.toNat) :
    Gen.Table.table_set t idx func_idx = .ok (.TableOutOfBounds, t) := by
  unfold Gen.Table.table_set
  have hlt : ¬ ((Hiss.cast idx : Int64) < Hiss.len t.elements) := by
    intro h
    have := Int64.lt_iff_toInt_lt.mp h
    rw [cast_u32_i64_toInt, len_toInt t.elements hsz] at this
    omega
  simp [hlt, pure, Except.pure]

theorem table_set_get_raw_roundtrip (t : Gen.Table.Table) (idx func_idx : UInt32)
    (hsz : t.elements.size < 2 ^ 63) (hin : idx.toNat < t.elements.size) :
    ∃ t', Gen.Table.table_set t idx func_idx = .ok (.None, t') ∧
      t'.size = t.size ∧ t'.max_size = t.max_size ∧ t'.elements.size = t.elements.size ∧
      Gen.Table.table_get_raw t' idx = .ok (func_idx, .None) := by
  have hi := cast_u32_i64_toInt idx
  have hlen := len_toInt t.elements hsz
  have hnn : 0 ≤ (Hiss.cast idx : Int64).toInt := by rw [hi]; omega
  have hlt : (Hiss.cast idx : Int64) < Hiss.len t.elements :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hi, hlen]; omega)
  have hnat : (Hiss.cast idx : Int64).toInt.toNat = idx.toNat := by rw [hi]; omega
  have hbnd : (Hiss.cast idx : Int64).toInt.toNat < t.elements.size := by rw [hnat]; exact hin
  let els' := t.elements.set (Hiss.cast idx : Int64).toInt.toNat func_idx hbnd
  refine ⟨{ t with elements := els' }, ?_, rfl, rfl, Array.size_set hbnd, ?_⟩
  · unfold Gen.Table.table_set
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Hiss.set_of_bounds t.elements (Hiss.cast idx : Int64) func_idx hnn hbnd]
    rfl
  · unfold Gen.Table.table_get_raw
    have hlen' : (Hiss.len els').toInt = (els'.size : Int) :=
      len_toInt els' (by simpa [els', Array.size_set] using hsz)
    have hlt' : (Hiss.cast idx : Int64) < Hiss.len els' :=
      Int64.lt_iff_toInt_lt.mpr (by rw [hi, hlen']; simpa [els', Array.size_set] using hin)
    have hbnd' : (Hiss.cast idx : Int64).toInt.toNat < els'.size := by
      simpa [els', Array.size_set] using hbnd
    simp only [hlt', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Hiss.get_of_bounds els' (Hiss.cast idx : Int64) hnn hbnd']
    have heq : els'[(Hiss.cast idx : Int64).toInt.toNat]'hbnd' = func_idx := by
      simp [els']
    rw [heq]
    rfl

theorem table_set_get_roundtrip (t : Gen.Table.Table) (idx func_idx : UInt32)
    (hsz : t.elements.size < 2 ^ 63) (hin : idx.toNat < t.elements.size)
    (hinit : func_idx ≠ Gen.Table.TABLE_UNINITIALIZED) :
    ∃ t', Gen.Table.table_set t idx func_idx = .ok (.None, t') ∧
      Gen.Table.table_get t' idx = .ok (func_idx, .None) := by
  obtain ⟨t', hset, _, _, hsz', hraw⟩ := table_set_get_raw_roundtrip t idx func_idx hsz hin
  refine ⟨t', hset, ?_⟩
  unfold Gen.Table.table_get_raw at hraw
  unfold Gen.Table.table_get
  have hi := cast_u32_i64_toInt idx
  have hlen' : (Hiss.len t'.elements).toInt = (t'.elements.size : Int) :=
    len_toInt t'.elements (by omega)
  have hlt' : (Hiss.cast idx : Int64) < Hiss.len t'.elements :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hi, hlen']; omega)
  simp only [hlt', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hraw ⊢
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hraw ⊢
  cases hg : Hiss.get t'.elements (Hiss.cast idx : Int64) with
  | error e => simp [hg] at hraw
  | ok v =>
    simp [hg] at hraw
    rw [hraw]
    simp [hinit]

theorem table_set_uninit_traps (t : Gen.Table.Table) (idx : UInt32)
    (hsz : t.elements.size < 2 ^ 63) (hin : idx.toNat < t.elements.size) :
    ∃ t', Gen.Table.table_set t idx Gen.Table.TABLE_UNINITIALIZED = .ok (.None, t') ∧
      Gen.Table.table_get t' idx = .ok (0, .UninitializedElement) := by
  obtain ⟨t', hset, _, _, hsz', hraw⟩ :=
    table_set_get_raw_roundtrip t idx Gen.Table.TABLE_UNINITIALIZED hsz hin
  refine ⟨t', hset, ?_⟩
  unfold Gen.Table.table_get_raw at hraw
  unfold Gen.Table.table_get
  have hi := cast_u32_i64_toInt idx
  have hlen' : (Hiss.len t'.elements).toInt = (t'.elements.size : Int) :=
    len_toInt t'.elements (by omega)
  have hlt' : (Hiss.cast idx : Int64) < Hiss.len t'.elements :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hi, hlen']; omega)
  simp only [hlt', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hraw ⊢
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hraw ⊢
  cases hg : Hiss.get t'.elements (Hiss.cast idx : Int64) with
  | error e => simp [hg] at hraw
  | ok v =>
    simp [hg] at hraw
    rw [hraw]
    simp

-- wasm/stack.goose

theorem init_value_stack_spec (vs : Gen.Stack.ValueStack) (cap : Int64) :
    let vs' := Gen.Stack.init_value_stack vs cap
    vs'.top = 0 ∧ (1 : Int64) ≤ vs'.max_cap ∧ cap ≤ vs'.max_cap ∧ vs'.data = vs.data := by
  unfold Gen.Stack.init_value_stack
  dsimp only [Id.run, Bind.bind, Pure.pure]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · unfold Hiss.max
    split
    · decide
    · rename_i h
      have h' : ¬ (cap.toInt < (1 : Int64).toInt) := fun hc => h (Int64.lt_iff_toInt_lt.mpr hc)
      exact Int64.le_iff_toInt_le.mpr (by omega)
  · unfold Hiss.max
    split
    · rename_i h
      have h' := Int64.lt_iff_toInt_lt.mp h
      exact Int64.le_iff_toInt_le.mpr (by omega)
    · exact Int64.le_iff_toInt_le.mpr (by omega)

theorem init_control_stack_spec (cs : Gen.Stack.ControlStack) (cap : Int64) :
    let cs' := Gen.Stack.init_control_stack cs cap
    cs'.top = 0 ∧ (1 : Int64) ≤ cs'.max_cap ∧ cap ≤ cs'.max_cap ∧ cs'.frames = cs.frames := by
  unfold Gen.Stack.init_control_stack
  dsimp only [Id.run, Bind.bind, Pure.pure]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · unfold Hiss.max
    split
    · decide
    · rename_i h
      have h' : ¬ (cap.toInt < (1 : Int64).toInt) := fun hc => h (Int64.lt_iff_toInt_lt.mpr hc)
      exact Int64.le_iff_toInt_le.mpr (by omega)
  · unfold Hiss.max
    split
    · rename_i h
      have h' := Int64.lt_iff_toInt_lt.mp h
      exact Int64.le_iff_toInt_le.mpr (by omega)
    · exact Int64.le_iff_toInt_le.mpr (by omega)

-- wasm/snapshot.goose

theorem clamp_table_limit_spec (t : Gen.Snapshot.Table) (hard_max : UInt32) :
    let t' := Gen.Snapshot.clamp_table_limit t hard_max
    t'.hard_max = hard_max ∧
    t'.max_size ≤ hard_max ∧
    (t.has_max = true → t'.max_size ≤ t.max_size) ∧
    t'.size = t.size ∧ t'.elements = t.elements := by
  unfold Gen.Snapshot.clamp_table_limit
  dsimp only [Id.run, Bind.bind, Pure.pure]
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · cases t.has_max
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact UInt32.le_iff_toNat_le.mpr (by omega)
    · simp only [↓reduceIte, Hiss.min]
      split
      · exact UInt32.le_iff_toNat_le.mpr (by omega)
      · rename_i h
        have h' : ¬ (hard_max.toNat < t.max_size.toNat) := fun hc => h (UInt32.lt_iff_toNat_lt.mpr hc)
        exact UInt32.le_iff_toNat_le.mpr (by omega)
  · intro hh
    simp only [hh, ↓reduceIte, Hiss.min]
    split
    · rename_i h
      have h' := UInt32.lt_iff_toNat_lt.mp h
      exact UInt32.le_iff_toNat_le.mpr (by omega)
    · exact UInt32.le_iff_toNat_le.mpr (by omega)

theorem clamp_memory_limit_spec (m : Gen.Snapshot.Memory) (cap_pages : UInt32) :
    let m' := Gen.Snapshot.clamp_memory_limit m cap_pages
    m'.hard_max_pages = cap_pages ∧
    m'.max_pages ≤ cap_pages ∧
    (m.has_max = true → m'.max_pages ≤ m.max_pages) ∧
    m'.pages = m.pages ∧ m'.bytes = m.bytes := by
  unfold Gen.Snapshot.clamp_memory_limit
  dsimp only [Id.run, Bind.bind, Pure.pure]
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · cases m.has_max
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact UInt32.le_iff_toNat_le.mpr (by omega)
    · simp only [↓reduceIte, Hiss.min]
      split
      · exact UInt32.le_iff_toNat_le.mpr (by omega)
      · rename_i h
        have h' : ¬ (cap_pages.toNat < m.max_pages.toNat) := fun hc => h (UInt32.lt_iff_toNat_lt.mpr hc)
        exact UInt32.le_iff_toNat_le.mpr (by omega)
  · intro hh
    simp only [hh, ↓reduceIte, Hiss.min]
    split
    · rename_i h
      have h' := UInt32.lt_iff_toNat_lt.mp h
      exact UInt32.le_iff_toNat_le.mpr (by omega)
    · exact UInt32.le_iff_toNat_le.mpr (by omega)

-- wasm/exec.goose

theorem jit_code_to_trap_known :
    Gen.Exec.jit_code_to_trap 0 = .None ∧
    Gen.Exec.jit_code_to_trap 1 = .Unreachable ∧
    Gen.Exec.jit_code_to_trap 2 = .MemoryOutOfBounds ∧
    Gen.Exec.jit_code_to_trap 3 = .IntegerDivideByZero ∧
    Gen.Exec.jit_code_to_trap 4 = .IntegerOverflow ∧
    Gen.Exec.jit_code_to_trap 5 = .CallStackExhausted ∧
    Gen.Exec.jit_code_to_trap 6 = .ValueStackExhausted ∧
    Gen.Exec.jit_code_to_trap 7 = .OutOfFuel ∧
    Gen.Exec.jit_code_to_trap 8 = .InvalidGlobalIndex := by
  decide

theorem jit_code_to_trap_default (code : Int32)
    (h : code.toInt < 0 ∨ 8 < code.toInt) :
    Gen.Exec.jit_code_to_trap code = .HostTrap := by
  unfold Gen.Exec.jit_code_to_trap
  have hne : ∀ k : Int32, 0 ≤ k.toInt → k.toInt ≤ 8 → (code == k) = false := by
    intro k hk0 hk8
    apply beq_eq_false_iff_ne.mpr
    intro heq; rw [heq] at h; omega
  simp [hne 0 (by decide) (by decide), hne 1 (by decide) (by decide),
    hne 2 (by decide) (by decide), hne 3 (by decide) (by decide),
    hne 4 (by decide) (by decide), hne 5 (by decide) (by decide),
    hne 6 (by decide) (by decide), hne 7 (by decide) (by decide),
    hne 8 (by decide) (by decide)]

theorem jit_code_to_trap_zero_iff (code : Int32) :
    Gen.Exec.jit_code_to_trap code = .None ↔ code = 0 := by
  constructor
  · intro h
    unfold Gen.Exec.jit_code_to_trap at h
    dsimp only [Id.run, Pure.pure] at h
    split at h
    · exact eq_of_beq (by assumption)
    · split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      exact nomatch h
  · rintro rfl; decide

end GoslingProofs.MemoryTableProps
