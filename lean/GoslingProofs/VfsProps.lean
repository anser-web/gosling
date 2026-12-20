-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import GoslingProofs.BitLemmas
import GoslingProofs.Gen.Vfs
import GoslingProofs.Gen.Bytes

namespace GoslingProofs.VfsProps

open GoslingProofs.Gen.Vfs

-- General WASI relative-path sandbox guards (wasm/vfs.goose)

private theorem len_eq_of_lt {p : Array UInt8} (h : p.size < 2 ^ 63) :
    (Hiss.len p).toInt = (p.size : Int) := by
  exact Hiss.int64_toInt_ofNat_lt h

theorem vfs_validate_rel_path_empty :
    vfs_validate_rel_path #[] = .ok false := by
  decide

theorem vfs_validate_rel_path_too_long (p : Array UInt8)
    (hgt : 96 < p.size) (hlt : p.size < 2 ^ 63) :
    vfs_validate_rel_path p = .ok false := by
  unfold vfs_validate_rel_path
  have hlen : (Hiss.len p).toInt = (p.size : Int) := len_eq_of_lt hlt
  have hle : ¬ ((Hiss.len p) ≤ (96 : Int64)) := by
    intro h
    have hi := Int64.le_iff_toInt_le.mp h
    rw [hlen] at hi
    change (p.size : Int) ≤ 96 at hi
    omega
  simp [hle, pure, Except.pure]

private theorem forIn_range_res {β : Type} (n : Nat) (init : β)
    (f : Nat → β → Hiss.Res (ForInStep β)) :
    (forIn [:n] init f : Hiss.Res β) = forIn (List.range' 0 n) init f := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := Hiss.Res) (r := [:n]) (init := init) (f := f)
  simp [Std.Legacy.Range.size] at h ⊢

theorem vfs_validate_rel_path_leading_slash (p : Array UInt8)
    (hpos : 0 < p.size) (hle : p.size ≤ 96) (h0 : p[0] = 47) :
    vfs_validate_rel_path p = .ok false := by
  unfold vfs_validate_rel_path
  have hlen : (Hiss.len p).toInt = (p.size : Int) := len_eq_of_lt (by omega)
  have hgt0 : Hiss.len p > (0 : Int64) :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hlen]; change (0 : Int) < (p.size : Int); omega)
  have hle96 : Hiss.len p ≤ (96 : Int64) :=
    Int64.le_iff_toInt_le.mpr (by rw [hlen]; change (p.size : Int) ≤ 96; omega)
  have hg0 : Hiss.get p 0 = .ok 47 := by
    rw [Hiss.get_of_bounds p 0 (by decide) (by simpa using hpos)]
    exact congrArg Except.ok h0
  rw [ite_eq_right (by simp [hgt0, hle96])]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hg0]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp

theorem vfs_validate_rel_path_leading_backslash (p : Array UInt8)
    (hpos : 0 < p.size) (hle : p.size ≤ 96) (h0 : p[0] = 92) :
    vfs_validate_rel_path p = .ok false := by
  unfold vfs_validate_rel_path
  have hlen : (Hiss.len p).toInt = (p.size : Int) := len_eq_of_lt (by omega)
  have hgt0 : Hiss.len p > (0 : Int64) :=
    Int64.lt_iff_toInt_lt.mpr (by rw [hlen]; change (0 : Int) < (p.size : Int); omega)
  have hle96 : Hiss.len p ≤ (96 : Int64) :=
    Int64.le_iff_toInt_le.mpr (by rw [hlen]; change (p.size : Int) ≤ 96; omega)
  have hg0 : Hiss.get p 0 = .ok 92 := by
    rw [Hiss.get_of_bounds p 0 (by decide) (by simpa using hpos)]
    exact congrArg Except.ok h0
  rw [ite_eq_right (by simp [hgt0, hle96])]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hg0]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [ite_eq_left (by decide : (92 : UInt8) != 47)]
  simp

-- Path-traversal and control-byte rejection vectors

theorem vfs_rejects_dot :
    vfs_validate_rel_path #[46] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_dotdot :
    vfs_validate_rel_path #[46, 46] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_dotdot_prefix :
    vfs_validate_rel_path #[46, 46, 47, 97] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_inner_dotdot :
    vfs_validate_rel_path #[97, 47, 46, 46, 47, 98] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_inner_dot :
    vfs_validate_rel_path #[97, 47, 46, 47, 98] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_trailing_slash :
    vfs_validate_rel_path #[97, 47] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_double_slash :
    vfs_validate_rel_path #[97, 47, 47, 98] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_nul_byte :
    vfs_validate_rel_path #[97, 0, 98] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_inner_backslash :
    vfs_validate_rel_path #[97, 92, 98] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_invalid_utf8_ff :
    vfs_validate_rel_path #[0xFF] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_overlong_utf8_slash :
    vfs_validate_rel_path #[0xC0, 0xAF] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_utf8_surrogate :
    vfs_validate_rel_path #[0xED, 0xA0, 0x80] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_rejects_utf8_above_unicode_max :
    vfs_validate_rel_path #[0xF4, 0x90, 0x80, 0x80] = .ok false := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

-- Valid relative path acceptance vectors

theorem vfs_accepts_single_char :
    vfs_validate_rel_path #[97] = .ok true := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_accepts_nested_path :
    vfs_validate_rel_path #[102, 111, 111, 47, 98, 97, 114] = .ok true := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

theorem vfs_accepts_extension_and_dot_prefix_name :
    vfs_validate_rel_path #[46, 46, 97, 47, 98, 46, 116] = .ok true := by
  unfold vfs_validate_rel_path validate_utf8; simp only [forIn_range_res]; decide

-- Bounded-loop UTF-8 / ASCII / CRLF verification (core/bytes/utf8.goose, hiss --bounded-loops)

theorem bytes_is_pure_ascii_empty :
    Gen.Bytes.is_pure_ascii #[] = .ok true := by decide

theorem bytes_is_pure_ascii_single_iff (b : UInt8) :
    Gen.Bytes.is_pure_ascii #[b] = .ok (b < 0x80) := by
  unfold Gen.Bytes.is_pure_ascii
  have hlen : Hiss.len (#[b] : Array UInt8) = 1 := by simp [Hiss.len]
  have hg : Hiss.get (#[b] : Array UInt8) 0 = .ok b := by
    rw [Hiss.get_of_bounds _ _ (by decide) (by simp)]; rfl
  simp only [hlen, forIn_range_res, show Hiss.rangeCount 0 (1 + 1) = 2 by decide]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [show (1 : Int64) > 0 by decide, decide_true, Bool.not_true,
    List.range', List.forIn_cons,
    show ¬((0 : Int64) + 8 ≤ 1) by decide,
    decide_false, Bool.not_false, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hb : b < 0x80
  · have hge : ¬ ((0x80 : UInt8) ≤ b) := fun hg' => by
      have := UInt8.lt_iff_toNat_lt.mp hb; have := UInt8.le_iff_toNat_le.mp hg'; omega
    rw [show Hiss.rangeCount 0 1 = 1 by decide]
    simp only [List.range', List.forIn_cons, List.forIn_nil, Bool.false_eq_true, ↓reduceIte,
      hg, hge, show (0 : Int64) < 1 by decide, decide_true, Bool.not_true,
      Bind.bind, Except.bind, Pure.pure, Except.pure, hb]
  · have hge : (0x80 : UInt8) ≤ b := by
      have hnt : ¬ (b.toNat < 128) := fun h => hb (UInt8.lt_iff_toNat_lt.mpr h)
      exact UInt8.le_iff_toNat_le.mpr (by change 128 ≤ b.toNat; omega)
    rw [show Hiss.rangeCount 0 1 = 1 by decide]
    simp only [List.range', List.forIn_cons, Bool.false_eq_true, ↓reduceIte,
      hg, hge, show (0 : Int64) < 1 by decide, decide_true, Bool.not_true,
      Bind.bind, Except.bind, Pure.pure, Except.pure, hb, decide_false]

theorem bytes_is_pure_ascii_accepts_hello :
    Gen.Bytes.is_pure_ascii #[104, 101, 108, 108, 111] = .ok true := by
  unfold Gen.Bytes.is_pure_ascii; simp only [forIn_range_res]; decide

theorem bytes_is_pure_ascii_rejects_high_bit :
    Gen.Bytes.is_pure_ascii #[104, 0x80] = .ok false := by
  unfold Gen.Bytes.is_pure_ascii; simp only [forIn_range_res]; decide

theorem bytes_find_crlf_found :
    Gen.Bytes.find_crlf #[97, 13, 10, 98] = .ok 1 := by
  unfold Gen.Bytes.find_crlf; simp only [forIn_range_res]; decide

theorem bytes_find_crlf_absent :
    Gen.Bytes.find_crlf #[97, 13, 98, 10] = .ok (-1) := by
  unfold Gen.Bytes.find_crlf; simp only [forIn_range_res]; decide

theorem bytes_validate_utf8_overlong_2byte :
    Gen.Bytes.validate_utf8 #[0xC0, 0xAF] = .ok false ∧
      Gen.Bytes.validate_utf8 #[0xC1, 0xBF] = .ok false := by
  unfold Gen.Bytes.validate_utf8; simp only [forIn_range_res]; decide

theorem bytes_validate_utf8_overlong_3byte :
    Gen.Bytes.validate_utf8 #[0xE0, 0x9F, 0xBF] = .ok false := by
  unfold Gen.Bytes.validate_utf8; simp only [forIn_range_res]; decide

theorem bytes_validate_utf8_surrogate_bounds :
    Gen.Bytes.validate_utf8 #[0xED, 0x9F, 0xBF] = .ok true ∧
      Gen.Bytes.validate_utf8 #[0xED, 0xA0, 0x80] = .ok false ∧
      Gen.Bytes.validate_utf8 #[0xED, 0xBF, 0xBF] = .ok false ∧
      Gen.Bytes.validate_utf8 #[0xEE, 0x80, 0x80] = .ok true := by
  unfold Gen.Bytes.validate_utf8; simp only [forIn_range_res]; decide

theorem bytes_validate_utf8_4byte_bounds :
    Gen.Bytes.validate_utf8 #[0xF0, 0x8F, 0xBF, 0xBF] = .ok false ∧
      Gen.Bytes.validate_utf8 #[0xF0, 0x90, 0x80, 0x80] = .ok true ∧
      Gen.Bytes.validate_utf8 #[0xF4, 0x8F, 0xBF, 0xBF] = .ok true ∧
      Gen.Bytes.validate_utf8 #[0xF4, 0x90, 0x80, 0x80] = .ok false := by
  unfold Gen.Bytes.validate_utf8; simp only [forIn_range_res]; decide

theorem bytes_validate_utf8_truncated_and_continuation :
    Gen.Bytes.validate_utf8 #[0x80] = .ok false ∧
      Gen.Bytes.validate_utf8 #[0xC2] = .ok false ∧
      Gen.Bytes.validate_utf8 #[0xE2, 0x82] = .ok false ∧
      Gen.Bytes.validate_utf8 #[0xF0, 0x90, 0x80] = .ok false := by
  unfold Gen.Bytes.validate_utf8; simp only [forIn_range_res]; decide

end GoslingProofs.VfsProps
