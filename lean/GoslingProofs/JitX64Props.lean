-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.JitX64
import GoslingProofs.Gen.JitEmit
import GoslingProofs.Gen.JitRegcache

namespace GoslingProofs.JitX64Props

open GoslingProofs.Gen
open GoslingProofs.BitLemmas

-- Little-endian immediate emitters

theorem emit_u32_le_eq (c : Array UInt8) (v : UInt32) :
    JitX64.emit_u32_le c v =
      (((c.push (Hiss.cast (v &&& 0xFF) : UInt8)).push
          (Hiss.cast ((Hiss.shr v 8) &&& 0xFF) : UInt8)).push
          (Hiss.cast ((Hiss.shr v 16) &&& 0xFF) : UInt8)).push
          (Hiss.cast ((Hiss.shr v 24) &&& 0xFF) : UInt8) := rfl

theorem emit_u32_le_size (c : Array UInt8) (v : UInt32) :
    (JitX64.emit_u32_le c v).size = c.size + 4 := by
  rw [emit_u32_le_eq]
  simp only [Array.size_push]

theorem emit_u64_le_size (c : Array UInt8) (v : UInt64) :
    (JitX64.emit_u64_le c v).size = c.size + 8 := by
  unfold JitX64.emit_u64_le
  simp only [Id.run, pure, emit_u32_le_size]

-- REX prefix encoding invariants (Intel SDM Vol. 2A Section 2.2.1)

theorem emit_rex_omitted_when_none (c : Array UInt8) (reg idx rm : UInt8)
    (hr : reg &&& 8 = 0) (hi : idx &&& 8 = 0) (hm : rm &&& 8 = 0) :
    JitX64.emit_rex c false reg idx rm = c := by
  unfold JitX64.emit_rex
  simp [Id.run, pure, hr, hi, hm]

theorem emit_rex_range_and_bits (c : Array UInt8) (w : Bool) (reg idx rm : UInt8) :
    JitX64.emit_rex c w reg idx rm = c ∨
      ∃ b, JitX64.emit_rex c w reg idx rm = c.push b ∧
        0x41 ≤ b ∧ b ≤ 0x4F ∧
        (b &&& 0xF0 = 0x40) ∧
        (b &&& 0x08 != 0) = w ∧
        (b &&& 0x04 != 0) = (reg &&& 8 != 0) ∧
        (b &&& 0x02 != 0) = (idx &&& 8 != 0) ∧
        (b &&& 0x01 != 0) = (rm &&& 8 != 0) := by
  unfold JitX64.emit_rex
  simp only [Id.run, pure]
  let b : UInt8 :=
    (((0x40 ||| (if w then 0x08 else 0)) |||
      (if reg &&& 8 != 0 then 0x04 else 0)) |||
      (if idx &&& 8 != 0 then 0x02 else 0)) |||
      (if rm &&& 8 != 0 then 0x01 else 0)
  by_cases h : b = 0x40
  · left
    cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
      by_cases hm : (rm &&& 8 != 0) <;> simp_all [b]
  · right
    refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
        by_cases hm : (rm &&& 8 != 0) <;> simp_all [b]
    · cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
        by_cases hm : (rm &&& 8 != 0) <;> simp_all [b] <;> decide
    · cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
        by_cases hm : (rm &&& 8 != 0) <;> simp_all [b] <;> decide
    · cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
        by_cases hm : (rm &&& 8 != 0) <;> simp_all [b] <;> decide
    · cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
        by_cases hm : (rm &&& 8 != 0) <;> simp_all [b] <;> decide
    · cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
        by_cases hm : (rm &&& 8 != 0) <;> simp_all [b] <;> decide
    · cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
        by_cases hm : (rm &&& 8 != 0) <;> simp_all [b] <;> decide
    · cases w <;> by_cases hr : (reg &&& 8 != 0) <;> by_cases hi : (idx &&& 8 != 0) <;>
        by_cases hm : (rm &&& 8 != 0) <;> simp_all [b] <;> decide

-- ModRM & SIB encoding invariants (Intel SDM Vol. 2A Table 2-2 & 2-3)

theorem emit_modrm_reg_spec (c : Array UInt8) (reg rm : UInt8) :
    let out := JitX64.emit_modrm_reg c reg rm
    out.size = c.size + 1 ∧
      (out[c.size]'(by simp [out, JitX64.emit_modrm_reg, Id.run, pure]) &&& 0xC0) = 0xC0 ∧
      ((out[c.size]'(by simp [out, JitX64.emit_modrm_reg, Id.run, pure]) >>> 3) &&& 7) = (reg &&& 7) ∧
      (out[c.size]'(by simp [out, JitX64.emit_modrm_reg, Id.run, pure]) &&& 7) = (rm &&& 7) := by
  simp only [JitX64.emit_modrm_reg, Id.run, pure, Array.size_push, Array.getElem_push_eq, true_and]
  have hbyte : ((0xC0 ||| Hiss.shl (reg &&& 7) 3) ||| (rm &&& 7)).toBitVec =
      (0xC0 ||| ((reg.toBitVec &&& 7) <<< 3)) ||| (rm.toBitVec &&& 7) := by
    simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, shl_u8_nat_bv, UInt8.toBitVec_ofNat]; rfl
  refine ⟨?_, ?_, ?_⟩ <;> apply uint8_ext_toBitVec
  · rw [UInt8.toBitVec_and, hbyte]; bv_decide
  · rw [UInt8.toBitVec_and, show ∀ x : UInt8, (x >>> 3).toBitVec = x.toBitVec >>> 3 from fun _ => rfl, hbyte]; bv_decide
  · rw [UInt8.toBitVec_and, hbyte]; bv_decide

theorem emit_modrm_disp_rsp_emits_sib (c : Array UInt8) (reg : UInt8) (disp : Int32) :
    (JitX64.emit_modrm_disp c reg 4 disp).size ≥ c.size + 2 ∧
      (JitX64.emit_modrm_disp c reg 4 disp)[c.size + 1]'(by
        unfold JitX64.emit_modrm_disp
        simp only [Id.run, pure]
        by_cases h0 : disp = 0
        · subst h0; simp
        · by_cases h8 : (-128 : Int32) ≤ disp ∧ disp ≤ 127
          · simp [h0, h8.1, h8.2]
          · simp [h0, h8, JitX64.emit_i32_le, emit_u32_le_size]) = 0x24 := by
  unfold JitX64.emit_modrm_disp
  simp only [Id.run, pure]
  by_cases h0 : disp = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, show ((4 : UInt8) &&& 7) = 4 from rfl,
      show ((4 : UInt8) != 5) = true by decide, Bool.true_and, Array.size_push]
    constructor
    · omega
    · have : (c.push (Hiss.shl (reg &&& 7) 3 ||| 4)).size = c.size + 1 := Array.size_push _
      exact Eq.trans (by congr 1; exact this.symm) (Array.getElem_push_eq (xs := c.push _) (x := 36))
  · have h0b : (disp == 0) = false := beq_eq_false_iff_ne.mpr h0
    by_cases h8 : (-128 : Int32) ≤ disp ∧ disp ≤ 127
    · simp only [h0b, Bool.false_and, Bool.false_eq_true, h8.1, h8.2, ↓reduceIte, decide_true,
        Bool.and_true, show ((4 : UInt8) &&& 7) = 4 from rfl,
        show ((4 : UInt8) == 4) = true by decide, Array.size_push]
      constructor
      · omega
      · rw [Array.getElem_push_lt (by simp)]
        have : (c.push (64 ||| Hiss.shl (reg &&& 7) 3 ||| 4)).size = c.size + 1 := Array.size_push _
        exact Eq.trans (by congr 1; exact this.symm) (Array.getElem_push_eq (xs := c.push _) (x := 36))
    · have hnot : (decide ((-128 : Int32) ≤ disp) && decide (disp ≤ 127)) = false := by
        by_cases h1 : (-128 : Int32) ≤ disp
        · have h2 : ¬ disp ≤ 127 := fun le => h8 ⟨h1, le⟩
          simp [h1, h2]
        · simp [h1]
      simp only [h0b, Bool.false_and, Bool.false_eq_true, hnot, ↓reduceIte,
        show ((4 : UInt8) &&& 7) = 4 from rfl, show ((4 : UInt8) == 4) = true by decide,
        JitX64.emit_i32_le, emit_u32_le_eq, Id.run, pure]
      constructor
      · simp only [Array.size_push]; omega
      · rw [Array.getElem_push_lt (by simp),
          Array.getElem_push_lt (by simp),
          Array.getElem_push_lt (by simp),
          Array.getElem_push_lt (by simp)]
        have : (c.push (128 ||| Hiss.shl (reg &&& 7) 3 ||| 4)).size = c.size + 1 := Array.size_push _
        exact Eq.trans (by congr 1; exact this.symm) (Array.getElem_push_eq (xs := c.push _) (x := 36))

theorem emit_modrm_disp_rbp_zero_uses_disp8 (c : Array UInt8) (reg : UInt8) :
    JitX64.emit_modrm_disp c reg 5 0 =
      (c.push (0x45 ||| (Hiss.shl (reg &&& 7) 3))).push 0 := by
  unfold JitX64.emit_modrm_disp
  simp only [Id.run, pure]
  have hb : (5 : UInt8) &&& 7 = 5 := rfl
  simp only [hb, beq_self_eq_true, ↓reduceIte,
    show ((5 : UInt8) != 5) = false by decide, Bool.and_false,
    Bool.false_eq_true, show ((-128 : Int32) ≤ 0) = true by decide,
    show ((0 : Int32) ≤ 127) = true by decide,
    show ((5 : UInt8) == 4) = false by decide]
  change (c.push ((0x40 ||| Hiss.shl (reg &&& 7) 3) ||| 5)).push 0 =
    (c.push (0x45 ||| Hiss.shl (reg &&& 7) 3)).push 0
  congr 1; congr 1
  apply uint8_ext_toBitVec
  simp only [UInt8.toBitVec_or, shl_u8_nat_bv, UInt8.toBitVec_and, UInt8.toBitVec_ofNat]
  bv_decide

theorem emit_modrm_sib_rbp_uses_disp8 (c : Array UInt8) (reg index scale_log2 : UInt8) :
    (JitX64.emit_modrm_sib c reg 5 index scale_log2).size = c.size + 3 := by
  simp [JitX64.emit_modrm_sib, Id.run, pure]

theorem emit_modrm_sib_non_rbp_size (c : Array UInt8) (reg base index scale_log2 : UInt8)
    (h : base &&& 7 ≠ 5) :
    (JitX64.emit_modrm_sib c reg base index scale_log2).size = c.size + 2 := by
  simp [JitX64.emit_modrm_sib, Id.run, pure, h]

-- Low-byte register REX safety (SPL=4, BPL=5, SIL=6, DIL=7 must emit REX)

theorem x64_store8_disp_high_lowbyte_has_rex (c : Array UInt8) (base : UInt8) (disp : Int32)
    (src : UInt8) (hs : 4 ≤ src ∧ src ≤ 7) :
    ∃ rex, JitX64.x64_store8_disp c base disp src =
      JitX64.emit_modrm_disp ((c.push rex).push 0x88) src base disp ∧
      0x40 ≤ rex ∧ rex ≤ 0x4F := by
  unfold JitX64.x64_store8_disp
  simp only [Id.run, pure]
  have hge : src ≥ 4 := hs.1
  have hcond : ((src &&& 8) != 0 || (base &&& 8) != 0 || src >= 4) = true := by
    simp [hge]
  rw [ite_eq_left hcond]
  refine ⟨(0x40 ||| (if src &&& 8 != 0 then 0x04 else 0)) ||| (if base &&& 8 != 0 then 0x01 else 0),
    ?_, ?_, ?_⟩
  · by_cases h1 : src &&& 8 != 0 <;> by_cases h2 : base &&& 8 != 0 <;> simp [h1, h2]
  · by_cases h1 : src &&& 8 != 0 <;> by_cases h2 : base &&& 8 != 0 <;> simp [h1, h2] <;> decide
  · by_cases h1 : src &&& 8 != 0 <;> by_cases h2 : base &&& 8 != 0 <;> simp [h1, h2] <;> decide

theorem x64_setcc_high_lowbyte_has_rex (c : Array UInt8) (cc dst : UInt8) (hd : 4 ≤ dst ∧ dst ≤ 7) :
    JitX64.x64_setcc c cc dst =
      JitX64.emit_modrm_reg (((c.push 0x40).push 0x0F).push (0x90 ||| cc)) 0 dst := by
  unfold JitX64.x64_setcc
  simp only [Id.run, pure]
  have h8 : dst &&& 8 = 0 := by
    apply uint8_ext_toBitVec
    have h1 : (4 : BitVec 8).ule dst.toBitVec = true := BitVec.ule_iff_toNat_le.mpr hd.1
    have h2 : dst.toBitVec.ule 7 = true := BitVec.ule_iff_toNat_le.mpr hd.2
    bv_decide
  have hge : dst ≥ 4 := hd.1
  simp [h8, hge]

-- Compact move & ALU immediate invariants

theorem x64_mov_ri32_zero_uses_xor (dst : UInt8) (hd : dst < 8) :
    JitX64.x64_mov_ri32 #[] dst 0 = #[0x31, 0xC0 ||| (Hiss.shl (dst &&& 7) 3) ||| (dst &&& 7)] := by
  unfold JitX64.x64_mov_ri32
  simp only [Id.run, pure, JitX64.emit_rex, JitX64.emit_modrm_reg]
  have h8 : dst &&& 8 = 0 := by
    apply uint8_ext_toBitVec
    have h1 : dst.toBitVec.ult 8 = true := BitVec.ult_iff_toNat_lt.mpr hd
    bv_decide
  simp [h8]

theorem x64_mov_ri64_fits_u32 (c : Array UInt8) (dst : UInt8) (imm : UInt64)
    (h : imm ≤ 0xFFFFFFFF) :
    JitX64.x64_mov_ri64 c dst imm = JitX64.x64_mov_ri32 c dst (Hiss.cast imm : UInt32) := by
  simp [JitX64.x64_mov_ri64, Id.run, pure, h]

theorem x64_xmm_mov_rr_self_nop (c : Array UInt8) (r : UInt8) :
    JitX64.x64_xmm_mov_rr c r r = c := by
  simp [JitX64.x64_xmm_mov_rr, Id.run, pure]

theorem x64_vzeroupper_bytes (c : Array UInt8) :
    JitX64.x64_vzeroupper c = ((c.push 0xC5).push 0xF8).push 0x77 := by
  simp [JitX64.x64_vzeroupper, Id.run, pure]

theorem x64_alu_ri_imm8_iff (c : Array UInt8) (w : Bool) (ext dst : UInt8) (imm : Int32) :
    (JitX64.x64_alu_ri c w ext dst imm).size =
      (JitX64.emit_rex c w 0 0 dst).size + (if -128 ≤ imm ∧ imm ≤ 127 then 3 else 6) := by
  unfold JitX64.x64_alu_ri
  simp only [Id.run, pure, JitX64.emit_modrm_reg, JitX64.emit_i32_le]
  by_cases h : (-128 : Int32) ≤ imm ∧ imm ≤ 127
  · simp [h.1, h.2]
  · have hfalse : (decide ((-128 : Int32) ≤ imm) && decide (imm ≤ 127)) = false := by
      by_cases h1 : (-128 : Int32) ≤ imm
      · have h2 : ¬ imm ≤ 127 := fun le => h ⟨h1, le⟩
        simp [h1, h2]
      · simp [h1]
    rw [hfalse, ite_eq_right Bool.false_ne_true, ite_eq_right h, emit_u32_le_size]
    simp only [Array.size_push]

-- Branch fixup displacement offsets

theorem x64_call_rel32_disp_off (c : Array UInt8) (hc : c.size + 1 < 2 ^ 63) :
    let (off, out) := JitX64.x64_call_rel32 c
    off.toInt = (c.size + 1 : Int) ∧ out = JitX64.emit_u32_le (c.push 0xE8) 0 := by
  unfold JitX64.x64_call_rel32
  simp only [Id.run, pure, Hiss.len, Array.size_push, and_true]
  exact Hiss.int64_toInt_ofNat_lt hc

theorem x64_jmp_rel32_disp_off (c : Array UInt8) (hc : c.size + 1 < 2 ^ 63) :
    let (off, out) := JitX64.x64_jmp_rel32 c
    off.toInt = (c.size + 1 : Int) ∧ out = JitX64.emit_u32_le (c.push 0xE9) 0 := by
  unfold JitX64.x64_jmp_rel32
  simp only [Id.run, pure, Hiss.len, Array.size_push, and_true]
  exact Hiss.int64_toInt_ofNat_lt hc

theorem x64_jcc_rel8_disp_off (c : Array UInt8) (cc : UInt8) (hc : c.size + 1 < 2 ^ 63) :
    let (off, out) := JitX64.x64_jcc_rel8 c cc
    off.toInt = (c.size + 1 : Int) ∧ out = (c.push (0x70 ||| cc)).push 0 := by
  unfold JitX64.x64_jcc_rel8
  simp only [Id.run, pure, Hiss.len, Array.size_push, and_true]
  exact Hiss.int64_toInt_ofNat_lt hc

theorem x64_jcc_rel32_disp_off (c : Array UInt8) (cc : UInt8) (hc : c.size + 2 < 2 ^ 63) :
    let (off, out) := JitX64.x64_jcc_rel32 c cc
    off.toInt = (c.size + 2 : Int) ∧ out = JitX64.emit_u32_le ((c.push 0x0F).push (0x80 ||| cc)) 0 := by
  unfold JitX64.x64_jcc_rel32
  simp only [Id.run, pure, Hiss.len, Array.size_push, and_true]
  exact Hiss.int64_toInt_ofNat_lt hc

-- VEX-128 3-byte prefix encoding invariant

theorem x64_vex_xmm_rr_header (c : Array UInt8) (is_f64 : Bool) (op dst src1 src2 : UInt8) :
    (JitX64.x64_vex_xmm_rr c is_f64 op dst src1 src2).size = c.size + 5 ∧
      (JitX64.x64_vex_xmm_rr c is_f64 op dst src1 src2)[c.size]'(by
        unfold JitX64.x64_vex_xmm_rr JitX64.emit_modrm_reg
        simp only [Id.run, pure]
        by_cases h1 : dst &&& 8 == 0 <;> by_cases h2 : src2 &&& 8 == 0 <;>
          simp [h1, h2]; all_goals omega) = 0xC4 := by
  have hshape : ∃ b1 b2 b3 b4 : UInt8,
      JitX64.x64_vex_xmm_rr c is_f64 op dst src1 src2 =
        ((((c.push 0xC4).push b1).push b2).push b3).push b4 := by
    unfold JitX64.x64_vex_xmm_rr JitX64.emit_modrm_reg
    simp only [Id.run, pure]
    by_cases h1 : dst &&& 8 == 0 <;> by_cases h2 : src2 &&& 8 == 0 <;>
      simp only [h1, h2, ↓reduceIte] <;> exact ⟨_, _, _, _, rfl⟩
  obtain ⟨b1, b2, b3, b4, heq⟩ := hshape
  constructor
  · simp [heq]
  · simp only [heq]
    rw [Array.getElem_push_lt (by simp; omega),
      Array.getElem_push_lt (by simp; omega),
      Array.getElem_push_lt (by simp; omega),
      Array.getElem_push_lt (by simp),
      Array.getElem_push_eq]

-- Exact JIT trampoline / dispatch sequences (JitEmit)

theorem jit_emit_update_fast_csp_limit_exact :
    JitEmit.jit_emit_update_fast_csp_limit #[] =
      #[0x48, 0x8D, 0x85, 0x00, 0x02, 0x00, 0x00,  -- lea rax, [rbp + 512]
        0x48, 0x8B, 0x53, 0x40,                    -- mov rdx, [rbx + 64]
        0x48, 0x39, 0xC2,                          -- cmp rdx, rax
        0x48, 0x0F, 0x42, 0xC2,                    -- cmovb rax, rdx
        0x48, 0x89, 0x83, 0xA0, 0x00, 0x00, 0x00]  -- mov [rbx + 160], rax
    := by
  decide

theorem jit_emit_frame_ptr_rax_exact :
    JitEmit.jit_emit_frame_ptr #[] JitEmit.RAX =
      #[0x48, 0x8D, 0x44, 0x6D, 0x00,  -- lea rax, [rbp + rbp*2 + 0] (3 * csp)
        0x48, 0xC1, 0xE0, 0x02,        -- shl rax, 2                 (12 * csp = sizeof(FastCallFrame))
        0x48, 0x8B, 0x53, 0x38,        -- mov rdx, [rbx + 56]
        0x48, 0x01, 0xD0]              -- add rax, rdx
    := by
  decide

theorem jit_emit_jmp_pc_eax_exact :
    JitEmit.jit_emit_jmp_pc_eax #[] =
      #[0x48, 0x8B, 0x53, 0x50,        -- mov rdx, [rbx + 80]
        0x8B, 0x04, 0x82,              -- mov eax, [rdx + rax*4]
        0x48, 0x8B, 0x53, 0x58,        -- mov rdx, [rbx + 88]
        0x48, 0x01, 0xD0,              -- add rax, rdx
        0xFF, 0xE0]                    -- jmp rax
    := by
  decide

-- Register cache invariants (JitRegcache)

theorem rc_reg_off_aligned (vreg : UInt8) :
    JitRegcache.rc_reg_off vreg = (Hiss.cast vreg : Int32) * 8 := rfl

theorem rc_xmm_phys_range (slot : Int64) (h0 : 0 ≤ slot.toInt) (h1 : slot.toInt < 8) :
    let p := JitRegcache.rc_xmm_phys slot
    2 ≤ p.toNat ∧ p.toNat < 10 := by
  unfold JitRegcache.rc_xmm_phys
  simp only [Id.run, pure]
  have hp : (Hiss.cast (slot + 2) : UInt8).toNat = (slot.toInt + 2).toNat := by
    change (BitVec.ofInt 8 (slot + 2).toInt).toNat = (slot.toInt + 2).toNat
    have hsum : (slot + 2).toInt = slot.toInt + 2 := by
      change (slot.toBitVec + 2).toInt = slot.toInt + 2
      rw [BitVec.toInt_add, show (2 : BitVec 64).toInt = 2 from rfl]
      exact bmod64_eq (by change -(2 ^ 63 : Int) ≤ slot.toInt + 2; omega)
        (by change slot.toInt + 2 < 2 ^ 63; omega)
    rw [hsum, BitVec.toNat_ofInt]
    omega
  rw [hp]; omega

theorem rc_xmm_prot_bit_roundtrip (slot : Int64) (h0 : 0 ≤ slot.toInt) (h1 : slot.toInt < 8) :
    JitRegcache.rc_xmm_prot_bit (JitRegcache.rc_xmm_phys slot) = JitRegcache.rc_bit slot := by
  have hval : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 ∨
      slot = 4 ∨ slot = 5 ∨ slot = 6 ∨ slot = 7 := by
    have : slot.toInt = 0 ∨ slot.toInt = 1 ∨ slot.toInt = 2 ∨ slot.toInt = 3 ∨
        slot.toInt = 4 ∨ slot.toInt = 5 ∨ slot.toInt = 6 ∨ slot.toInt = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h
    · left; exact int64_ext_toInt h
    · right; left; exact int64_ext_toInt h
    · right; right; left; exact int64_ext_toInt h
    · right; right; right; left; exact int64_ext_toInt h
    · right; right; right; right; left; exact int64_ext_toInt h
    · right; right; right; right; right; left; exact int64_ext_toInt h
    · right; right; right; right; right; right; left; exact int64_ext_toInt h
    · right; right; right; right; right; right; right; exact int64_ext_toInt h
  rcases hval with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rc_bit_single_bit (slot : Int64) :
    ∃ k : Nat, k < 8 ∧ (JitRegcache.rc_bit slot).toNat = 2 ^ k := by
  have hlt : (slot.toBitVec &&& 7).toNat < 8 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hval : slot &&& 7 = 0 ∨ slot &&& 7 = 1 ∨ slot &&& 7 = 2 ∨ slot &&& 7 = 3 ∨
      slot &&& 7 = 4 ∨ slot &&& 7 = 5 ∨ slot &&& 7 = 6 ∨ slot &&& 7 = 7 := by
    have : (slot.toBitVec &&& 7).toNat = 0 ∨ (slot.toBitVec &&& 7).toNat = 1 ∨
        (slot.toBitVec &&& 7).toNat = 2 ∨ (slot.toBitVec &&& 7).toNat = 3 ∨
        (slot.toBitVec &&& 7).toNat = 4 ∨ (slot.toBitVec &&& 7).toNat = 5 ∨
        (slot.toBitVec &&& 7).toNat = 6 ∨ (slot.toBitVec &&& 7).toNat = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h
    · left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; right; right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; right; right; right; right; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
  unfold JitRegcache.rc_bit
  simp only [Id.run, pure]
  rcases hval with h | h | h | h | h | h | h | h <;> rw [h]
  · exact ⟨0, by omega, by decide⟩
  · exact ⟨1, by omega, by decide⟩
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨3, by omega, by decide⟩
  · exact ⟨4, by omega, by decide⟩
  · exact ⟨5, by omega, by decide⟩
  · exact ⟨6, by omega, by decide⟩
  · exact ⟨7, by omega, by decide⟩

-- Conservative callee zero-init mask fallbacks (wasm/jit_emit.goose, unlocked in hiss v0.3.1)

theorem jit_callee_zero_mask_ref_or_ext_all (ir : Array JitEmit.IrInstr)
    (callee : JitEmit.FunctionBody) (lbits : Array UInt64)
    (h : callee.has_ref_locals = true ∨ callee.ext_locals = true) :
    JitEmit.jit_callee_zero_mask ir callee lbits = .ok 0xFF := by
  unfold JitEmit.jit_callee_zero_mask
  dsimp only
  rcases h with hr | he
  · rw [ite_eq_left (by simp [hr])]; rfl
  · rw [ite_eq_left (by simp [he])]; rfl

theorem jit_callee_zero_mask_locals_oob_all (ir : Array JitEmit.IrInstr)
    (callee : JitEmit.FunctionBody) (lbits : Array UInt64)
    (h : callee.non_param_locals = 0 ∨ 8 < callee.non_param_locals.toNat) :
    JitEmit.jit_callee_zero_mask ir callee lbits = .ok 0xFF := by
  unfold JitEmit.jit_callee_zero_mask
  dsimp only
  rcases h with h0 | hgt
  · rw [ite_eq_left (by simp [h0]; left; left; left; decide)]; rfl
  · have hnl : ¬ ((Hiss.cast callee.non_param_locals : Int64) ≤ 8) := by
      intro hle
      have hcast : (Hiss.cast callee.non_param_locals : Int64).toInt =
          (callee.non_param_locals.toNat : Int) := by
        have := callee.non_param_locals.toBitVec.isLt
        change (Int64.ofNat callee.non_param_locals.toNat).toInt = _
        exact Hiss.int64_toInt_ofNat_lt (by change callee.non_param_locals.toBitVec.toNat < 2 ^ 63; omega)
      have hi := Int64.le_iff_toInt_le.mp hle
      rw [hcast] at hi; change (callee.non_param_locals.toNat : Int) ≤ 8 at hi; omega
    rw [ite_eq_left (by simp [hnl])]; rfl

theorem jit_callee_zero_mask_empty_ir_all (ir : Array JitEmit.IrInstr)
    (callee : JitEmit.FunctionBody) (lbits : Array UInt64)
    (h : callee.ir_len = 0) :
    JitEmit.jit_callee_zero_mask ir callee lbits = .ok 0xFF := by
  unfold JitEmit.jit_callee_zero_mask
  dsimp only
  by_cases h1 : ((((decide ((Hiss.cast callee.non_param_locals : Int64) > 0) &&
      decide ((Hiss.cast callee.non_param_locals : Int64) ≤ 8)) &&
      (!callee.has_ref_locals)) && (!callee.ext_locals)) = true)
  · have h1' : (!(decide ((Hiss.cast callee.non_param_locals : Int64) > 0) &&
        decide ((Hiss.cast callee.non_param_locals : Int64) ≤ 8) &&
        (!callee.has_ref_locals) && (!callee.ext_locals))) = false := by
      rw [h1]; rfl
    rw [ite_eq_right (by rw [h1']; exact Bool.false_ne_true)]
    have hcast0 : (Hiss.cast (0 : UInt32) : Int64) = 0 := by decide
    have hadd0 : (Hiss.cast callee.ir_start : Int64) + 0 = (Hiss.cast callee.ir_start : Int64) :=
      Int64.add_zero _
    have hnotlt : ¬ ((Hiss.cast callee.ir_start : Int64) < (Hiss.cast callee.ir_start : Int64)) := by
      rw [Int64.lt_iff_toInt_lt]; omega
    rw [ite_eq_left (by simp [h, hcast0, hadd0, hnotlt])]; rfl
  · have h1' : (!(decide ((Hiss.cast callee.non_param_locals : Int64) > 0) &&
        decide ((Hiss.cast callee.non_param_locals : Int64) ≤ 8) &&
        (!callee.has_ref_locals) && (!callee.ext_locals))) = true := by
      cases hval : (decide ((Hiss.cast callee.non_param_locals : Int64) > 0) &&
          decide ((Hiss.cast callee.non_param_locals : Int64) ≤ 8) &&
          (!callee.has_ref_locals) && (!callee.ext_locals))
      · rfl
      · exact absurd hval h1
    rw [ite_eq_left h1']; rfl

end GoslingProofs.JitX64Props
