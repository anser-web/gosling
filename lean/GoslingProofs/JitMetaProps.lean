-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 The Anser Contributors

import Std.Tactic.BVDecide
import GoslingProofs.BitLemmas
import GoslingProofs.Gen.IrBuilder
import GoslingProofs.Gen.CompileSimd
import GoslingProofs.Gen.Linker
import GoslingProofs.Gen.Jit
import GoslingProofs.Gen.JitLoop
import GoslingProofs.Gen.JitRegcache
import GoslingProofs.Gen.JitX64

namespace GoslingProofs.JitMetaProps

open GoslingProofs.BitLemmas

-- IR builder alignment and fuel invariants (wasm/ir_builder.goose)

theorem mem_natural_align_log2_le_3 (op : UInt8) :
    Gen.IrBuilder.mem_natural_align_log2 op ≤ 3 := by
  unfold Gen.IrBuilder.mem_natural_align_log2
  simp only [Id.run, pure]
  split <;> (try split) <;> (try split) <;> decide

theorem ir_fuel_byte_bounds (ops : UInt32) :
    1 ≤ Gen.IrBuilder.ir_fuel_byte ops ∧ Gen.IrBuilder.ir_fuel_byte ops ≤ 255 := by
  unfold Gen.IrBuilder.ir_fuel_byte Hiss.min Hiss.max
  simp only [Id.run, pure, Hiss.cast_u32_u8_eq]
  constructor
  · by_cases h1 : ops < 1 <;> by_cases h2 : (255 : UInt32) < (if ops < 1 then 1 else ops)
    · rw [ite_eq_left h1] at h2 ⊢; rw [ite_eq_left h2]; decide
    · rw [ite_eq_left h1] at h2 ⊢; rw [ite_eq_right h2]; decide
    · rw [ite_eq_right h1] at h2 ⊢; rw [ite_eq_left h2]; decide
    · rw [ite_eq_right h1] at h2 ⊢; rw [ite_eq_right h2]
      have hlo : 1 ≤ ops.toNat := by
        have : ¬ ops.toNat < 1 := fun lt => h1 ((UInt32.lt_iff_toNat_lt (a := ops) (b := 1)).mpr lt); omega
      have hhi : ops.toNat ≤ 255 := by
        have : ¬ 255 < ops.toNat := fun lt => h2 ((UInt32.lt_iff_toNat_lt (a := 255) (b := ops)).mpr lt); omega
      change 1 ≤ ops.toNat % 256; omega
  · by_cases h1 : ops < 1 <;> by_cases h2 : (255 : UInt32) < (if ops < 1 then 1 else ops)
    · rw [ite_eq_left h1] at h2 ⊢; rw [ite_eq_left h2]; decide
    · rw [ite_eq_left h1] at h2 ⊢; rw [ite_eq_right h2]; decide
    · rw [ite_eq_right h1] at h2 ⊢; rw [ite_eq_left h2]; decide
    · rw [ite_eq_right h1] at h2 ⊢; rw [ite_eq_right h2]
      have hhi : ops.toNat ≤ 255 := by
        have : ¬ 255 < ops.toNat := fun lt => h2 ((UInt32.lt_iff_toNat_lt (a := 255) (b := ops)).mpr lt); omega
      change ops.toNat % 256 ≤ 255; omega

-- SIMD memory alignment & lane count invariant (wasm/compile_simd.goose)

theorem simd_mem_align_and_lanes_spec (sub_op : UInt32) :
    let (align, lanes) := Gen.CompileSimd.simd_mem_align_and_lanes sub_op
    align ≤ 4 ∧ (lanes = 0 ∨ lanes.toNat * 2 ^ align.toNat = 16) := by
  unfold Gen.CompileSimd.simd_mem_align_and_lanes
  simp only [Id.run, pure]
  repeat (split; try (exact ⟨by decide, by decide⟩))
  exact ⟨by decide, by decide⟩

-- Linker mem0 load/store specialization invariants (wasm/linker.goose)

theorem mem0_load_kind_range (op : Gen.Linker.IrOp) :
    let (kind, ok) := Gen.Linker.mem0_load_kind op
    ok = true → kind ≤ 13 := by
  cases op <;> decide

theorem mem0_store_kind_range (op : Gen.Linker.IrOp) :
    let (kind, ok) := Gen.Linker.mem0_store_kind op
    ok = true → kind = 0 ∨ kind = 1 ∨ (4 ≤ kind ∧ kind ≤ 8) := by
  cases op <;> decide

private def mem0_load_kind_inv : UInt8 → Gen.Linker.IrOp
  | 0 => .I32Load | 1 => .I64Load | 2 => .F32Load | 3 => .F64Load
  | 4 => .I32Load8S | 5 => .I32Load8U | 6 => .I32Load16S | 7 => .I32Load16U
  | 8 => .I64Load8S | 9 => .I64Load8U | 10 => .I64Load16S | 11 => .I64Load16U
  | 12 => .I64Load32S | 13 => .I64Load32U | _ => .Nop

private def mem0_store_kind_inv : UInt8 → Gen.Linker.IrOp
  | 0 => .I32Store | 1 => .I64Store | 4 => .I32Store8 | 5 => .I32Store16
  | 6 => .I64Store8 | 7 => .I64Store16 | 8 => .I64Store32 | _ => .Nop

private theorem mem0_load_kind_left_inv (op : Gen.Linker.IrOp) :
    (Gen.Linker.mem0_load_kind op).2 = true →
      mem0_load_kind_inv (Gen.Linker.mem0_load_kind op).1 = op := by
  cases op <;> decide

private theorem mem0_store_kind_left_inv (op : Gen.Linker.IrOp) :
    (Gen.Linker.mem0_store_kind op).2 = true →
      mem0_store_kind_inv (Gen.Linker.mem0_store_kind op).1 = op := by
  cases op <;> decide

theorem mem0_load_kind_injective (a b : Gen.Linker.IrOp)
    (ha : (Gen.Linker.mem0_load_kind a).2 = true)
    (hb : (Gen.Linker.mem0_load_kind b).2 = true)
    (heq : (Gen.Linker.mem0_load_kind a).1 = (Gen.Linker.mem0_load_kind b).1) :
    a = b := by
  calc a = mem0_load_kind_inv (Gen.Linker.mem0_load_kind a).1 := (mem0_load_kind_left_inv a ha).symm
    _ = mem0_load_kind_inv (Gen.Linker.mem0_load_kind b).1 := by rw [heq]
    _ = b := mem0_load_kind_left_inv b hb

theorem mem0_store_kind_injective (a b : Gen.Linker.IrOp)
    (ha : (Gen.Linker.mem0_store_kind a).2 = true)
    (hb : (Gen.Linker.mem0_store_kind b).2 = true)
    (heq : (Gen.Linker.mem0_store_kind a).1 = (Gen.Linker.mem0_store_kind b).1) :
    a = b := by
  calc a = mem0_store_kind_inv (Gen.Linker.mem0_store_kind a).1 := (mem0_store_kind_left_inv a ha).symm
    _ = mem0_store_kind_inv (Gen.Linker.mem0_store_kind b).1 := by rw [heq]
    _ = b := mem0_store_kind_left_inv b hb

-- JIT opcode classification & loop invariant cross-check (wasm/jit.goose & wasm/jit_loop.goose)

def irOpToLoop : Gen.Jit.IrOp → Gen.JitLoop.IrOp
  | .Nop => .Nop | .TrapUnreach => .TrapUnreach | .Br => .Br | .BrIf => .BrIf
  | .BrIfZero => .BrIfZero | .BrIfI32Eq => .BrIfI32Eq | .BrIfI32Ne => .BrIfI32Ne
  | .BrIfI32LtS => .BrIfI32LtS | .BrIfI32LtU => .BrIfI32LtU | .BrIfI32GtS => .BrIfI32GtS
  | .BrIfI32GtU => .BrIfI32GtU | .BrIfI32LeS => .BrIfI32LeS | .BrIfI32LeU => .BrIfI32LeU
  | .BrIfI32GeS => .BrIfI32GeS | .BrIfI32GeU => .BrIfI32GeU
  | .BrIfI32EqImm => .BrIfI32EqImm | .BrIfI32NeImm => .BrIfI32NeImm
  | .BrIfI32LtSImm => .BrIfI32LtSImm | .BrIfI32LtUImm => .BrIfI32LtUImm
  | .BrIfI32GtSImm => .BrIfI32GtSImm | .BrIfI32GtUImm => .BrIfI32GtUImm
  | .BrIfI32LeSImm => .BrIfI32LeSImm | .BrIfI32LeUImm => .BrIfI32LeUImm
  | .BrIfI32GeSImm => .BrIfI32GeSImm | .BrIfI32GeUImm => .BrIfI32GeUImm
  | .BrIfF64Lt => .BrIfF64Lt | .BrIfF64Gt => .BrIfF64Gt | .BrIfF64Le => .BrIfF64Le
  | .BrIfF64Ge => .BrIfF64Ge | .BrIfNotF64Lt => .BrIfNotF64Lt | .BrIfNotF64Gt => .BrIfNotF64Gt
  | .BrIfNotF64Le => .BrIfNotF64Le | .BrIfNotF64Ge => .BrIfNotF64Ge
  | .BrIfF64LtConst => .BrIfF64LtConst | .BrIfF64GtConst => .BrIfF64GtConst
  | .BrIfF64LeConst => .BrIfF64LeConst | .BrIfF64GeConst => .BrIfF64GeConst
  | .BrIfNotF64LtConst => .BrIfNotF64LtConst | .BrIfNotF64GtConst => .BrIfNotF64GtConst
  | .BrIfNotF64LeConst => .BrIfNotF64LeConst | .BrIfNotF64GeConst => .BrIfNotF64GeConst
  | .I32AddBrIfLeS => .I32AddBrIfLeS | .I32AddBrIfLtS => .I32AddBrIfLtS
  | .I32AddBrIfLeU => .I32AddBrIfLeU | .I32AddBrIfLtU => .I32AddBrIfLtU
  | .I32AddBrIfNe => .I32AddBrIfNe | .I32IncBrIfLtS => .I32IncBrIfLtS
  | .I32IncBrIfLeS => .I32IncBrIfLeS | .I32IncBrIfLtU => .I32IncBrIfLtU
  | .I32IncBrIfLeU => .I32IncBrIfLeU | .I32IncBrIfNe => .I32IncBrIfNe
  | .I32AddImmBrIfNe => .I32AddImmBrIfNe | .I32DecBrIf => .I32DecBrIf
  | .F64AddBrIfGtConst => .F64AddBrIfGtConst | .BrTable => .BrTable
  | .CallInternal => .CallInternal | .CallImport => .CallImport | .CallIndirect => .CallIndirect
  | .Ret0 => .Ret0 | .Ret1 => .Ret1 | .RetI32Add => .RetI32Add | .RetN => .RetN
  | .Mov => .Mov | .MovV128 => .MovV128 | .ConstU32 => .ConstU32 | .Const64 => .Const64
  | .Select => .Select | .GlobalGet => .GlobalGet | .GlobalSet => .GlobalSet
  | .RefNull => .RefNull | .RefIsNull => .RefIsNull | .RefFunc => .RefFunc
  | .I32Load => .I32Load | .I32LoadAdd => .I32LoadAdd | .I64Load => .I64Load
  | .F32Load => .F32Load | .F64Load => .F64Load | .I32Load8S => .I32Load8S
  | .I32Load8U => .I32Load8U | .I32Load8UAdd => .I32Load8UAdd
  | .I32Load16S => .I32Load16S | .I32Load16U => .I32Load16U
  | .I64Load8S => .I64Load8S | .I64Load8U => .I64Load8U
  | .I64Load16S => .I64Load16S | .I64Load16U => .I64Load16U
  | .I64Load32S => .I64Load32S | .I64Load32U => .I64Load32U
  | .I32Store => .I32Store | .I32StoreAdd => .I32StoreAdd | .I64Store => .I64Store
  | .I32Store8 => .I32Store8 | .I32Store8Imm => .I32Store8Imm
  | .I32Store8ImmAdd => .I32Store8ImmAdd | .I32Store16 => .I32Store16
  | .I64Store8 => .I64Store8 | .I64Store16 => .I64Store16 | .I64Store32 => .I64Store32
  | .MemorySize => .MemorySize | .MemoryGrow => .MemoryGrow
  | .I32Add => .I32Add | .I32Sub => .I32Sub | .I32Mul => .I32Mul
  | .I32DivS => .I32DivS | .I32DivU => .I32DivU | .I32RemS => .I32RemS | .I32RemU => .I32RemU
  | .I32And => .I32And | .I32Or => .I32Or | .I32Xor => .I32Xor
  | .I32Shl => .I32Shl | .I32ShrS => .I32ShrS | .I32ShrU => .I32ShrU
  | .I32Rotl => .I32Rotl | .I32Rotr => .I32Rotr
  | .I32AddImm => .I32AddImm | .I32SubImm => .I32SubImm | .I32MulImm => .I32MulImm
  | .I32AndImm => .I32AndImm | .I32OrImm => .I32OrImm | .I32XorImm => .I32XorImm
  | .I32ShlImm => .I32ShlImm | .I32ShrSImm => .I32ShrSImm | .I32ShrUImm => .I32ShrUImm
  | .I32RotlImm => .I32RotlImm | .I32RotrImm => .I32RotrImm
  | .I32XorRotlImm => .I32XorRotlImm | .I32AddRotlImm => .I32AddRotlImm
  | .I32XorShrUImm => .I32XorShrUImm | .I32Eqz => .I32Eqz
  | .I32Clz => .I32Clz | .I32Ctz => .I32Ctz | .I32Popcnt => .I32Popcnt
  | .I32Eq => .I32Eq | .I32Ne => .I32Ne | .I32LtS => .I32LtS | .I32LtU => .I32LtU
  | .I32GtS => .I32GtS | .I32GtU => .I32GtU | .I32LeS => .I32LeS | .I32LeU => .I32LeU
  | .I32GeS => .I32GeS | .I32GeU => .I32GeU
  | .I32EqImm => .I32EqImm | .I32NeImm => .I32NeImm
  | .I32LtSImm => .I32LtSImm | .I32LtUImm => .I32LtUImm
  | .I32GtSImm => .I32GtSImm | .I32GtUImm => .I32GtUImm
  | .I32LeSImm => .I32LeSImm | .I32LeUImm => .I32LeUImm
  | .I32GeSImm => .I32GeSImm | .I32GeUImm => .I32GeUImm
  | .I64Add => .I64Add | .I64Sub => .I64Sub | .I64Mul => .I64Mul
  | .I64MulConst => .I64MulConst | .I64XorMulConst => .I64XorMulConst
  | .I64DivS => .I64DivS | .I64DivU => .I64DivU | .I64RemS => .I64RemS | .I64RemU => .I64RemU
  | .I64And => .I64And | .I64Or => .I64Or | .I64Xor => .I64Xor
  | .I64Shl => .I64Shl | .I64ShrS => .I64ShrS | .I64ShrU => .I64ShrU
  | .I64ShrUImm => .I64ShrUImm | .I64Rotl => .I64Rotl | .I64Rotr => .I64Rotr
  | .I64Eqz => .I64Eqz | .I64Clz => .I64Clz | .I64Ctz => .I64Ctz | .I64Popcnt => .I64Popcnt
  | .I64Eq => .I64Eq | .I64Ne => .I64Ne | .I64LtS => .I64LtS | .I64LtU => .I64LtU
  | .I64GtS => .I64GtS | .I64GtU => .I64GtU | .I64LeS => .I64LeS | .I64LeU => .I64LeU
  | .I64GeS => .I64GeS | .I64GeU => .I64GeU
  | .F32Add => .F32Add | .F32Sub => .F32Sub | .F32Mul => .F32Mul | .F32Div => .F32Div
  | .F32Unary => .F32Unary | .F32MinMax => .F32MinMax | .F32Cmp => .F32Cmp
  | .F64Add => .F64Add | .F64Sub => .F64Sub | .F64Mul => .F64Mul | .F64Div => .F64Div
  | .F64AddConst => .F64AddConst | .F64SubConst => .F64SubConst
  | .F64MulConst => .F64MulConst | .F64MulAdd => .F64MulAdd | .F64SubAdd => .F64SubAdd
  | .F64Unary => .F64Unary | .F64MinMax => .F64MinMax | .F64Cmp => .F64Cmp
  | .F64CmpConst => .F64CmpConst | .I32WrapI64 => .I32WrapI64
  | .I64ExtendI32S => .I64ExtendI32S | .I64ExtendI32U => .I64ExtendI32U
  | .F64ConvertI32S => .F64ConvertI32S | .F64ConvertI32U => .F64ConvertI32U
  | .F32ConvertI32S => .F32ConvertI32S | .F32ConvertI32U => .F32ConvertI32U
  | .F64PromoteF32 => .F64PromoteF32 | .F32DemoteF64 => .F32DemoteF64
  | .I32Extend8S => .I32Extend8S | .I32Extend16S => .I32Extend16S
  | .I64Extend8S => .I64Extend8S | .I64Extend16S => .I64Extend16S | .I64Extend32S => .I64Extend32S
  | .ConvCold => .ConvCold | .TableGet => .TableGet | .TableSet => .TableSet
  | .BulkOp => .BulkOp | .WideArith => .WideArith | .V128Load => .V128Load
  | .V128Store => .V128Store | .V128Const => .V128Const | .SimdMem => .SimdMem
  | .SimdOp => .SimdOp | .SimdShuffle => .SimdShuffle | .SimdBitselect => .SimdBitselect
  | .SimdTernary => .SimdTernary | .SelectV128 => .SelectV128
  | .GlobalGetV128 => .GlobalGetV128 | .GlobalSetV128 => .GlobalSetV128
  | .RetV128 => .RetV128 | .ReturnCall => .ReturnCall
  | .ReturnCallIndirect => .ReturnCallIndirect | .CallRef => .CallRef
  | .ReturnCallRef => .ReturnCallRef | .RefAsNonNull => .RefAsNonNull
  | .Throw => .Throw | .ThrowRef => .ThrowRef | .MemLoadIdx => .MemLoadIdx
  | .MemStoreIdx => .MemStoreIdx | .MemLoad64 => .MemLoad64 | .MemStore64 => .MemStore64
  | .MemorySizeIdx => .MemorySizeIdx | .MemoryGrowIdx => .MemoryGrowIdx
  | .MemoryGrow64 => .MemoryGrow64 | .LocalGetExt => .LocalGetExt
  | .LocalSetExt => .LocalSetExt | .CallExt => .CallExt | .AtomicOp => .AtomicOp

theorem jit_cond_branch_implies_branch_cat (op : Gen.Jit.IrOp) :
    Gen.JitLoop.jit_is_cond_branch_op (irOpToLoop op) = true →
      Gen.Jit.jit_op_category op = Gen.Jit.JIT_CAT_BRANCH := by
  cases op <;> decide

theorem jit_mem_op_width_valid (op : Gen.JitLoop.IrOp) :
    let w := Gen.JitLoop.jit_mem_op_width op
    w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
  cases op <;> decide

theorem jit_mem_op_width_implies_mem_cat (op : Gen.Jit.IrOp) :
    Gen.JitLoop.jit_mem_op_width (irOpToLoop op) ≠ 0 →
      Gen.Jit.jit_op_category op = Gen.Jit.JIT_CAT_MEM := by
  cases op <;> decide

theorem jit_is_cold_op_popcnt_iff (ins : Gen.Jit.IrInstr) (cpu_feats : Int32)
    (h : ins.op = .I32Popcnt ∨ ins.op = .I64Popcnt) :
    Gen.Jit.jit_is_cold_op ins cpu_feats = ((cpu_feats &&& Gen.Jit.CPU_FEAT_POPCNT) == 0) := by
  rcases h with h | h <;> (unfold Gen.Jit.jit_is_cold_op; simp [h])

theorem jit_is_cold_op_minmax_iff (ins : Gen.Jit.IrInstr) (cpu_feats : Int32)
    (h : ins.op = .F32MinMax ∨ ins.op = .F64MinMax) :
    Gen.Jit.jit_is_cold_op ins cpu_feats = (ins.imm != Gen.Jit.FMM_COPYSIGN) := by
  rcases h with h | h <;> (unfold Gen.Jit.jit_is_cold_op; simp [h])

-- Register cache physical mapping & protection bit round-trips (wasm/jit_regcache.goose)

theorem rc_gpr_prot_bit_roundtrip (slot : Int64) (h0 : 0 ≤ slot) (h6 : slot < 6) :
    Gen.JitRegcache.rc_gpr_prot_bit (Gen.JitRegcache.rc_gpr_phys slot) =
      Gen.JitRegcache.rc_bit slot := by
  have hv : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 ∨ slot = 4 ∨ slot = 5 := by
    have h1 : (0 : Int) ≤ slot.toInt := by simpa using Int64.le_iff_toInt_le.mp h0
    have h2 : slot.toInt < 6 := by simpa using Int64.lt_iff_toInt_lt.mp h6
    have : slot.toInt = 0 ∨ slot.toInt = 1 ∨ slot.toInt = 2 ∨
        slot.toInt = 3 ∨ slot.toInt = 4 ∨ slot.toInt = 5 := by omega
    rcases this with h | h | h | h | h | h
    · left; exact int64_ext_toInt h
    · right; left; exact int64_ext_toInt h
    · right; right; left; exact int64_ext_toInt h
    · right; right; right; left; exact int64_ext_toInt h
    · right; right; right; right; left; exact int64_ext_toInt h
    · right; right; right; right; right; exact int64_ext_toInt h
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rc_gpr_phys_distinct :
    ([0, 1, 2, 3, 4, 5] : List Int64).map Gen.JitRegcache.rc_gpr_phys =
      [Gen.JitRegcache.RSI, Gen.JitRegcache.RDI, Gen.JitRegcache.R8,
       Gen.JitRegcache.R9, Gen.JitRegcache.R10, Gen.JitRegcache.R11] := by
  decide

theorem rc_ctz_slot_lt_8 (mask : UInt8) :
    0 ≤ Gen.JitRegcache.rc_ctz_slot mask ∧ Gen.JitRegcache.rc_ctz_slot mask < 8 := by
  unfold Gen.JitRegcache.rc_ctz_slot
  simp only [Id.run, pure]
  have hlt : ((Hiss.ctz (Hiss.cast mask : UInt64)).toBitVec &&& 7).slt 8 = true := by bv_decide
  have hnn : (0 : BitVec 64).sle ((Hiss.ctz (Hiss.cast mask : UInt64)).toBitVec &&& 7) = true := by bv_decide
  exact ⟨Int64.le_iff_toInt_le.mpr (BitVec.sle_iff_toInt_le.mp hnn),
         Int64.lt_iff_toInt_lt.mpr (BitVec.slt_iff_toInt_lt.mp hlt)⟩

theorem rc_ctz_slot_rc_bit_roundtrip (slot : Int64) :
    Gen.JitRegcache.rc_ctz_slot (Gen.JitRegcache.rc_bit slot) = slot &&& 7 := by
  have hv : slot &&& 7 = 0 ∨ slot &&& 7 = 1 ∨ slot &&& 7 = 2 ∨ slot &&& 7 = 3 ∨
      slot &&& 7 = 4 ∨ slot &&& 7 = 5 ∨ slot &&& 7 = 6 ∨ slot &&& 7 = 7 := by
    have hlt : (slot.toBitVec &&& 7).ult 8 = true := by bv_decide
    have hnat : (slot &&& 7).toBitVec.toNat < 8 := BitVec.ult_iff_toNat_lt.mp hlt
    have : (slot &&& 7).toBitVec.toNat = 0 ∨ (slot &&& 7).toBitVec.toNat = 1 ∨
        (slot &&& 7).toBitVec.toNat = 2 ∨ (slot &&& 7).toBitVec.toNat = 3 ∨
        (slot &&& 7).toBitVec.toNat = 4 ∨ (slot &&& 7).toBitVec.toNat = 5 ∨
        (slot &&& 7).toBitVec.toNat = 6 ∨ (slot &&& 7).toBitVec.toNat = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h
    · left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; right; right; right; left; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
    · right; right; right; right; right; right; right; exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
  unfold Gen.JitRegcache.rc_bit
  simp only [Id.run, pure]
  rcases hv with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

-- x86-64 NOP padding & POPCNT encoding (wasm/jit_x64.goose)

theorem x64_align_nops_non_pow2 (c : Array UInt8) (align : Int64)
    (h : ¬ (align > 1 ∧ (align &&& (align - 1)) = 0)) :
    Gen.JitX64.x64_align_nops c align = c := by
  unfold Gen.JitX64.x64_align_nops
  simp only [Id.run, pure]
  by_cases h1 : align > 1
  · have h2 : align &&& (align - 1) ≠ 0 := fun hz => h ⟨h1, hz⟩
    have hbf : (align &&& (align - 1) == 0) = false := beq_eq_false_iff_ne.mpr h2
    simp [h1, hbf]
  · simp [h1]

theorem x64_popcnt_same_reg_size (c : Array UInt8) (w : Bool) (r : UInt8) :
    (Gen.JitX64.x64_popcnt c w r r).size =
      (Gen.JitX64.emit_rex (c.push 0xF3) w r 0 r).size + 3 := by
  simp [Gen.JitX64.x64_popcnt, Gen.JitX64.emit_modrm_reg, Id.run, pure]

theorem x64_popcnt_breaks_false_dep (c : Array UInt8) (w : Bool) (dst src : UInt8)
    (hne : dst ≠ src) :
    Gen.JitX64.x64_popcnt c w dst src =
      Gen.JitX64.emit_modrm_reg
        (((Gen.JitX64.emit_rex ((Gen.JitX64.x64_mov_ri32 c dst 0).push 0xF3) w dst 0 src).push 0x0F).push 0xB8)
        dst src := by
  simp [Gen.JitX64.x64_popcnt, Id.run, pure, hne]

theorem x64_align_nops_zero (c : Array UInt8) :
    Gen.JitX64.x64_align_nops c 0 = c :=
  x64_align_nops_non_pow2 c 0 (by decide)

theorem x64_align_nops_one (c : Array UInt8) :
    Gen.JitX64.x64_align_nops c 1 = c :=
  x64_align_nops_non_pow2 c 1 (by decide)

private theorem ctzAux_first_bit (n fuel acc : Nat) (hpos : 0 < n) (hlt : n < 2 ^ fuel) :
    let d := Hiss.ctzAux n fuel acc - acc
    d < fuel ∧ (n >>> d) &&& 1 = 1 := by
  induction fuel generalizing n acc with
  | zero => simp at hlt; omega
  | succ f ih =>
      unfold Hiss.ctzAux
      by_cases hz : n &&& 1 = 0
      · have hmod : n % 2 = 0 := by rwa [Nat.and_one_is_mod] at hz
        have hif : (n &&& 1 == 0) = true := beq_iff_eq.mpr hz
        simp only [hif, ↓reduceIte]
        have hshr_pos : 0 < n >>> 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
        have hshr_lt : n >>> 1 < 2 ^ f := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_lt_of_lt_mul (by
            rw [show 2 ^ 1 * 2 ^ f = 2 ^ (f + 1) by rw [Nat.pow_succ]; omega]; exact hlt)
        have hge : acc + 1 ≤ Hiss.ctzAux (n >>> 1) f (acc + 1) := Hiss.ctzAux_ge (n >>> 1) f (acc + 1)
        obtain ⟨hd_lt, hbit⟩ := ih (n >>> 1) (acc + 1) hshr_pos hshr_lt
        let d' := Hiss.ctzAux (n >>> 1) f (acc + 1) - (acc + 1)
        have hd_eq : Hiss.ctzAux (n >>> 1) f (acc + 1) - acc = d' + 1 := by omega
        rw [hd_eq]
        refine ⟨by omega, ?_⟩
        rw [Nat.shiftRight_eq_div_pow, show 2 ^ (d' + 1) = 2 ^ 1 * 2 ^ d' by rw [Nat.pow_succ]; omega,
          ← Nat.div_div_eq_div_mul]
        simpa [d', Nat.shiftRight_eq_div_pow] using hbit
      · have hbit : n &&& 1 = 1 := by rw [Nat.and_one_is_mod] at hz ⊢; omega
        have hif : (n &&& 1 == 0) = false := beq_eq_false_iff_ne.mpr hz
        simp only [hif, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.shiftRight_zero]
        exact ⟨by omega, hbit⟩

theorem rc_pick_slot_free_is_free (valid pinned prot_mask slot_mask : UInt8) (ages : Array UInt32)
    (hfree : (~~~((valid ||| pinned) ||| prot_mask)) &&& slot_mask ≠ 0) :
    let free := (~~~((valid ||| pinned) ||| prot_mask)) &&& slot_mask
    ∃ s : Int64,
      Gen.JitRegcache.rc_pick_slot valid pinned prot_mask slot_mask ages = .ok s ∧
        0 ≤ s.toInt ∧ s.toInt < 8 ∧
        (free.toNat >>> s.toInt.toNat) &&& 1 = 1 := by
  intro free
  have hne : (free != 0) = true := by
    change (!(free == 0)) = true; simp; exact hfree
  have hres : Gen.JitRegcache.rc_pick_slot valid pinned prot_mask slot_mask ages =
      .ok (Gen.JitRegcache.rc_ctz_slot free) := by
    unfold Gen.JitRegcache.rc_pick_slot
    change (if (free != 0) then pure (Gen.JitRegcache.rc_ctz_slot free) else _) = _
    simp [hne, pure, Except.pure]
  refine ⟨Gen.JitRegcache.rc_ctz_slot free, hres, ?_, ?_, ?_⟩
  · exact Int64.le_iff_toInt_le.mp (rc_ctz_slot_lt_8 free).1
  · exact Int64.lt_iff_toInt_lt.mp (rc_ctz_slot_lt_8 free).2
  · have hpos : 0 < free.toNat := by
      have : free.toNat ≠ 0 := fun hz => hfree (UInt8.toNat_inj.mp hz); omega
    have hlt8 : free.toNat < 2 ^ 8 := free.toBitVec.isLt
    have hlt64 : free.toNat < 2 ^ 64 := by omega
    have hctz_eq : Hiss.ctzAux free.toNat 64 0 = Hiss.ctzAux free.toNat 8 0 := by
      have haux : ∀ m k n acc, 0 < n → n < 2 ^ m →
          Hiss.ctzAux n (m + k) acc = Hiss.ctzAux n m acc := by
        intro m
        induction m with
        | zero => intro k n acc hpos hlt; simp at hlt; omega
        | succ m ih =>
            intro k n acc hpos hlt
            rw [show m + 1 + k = (m + k) + 1 by omega]
            unfold Hiss.ctzAux
            by_cases hz : n &&& 1 = 0
            · have hmod : n % 2 = 0 := by rwa [Nat.and_one_is_mod] at hz
              have hif : (n &&& 1 == 0) = true := beq_iff_eq.mpr hz
              simp only [hif, ↓reduceIte]
              have hshr_pos : 0 < n >>> 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
              have hshr_lt : n >>> 1 < 2 ^ m := by
                rw [Nat.shiftRight_eq_div_pow]
                exact Nat.div_lt_of_lt_mul (by
                  rw [show 2 ^ 1 * 2 ^ m = 2 ^ (m + 1) by rw [Nat.pow_succ]; omega]; exact hlt)
              exact ih k (n >>> 1) (acc + 1) hshr_pos hshr_lt
            · have hif : (n &&& 1 == 0) = false := beq_eq_false_iff_ne.mpr hz
              simp only [hif, Bool.false_eq_true, ↓reduceIte]
      exact haux 8 56 free.toNat 0 hpos hlt8
    have hcast_nat : (Hiss.cast free : UInt64).toNat = free.toNat := by
      rw [Hiss.cast_u8_u64_eq]
      change (free.toBitVec.setWidth 64).toNat = free.toNat
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : free.toBitVec.toNat < 2 ^ 64)]
      rfl
    obtain ⟨hd_lt, hbit⟩ := ctzAux_first_bit free.toNat 8 0 hpos hlt8
    simp only [Nat.sub_zero] at hd_lt hbit
    have hslot_nat : (Gen.JitRegcache.rc_ctz_slot free).toInt.toNat = Hiss.ctzAux free.toNat 8 0 := by
      unfold Gen.JitRegcache.rc_ctz_slot Hiss.ctz
      simp only [Id.run, pure, hcast_nat, hctz_eq]
      have hval : (Int64.ofNat (Hiss.ctzAux free.toNat 8 0)).toInt =
          (Hiss.ctzAux free.toNat 8 0 : Int) := Hiss.int64_toInt_ofNat_lt (by omega)
      have hand : (Int64.ofNat (Hiss.ctzAux free.toNat 8 0) &&& 7).toInt =
          (Hiss.ctzAux free.toNat 8 0 : Int) := by
        change ((Int64.ofNat (Hiss.ctzAux free.toNat 8 0)).toBitVec &&& 7#64).toInt = _
        have hbv : (Int64.ofNat (Hiss.ctzAux free.toNat 8 0)).toBitVec.toNat =
            Hiss.ctzAux free.toNat 8 0 := by
          change Hiss.ctzAux free.toNat 8 0 % 2 ^ 64 = _
          exact Nat.mod_eq_of_lt (by omega)
        have h7 : ((Int64.ofNat (Hiss.ctzAux free.toNat 8 0)).toBitVec &&& 7#64).toNat =
            Hiss.ctzAux free.toNat 8 0 := by
          rw [BitVec.toNat_and, hbv]
          change Hiss.ctzAux free.toNat 8 0 &&& 7 = _
          rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_eq_of_lt hd_lt
        rw [BitVec.toInt_eq_toNat_bmod, h7]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [hand]; omega
    rw [hslot_nat]; exact hbit

theorem rc_pick_slot_no_cand (valid pinned prot_mask slot_mask : UInt8) (ages : Array UInt32)
    (hfree : (~~~((valid ||| pinned) ||| prot_mask)) &&& slot_mask = 0)
    (hcand : (~~~prot_mask) &&& slot_mask = 0) :
    Gen.JitRegcache.rc_pick_slot valid pinned prot_mask slot_mask ages = .ok 0 := by
  unfold Gen.JitRegcache.rc_pick_slot
  have h1 : (((~~~((valid ||| pinned) ||| prot_mask)) &&& slot_mask) != 0) = false := by
    simp [hfree]
  have h2 : (((~~~prot_mask) &&& slot_mask) != 0) = false := by
    simp [hcand]
  have h3 : ((~~~(pinned ||| prot_mask)) &&& slot_mask) = 0 := by
    have : ∀ a b c : BitVec 8, (~~~b &&& c) = 0#8 → (~~~(a ||| b) &&& c) = 0#8 := by bv_decide
    exact UInt8.eq_of_toBitVec_eq (this pinned.toBitVec prot_mask.toBitVec slot_mask.toBitVec
      (congrArg UInt8.toBitVec hcand))
  simp [h1, h2, h3, pure, Except.pure]

theorem x64_align_nops_three (c : Array UInt8) :
    Gen.JitX64.x64_align_nops c 3 = c :=
  x64_align_nops_non_pow2 c 3 (by decide)

end GoslingProofs.JitMetaProps
