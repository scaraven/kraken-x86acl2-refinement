import KrakenRefinement.Model.Forms.Vex.Move
import KrakenRefinement.Model.Forms.Unary2.Mul
import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.MovImm

/-!
# C-4 `mulx` with a register source, model side

`VEX.LZ.F2.0F38.W1 F6 /r` (64 bits) and `.W0` (32 bits), mod = 11: `x86_mulx`
(`Out/Multiply.lean:307-349`) multiplies `rdx` (at the operand size) by the `rm` register
(unsigned), writes the low half to the register in VEX.vvvv and then the high half to ModRM.reg
(`write_rgfi_size`, which zero-extends at operand size 4), and writes no flag.

* `chk_exc_type13_run`: the exception check for TYPE-13 (`mulx`) checks only the feature flags;
* `dispatch_mulx`: `vex_0f38_execute` on `F6` with VEX.L = 0 and pp = 3 (`F2`), either W;
* `mulx64_run`, `mulx32_run`: the handler.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Unary2

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

/-- The TYPE-13 exception check passes: it reads only the feature flags (the constant 1). -/
theorem chk_exc_type13_run (σ : XState) (ff : List String) (pf : BitVec 52)
    (rex op modrm sib : BitVec 8) :
    (chk_exc_fn ":LEGACY" ":TYPE-13" ff .Mode_64bit pf rex op modrm sib).run σ = .ok () σ := by
  have h1 : (":LEGACY" == ":VEX") = false := by decide
  have hff : feature_flags_fn ff = 1 := by
    induction ff with
    | nil => rfl
    | cons x xs ih => simp [feature_flags_fn, feature_flag_fn, ih]
  simp only [chk_exc_fn, h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hff]
  simp +decide

/-- `vex_0f38_execute` on `F6` with VEX.L = 0 and pp = 3: the TYPE-13 check, then `x86_mulx`. -/
theorem dispatch_mulx (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    (hl : d.l = 0#1) (hpp : d.pp = 3#2) :
    vex_0f38_execute pm sr tr pf rex vp 0xF6#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-13" [":BMI2"] pm pf rex 0xF6#8 modrm sib
          x86_mulx pm sr tr pf rex vp 0xF6#8 modrm sib) := by
  rcases l_cases d.w with hw | hw <;>
  simp +decide only [vex_0f38_execute, ext_vex_0f38_execute, Bool.false_eq_true, ↓reduceIte,
    hd.pp, hd.l, hd.w, hpp, hl, hw, pure_bind]

/-- The handler at mod = 11, 64 bits (VEX.W = 1): `vvvv := rdx * rm` (low half), then
`reg := ` the high half. -/
theorem mulx64_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 1#1)
    {rex modrm sib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2) {x b : BitVec 64}
    (hrdx : gprGet? σ.regs .rdx = some x)
    (hsrc : gprGet? σ.regs
      (regOfIdx (reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2)) = some b) :
    (x86_mulx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp
        0xF6#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet (gprSet σ.regs (regOfIdx (vex_vvvv_reg_index .Mode_64bit d.vvvv)) (x * b))
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (mulHi64 x b)).insert .rip (pc + BitVec.ofNat 64 L) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [x86_mulx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode, hd.w, hw,
    rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq, hmod]
  simp +decide only [↓reduceIte, run_pure,
    operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend b 512) 64 = b := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size8_run, regOfIdx_rdx, hrdx, e3, hd.vvvv, run_pure,
    show Int.toNat 8 = 8 from rfl, mul_spec_8_eq]
  rw [write_rgfi_size8_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size8_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  exact write_iptr_run (σ := { σ with regs := gprSet (gprSet σ.regs _ _) _ _ }) hcL (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- The handler at mod = 11, 32 bits (VEX.W = 0): `vvvv := edx * r32` (low half), then
`reg := ` the high half, both zero-extended. -/
theorem mulx32_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 0#1)
    {rex modrm sib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2) {x b : BitVec 64}
    (hrdx : gprGet? σ.regs .rdx = some x)
    (hsrc : gprGet? σ.regs
      (regOfIdx (reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2)) = some b) :
    (x86_mulx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp
        0xF6#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet (gprSet σ.regs (regOfIdx (vex_vvvv_reg_index .Mode_64bit d.vvvv))
            ((x.setWidth 32 * b.setWidth 32).setWidth 64))
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          ((mulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64)).insert .rip (pc +
          BitVec.ofNat 64 L) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [x86_mulx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode, hd.w, hw,
    rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq, hmod]
  simp +decide only [↓reduceIte, run_pure,
    operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512) 64 =
      (b.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size4_run, regOfIdx_rdx, hrdx, e3, hd.vvvv, run_pure,
    show Int.toNat 4 = 4 from rfl, mul_spec_4_eq, setWidth_32_64_32]
  rw [write_rgfi_size4_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size4_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [setWidth_64_32_64, setWidth_64_32_64]
  exact write_iptr_run (σ := { σ with regs := gprSet (gprSet σ.regs _ _) _ _ }) hcL (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model.Vex
