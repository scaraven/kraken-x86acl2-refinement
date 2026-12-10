import KrakenRefinement.Model.Forms.Vex.Mulx
import KrakenRefinement.Model.Forms.Shift2.Spec64
import KrakenRefinement.Model.Forms.Shift2.Spec32
import KrakenRefinement.Model.Forms.AluImm.ShiftSpec32

/-!
# Stage S1: `shlx`, `sarx`, `shrx` with a register source, model side

`VEX.LZ.{66,F3,F2}.0F38.W1 F7 /r` (64 bits) and `.W0` (32 bits), mod = 11:
`x86_sarx_shlx_shrx` (`Out/RotateAndShift.lean:278-341`) reads the source from ModRM.rm and the
count from the register in VEX.vvvv (both at the operand size), masks the count to 6 or 5 bits,
shifts by VEX.pp (1: `shlx`, 2: `sarx`, 3: `shrx`), writes ModRM.reg (`write_rgfi_size`, which
zero-extends at operand size 4) and writes no flag.

* `dispatch_shx`: `vex_0f38_execute` on `F7` with VEX.L = 0 and pp ∈ {1, 2, 3}, either W;
* `shx64_run`, `shx32_run`: the handler, the result as `shxRes`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Unary2
open KrakenRefinement.Model.Shift2 KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Vex

/-- The shift of VEX.pp = `p`: 1 `shlx`, 2 `sarx`, otherwise (3) `shrx`. -/
def shxRes {w : Nat} (p : Nat) (a : BitVec w) (n : Nat) : BitVec w :=
  match p with
  | 1 => a <<< n
  | 2 => a.sshiftRight n
  | _ => a >>> n

variable [SailChoice]

/-- `vex_0f38_execute` on `F7` with VEX.L = 0 and pp ∈ {1, 2, 3}: the TYPE-13 check, then
`x86_sarx_shlx_shrx`. -/
theorem dispatch_shx (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    (hl : d.l = 0#1) (hpp : d.pp = 1#2 ∨ d.pp = 2#2 ∨ d.pp = 3#2) :
    vex_0f38_execute pm sr tr pf rex vp 0xF7#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-13" [":BMI2"] pm pf rex 0xF7#8 modrm sib
          x86_sarx_shlx_shrx pm sr tr pf rex vp 0xF7#8 modrm sib) := by
  rcases l_cases d.w with hw | hw <;> rcases hpp with hpp | hpp | hpp <;>
  simp +decide only [vex_0f38_execute, ext_vex_0f38_execute, Bool.false_eq_true, ↓reduceIte,
    hd.pp, hd.l, hd.w, hpp, hl, hw, pure_bind]


/-- The handler at mod = 11, 64 bits (VEX.W = 1): `reg := shxRes p rm (vvvv mod 64)`. -/
theorem shx64_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 1#1) {p : Nat}
    (hp : p = 1 ∨ p = 2 ∨ p = 3) (hpp : d.pp = BitVec.ofNat 2 p)
    {rex modrm sib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2) {a c : BitVec 64}
    (hsrc : gprGet? σ.regs
      (regOfIdx (reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2)) = some a)
    (hcnt : gprGet? σ.regs (regOfIdx (vex_vvvv_reg_index .Mode_64bit d.vvvv)) = some c) :
    (x86_sarx_shlx_shrx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf
        rex vp 0xF7#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (shxRes p a (c.toNat % 64))).insert .rip (pc + BitVec.ofNat 64 L) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [x86_sarx_shlx_shrx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode,
    hd.w, hw, rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq, hmod]
  simp +decide only [↓reduceIte, run_pure,
    operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e4 : (Sail.BitVec.truncate (c &&& bits_of_int 63 64) 6).toNat = c.toNat % 64 := by
    simp [Sail.BitVec.truncate, bits_of_int_eq]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [Nat.add_zero, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size8_run, hcnt, e3, hd.vvvv, hd.pp, hpp, run_pure]
  rw [← e4]
  generalize Sail.BitVec.truncate (c &&& bits_of_int 63 64) 6 = k
  rcases hp with rfl | rfl | rfl <;>
  simp +decide only [↓reduceIte, run_pure, run_bind, shlx_spec,
    shlx_spec_64, shrx_spec, shrx_spec_64, sarx_spec, sarx_spec_64, show Int.toNat 8 = 8 from rfl]
  all_goals
    try rw [sar_res64]
    simp only [shl_res, shr_res, bits_toNatInt, shxRes, write_rgfi_size8_run _ _ _ hlog]
    exact write_iptr_run (σ := { σ with regs := gprSet σ.regs _ _ }) hcL (by
      rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)


/-- The handler at mod = 11, 32 bits (VEX.W = 0): `reg := shxRes p r/m32 (vvvv mod 32)`,
zero-extended. -/
theorem shx32_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 0#1) {p : Nat}
    (hp : p = 1 ∨ p = 2 ∨ p = 3) (hpp : d.pp = BitVec.ofNat 2 p)
    {rex modrm sib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2) {a c : BitVec 64}
    (hsrc : gprGet? σ.regs
      (regOfIdx (reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2)) = some a)
    (hcnt : gprGet? σ.regs (regOfIdx (vex_vvvv_reg_index .Mode_64bit d.vvvv)) = some c) :
    (x86_sarx_shlx_shrx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf
        rex vp 0xF7#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (BitVec.setWidth 64 (shxRes p (a.setWidth 32) (c.toNat % 32)))).insert .rip (pc +
            BitVec.ofNat 64 L) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [x86_sarx_shlx_shrx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode,
    hd.w, hw, rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq, hmod]
  simp +decide only [↓reduceIte, run_pure,
    operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e4 : (Sail.BitVec.truncate (((c.setWidth 32).setWidth 64) &&& bits_of_int 31 64) 6).toNat =
      c.toNat % 32 := by
    simp [Sail.BitVec.truncate, bits_of_int_eq]
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [Nat.add_zero, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size4_run, hcnt, e3, hd.vvvv, hd.pp, hpp, run_pure]
  have ez : ∀ x : BitVec 32,
      BitVec.setWidth 64 (BitVec.setWidth 32 (Sail.BitVec.zeroExtend x 64)) = x.setWidth 64 := by
    intro x; apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  rw [← e4]
  generalize Sail.BitVec.truncate (((c.setWidth 32).setWidth 64) &&& bits_of_int 31 64) 6 = k
  rcases hp with rfl | rfl | rfl <;>
  simp +decide only [↓reduceIte, run_pure, run_bind, shlx_spec,
    shlx_spec_32, shrx_spec, shrx_spec_32, sarx_spec, sarx_spec_32, show Int.toNat 4 = 4 from rfl,
    trunc_setWidth32]
  all_goals
    try rw [sar_res32]
    simp only [shl_res32, shr_res32, bits_toNatInt32, shxRes, write_rgfi_size4_run _ _ _ hlog,
      ez]
    exact write_iptr_run (σ := { σ with regs := gprSet σ.regs _ _ }) hcL (by
      rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model.Vex
