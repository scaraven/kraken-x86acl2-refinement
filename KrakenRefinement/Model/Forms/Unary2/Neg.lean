import KrakenRefinement.Model.Forms.AluImm.Unary
import KrakenRefinement.Model.Forms.AluImm.AluSpec32
import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.MovImm

/-!
# Stage E2 (`Unary2`), model side: `neg r64`, `neg r32` (`[REX] F7 /3`, mod = 11)

* `grp3_neg`: group 3 with ModRM `reg` = 3 is `x86_not_neg_f6_f7`;
* `negFlags`, `negFlags32`: the sub flags of `0 - a`, then CF := `a ≠ 0`
  (`x86_not_neg_f6_f7`, `Out/ArithAndLogic.lean:330-379`);
* `neg64_exec_run`, `neg32_exec_run`: the handler after decode (`L` bytes up to and including the
  ModRM byte, any prefix count `pn`), at operand size 8 (REX.W) and 4 (no REX.W). The 32-bit
  write zero-extends.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Unary2

variable [SailChoice]

theorem grp3_neg (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 3#3) :
    grp3Chain pm sr tr pf rex op modrm sib = x86_not_neg_f6_f7 pm sr tr pf rex op modrm sib := by
  simp [grp3Chain, hreg, hlck]

/-- The flags after `neg r64`: the sub flags of `0 - a`, CF := `a ≠ 0`. -/
def negFlags (a : BitVec 64) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_cf (subFlags 0#64 a f) (if a = 0 then 0#1 else 1#1)

/-- The flags after `neg r32`: the 32-bit sub flags of `0 - a`, CF := `a ≠ 0`. -/
def negFlags32 (a : BitVec 32) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_cf (subFlags32 0#32 a f) (if a = 0 then 0#1 else 1#1)

omit [SailChoice] in
/-- The model's CF test `0#512 == zeroExtend x 512`, for a 64-bit value. -/
theorem zero512_beq (x : BitVec 64) :
    (if (0#512 == Sail.BitVec.zeroExtend x 512) = true then 0#1 else 1#1) =
      (if x = 0 then 0#1 else 1#1) := by
  by_cases hx : x = 0
  · subst hx; simp [Sail.BitVec.zeroExtend]
  · have : (0#512 == Sail.BitVec.zeroExtend x 512) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hz; apply hx
      have := congrArg (BitVec.setWidth 64) hz
      simpa [Sail.BitVec.zeroExtend] using this.symm
    simp only [this, Bool.false_eq_true, ↓reduceIte, hx]

omit [SailChoice] in
theorem setWidth32_64_eq_zero (a : BitVec 32) : (a.setWidth 64 = 0) ↔ a = 0 := by
  constructor
  · intro h
    have := congrArg (BitVec.setWidth 32) h
    simpa using this
  · rintro rfl; rfl

/-- `neg r64` after decode: `r := 0 - r`, the `neg` flags. -/
theorem neg64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8} (pn : BitVec 4)
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 3#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xF7#8 pn) rex 0xF7#8 modrm 0#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          (0#64 - a)).insert .rflags (rflagsMerge f (negFlags a f))).insert .rip
          (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_F7_raw, grp3_neg _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_not_neg_f6_f7, run_bind, show (0x00#8 == (0x01#8 &&& 0xF7#8)) = false from rfl,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hreg,
    BitVec.reduceBEq, eq_bits_nat, show Int.toNat 8 = 8 from rfl, gpr_arith_logic_spec,
    gpr_arith_logic_spec_8]
  have e4 : (BitVec.toNatInt (3#3) == ((3 : Nat) : Int)) = true := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e4, ↓reduceIte, e3, gpr_sub_spec_8_run, zero512_beq]
  rw [show _update_rflagsbits_cf (subFlags (0#64) a f) (if a = 0 then 0#1 else 1#1) =
    negFlags a f from rfl]
  rw [write_user_rflags_run _ hf]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (0#64 - a) 128) 64 = 0#64 - a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog' : (σ.regs.insert .rflags (rflagsMerge f (negFlags a f))).get?
      .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  simp only [e5]
  generalize hRR : σ.regs.insert .rflags (rflagsMerge f (negFlags a f)) = RR at hlog' ⊢
  rw [write_rgfi_size8_run (σ := { σ with regs := RR }) _ _ _ hlog']
  dsimp only
  rw [write_iptr_run (hc L (by omega))
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog')]
  subst hRR
  rw [gprSet_insert_rflags]

/-- `neg r32` after decode: `r := zeroExtend (0 - r[31:0])`, the 32-bit `neg` flags. -/
theorem neg32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8} (pn : BitVec 4)
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 3#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xF7#8 pn) rex 0xF7#8 modrm 0#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          ((0#32 - a.setWidth 32).setWidth 64)).insert .rflags
            (rflagsMerge f (negFlags32 (a.setWidth 32) f))).insert .rip
          (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_F7_raw, grp3_neg _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_not_neg_f6_f7, run_bind, show (0x00#8 == (0x01#8 &&& 0xF7#8)) = false from rfl,
    select_operand_size_norexw hw (pfOf_opr _ _), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hreg,
    BitVec.reduceBEq, eq_bits_nat, show Int.toNat 4 = 4 from rfl]
  have e4 : (BitVec.toNatInt (3#3) == ((3 : Nat) : Int)) = true := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have ecf : (if (0#512 == Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) = true
      then 0#1 else 1#1) = (if a.setWidth 32 = 0 then 0#1 else 1#1) := by
    rw [zero512_beq]
    simp only [setWidth32_64_eq_zero]
  simp only [e4, ↓reduceIte, e3, gpr_sub_spec_size4_run 4 (.inl rfl), ecf]
  have e6 : (0#64 : BitVec 64).setWidth 32 = 0#32 := rfl
  have e7 : ((a.setWidth 32).setWidth 64).setWidth 32 = a.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e6, e7, show _update_rflagsbits_cf (subFlags32 0#32 (a.setWidth 32) f)
    (if a.setWidth 32 = 0 then 0#1 else 1#1) = negFlags32 (a.setWidth 32) f from rfl]
  rw [write_user_rflags_run _ hf]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((0#32 - a.setWidth 32).setWidth 64) 128)
      64 = (0#32 - a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog' : (σ.regs.insert .rflags (rflagsMerge f (negFlags32 (a.setWidth 32) f))).get?
      .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  simp only [e5]
  generalize hRR : σ.regs.insert .rflags (rflagsMerge f (negFlags32 (a.setWidth 32) f)) = RR
    at hlog' ⊢
  rw [write_rgfi_size4_run (σ := { σ with regs := RR }) _ _ _ hlog']
  dsimp only
  have e8 : ((0#32 - a.setWidth 32).setWidth 64).setWidth 32 = 0#32 - a.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e8, write_iptr_run (hc L (by omega))
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog')]
  subst hRR
  rw [gprSet_insert_rflags]

end KrakenRefinement.Model.Unary2
