import KrakenRefinement.Model.Lib.MovLoad32

/-!
# Batch B1 (`AluReg`), model side: `mov` between two registers (mod = 11)

The handlers `x86_mov_op_en_mr` (`89 /r`, the source in ModRM `reg`) and `x86_mov_op_en_rm`
(`8B /r`, the destination in ModRM `reg`) with a register operand, after decode (`L` bytes up to
and including the ModRM byte, any prefix count `pn`), at operand size 8 (REX.W) and 4 (no REX.W,
the write zero-extends the low 32 bits).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.AluReg

variable [SailChoice]

/-- `REX.W 89 /r`, mod = 11, after decode: `rm := reg`. -/
theorem mov_mr_rr8_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8}
    (pn : BitVec 4) (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x89#8 pn) rex 0x89#8 modrm 0#8).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          v).insert .rip (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_89]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size_rexw hw, rgfi_size8_run, hsrc, hmod,
    select_segment_register_pfOf, run_pure, Bool.and_false]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e4 : Int.toNat 8 = 8 := rfl
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend v 128) 64 = v := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) (by simpa using hcL), Nat.add_zero,
    check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte, run_bind,
    x86_operand_to_reg_mem, BitVec.reduceBEq, e4, show ((8 : Nat) : Int) = 8 from rfl, ev,
    write_rgfi_size8_run _ _ _ hlog]
  exact write_iptr_run hcL
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- `89 /r` without REX.W (operand size 4), mod = 11, after decode: `rm := reg` zero-extended
from 32 bits. -/
theorem mov_mr_rr4_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8}
    (pn : BitVec 4) (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x89#8 pn) rex 0x89#8 modrm 0#8).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          ((v.setWidth 32).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_89]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size_norexw hw (pfOf_opr _ pn), rgfi_size4_run, hsrc, hmod,
    select_segment_register_pfOf, run_pure, Bool.and_false]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e4 : Int.toNat 4 = 4 := rfl
  have ev : ((Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((v.setWidth 32).setWidth 64) 128)
      64).setWidth 32).setWidth 64 = (v.setWidth 32).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) (by simpa using hcL), Nat.add_zero,
    check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte, run_bind,
    x86_operand_to_reg_mem, BitVec.reduceBEq, e4, show ((4 : Nat) : Int) = 4 from rfl,
    write_rgfi_size4_run _ _ _ hlog, ev]
  exact write_iptr_run hcL
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- After a GPR write, the fault and ms checks of `x86_mov_op_en_rm` pass and the rip write
lands on the written register file. -/
theorem fault_ms_iptr_run {σ : XState} (h : UserMode64 σ) (d : Reg64) (v : BitVec 64)
    {x : BitVec 64} (hx : Canonical x) :
    (do
        if ((← fault ()) || (← ms ())) = true then pure ()
        else write_iptr .Mode_64bit (x.setWidth 48) : SailM Unit).run
      { σ with regs := gprSet σ.regs d v } =
      .ok () { σ with regs := (gprSet σ.regs d v).insert .rip x } := by
  have nt : ∀ q, gpr q ≠ .fault_reg ∧ gpr q ≠ .ms_reg ∧ gpr q ≠ .log_register_writes := by
    intro q; cases q <;> decide
  simp only [fault, ms, run_bind, readReg_run (σ := { σ with regs := gprSet σ.regs d v })
      (show (gprSet σ.regs d v).get? .fault_reg = some false by
        rw [get?_gprSet_of_not_gpr _ _ _ (fun q => (nt q).1)]; exact h.fault_reg),
    readReg_run (σ := { σ with regs := gprSet σ.regs d v })
      (show (gprSet σ.regs d v).get? .ms_reg = some false by
        rw [get?_gprSet_of_not_gpr _ _ _ (fun q => (nt q).2.1)]; exact h.ms_reg),
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact write_iptr_run hx
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => (nt q).2.2)]; exact h.log_register_writes)

/-- `REX.W 8B /r`, mod = 11, after decode: `reg := rm`. -/
theorem mov_rm_rr8_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8}
    (pn : BitVec 4) (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x8B#8 pn) rex 0x8B#8 modrm 0#8).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          v).insert .rip (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_8B]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_rm, select_operand_size_rexw hw, select_segment_register_pfOf, hmod,
    operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend v 512) 64 = v := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) (by simpa using hcL), Nat.add_zero,
    check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte, run_bind,
    ev, write_rgfi_size8_run _ _ _ hlog]
  simpa only [run_bind] using fault_ms_iptr_run h _ _ hcL

/-- `8B /r` without REX.W (operand size 4), mod = 11, after decode: `reg := rm` zero-extended
from 32 bits. -/
theorem mov_rm_rr4_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8}
    (pn : BitVec 4) (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x8B#8 pn) rex 0x8B#8 modrm 0#8).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          ((v.setWidth 32).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_8B]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_rm, select_operand_size_norexw hw (pfOf_opr _ pn), select_segment_register_pfOf,
    hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have ev : ((Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((v.setWidth 32).setWidth 64) 512)
      64).setWidth 32).setWidth 64 = (v.setWidth 32).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) (by simpa using hcL), Nat.add_zero,
    check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte, run_bind,
    write_rgfi_size4_run _ _ _ hlog, ev]
  simpa only [run_bind] using fault_ms_iptr_run h _ _ hcL

end KrakenRefinement.Model.AluReg
