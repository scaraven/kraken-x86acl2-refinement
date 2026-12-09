import KrakenRefinement.Model.Forms.ExtMisc.Movsx
import KrakenRefinement.Model.Forms.Addr32.Movzx

/-!
# Stage S7 (address size 32), model side: `movsx r, m8/m16` (`67 [REX] 0F BE/BF /r`)

`movsx67_exec_run`: `movsx_exec_run` (`Model/Forms/ExtMisc/Movsx.lean`) after the decode with
`adr = 67`, the operand read at `p4 = true` (`operand_mem67_run` gives it from the effective
address at `p4 = true`). The same proof with the address-size prefix and `p4` changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.ExtMisc
open KrakenRefinement.Model.Addr32

namespace KrakenRefinement.Model.AddrAny

variable [SailChoice]

/-- `movsx_exec_run` at address size 32 (`67`). -/
theorem movsx67_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat) (hn : n ≤ 4)
    (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0x67#8) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8} {W : Bool}
    (hw : logbitp_bits 3 rex = W)
    (op : BitVec 8) (hop : op = 0xBE#8 ∨ op = 0xBF#8) (rms : Nat)
    (hrms : (if (op == 0xBE#8) = true then (1 : Int) else 2).toNat = rms)
    {v : BitVec 512} {a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ) :
    (x86_movsx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (sxVal rms W v)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [x86_movsx, run_bind, select_segment_register_pf67 hseg hadr, hadr, BitVec.reduceBEq,
    hrms, hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte]
  have hlog := h.log_register_writes
  have hip : ∀ σ' : XState, σ'.regs.get? .log_register_writes = some false →
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + n)).setWidth 48)).run σ' =
        .ok () { σ' with regs := σ'.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)) } :=
    fun σ' hl => write_iptr_run hcn hl
  have hlog' : ∀ q x, (gprSet σ.regs q x).get? .log_register_writes = some false := fun q x => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  rcases hop with rfl | rfl <;> cases W <;> subst hrms
  · simp only [select_operand_size_norexw hw hopr, run_bind, BitVec.reduceBEq, ↓reduceIte,
      signed_bitslice_run (n := 8) (m := 24) (by decide) (by decide) _ (ash_left_int 4 3) rfl,
      run_pure, write_rgfi_size4_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    congr 4
    dsimp only
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sxVal, sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]
  · simp only [select_operand_size_rexw hw, run_bind, BitVec.reduceBEq, ↓reduceIte,
      signed_bitslice_run (n := 8) (m := 56) (by decide) (by decide) _ (ash_left_int 8 3) rfl,
      run_pure, write_rgfi_size8_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    congr 4
    dsimp only
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sxVal, sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]
  · simp only [select_operand_size_norexw hw hopr, run_bind, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true,
      signed_bitslice_run (n := 16) (m := 16) (by decide) (by decide) _ (ash_left_int 4 3) rfl,
      run_pure, write_rgfi_size4_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    congr 4
    dsimp only
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sxVal, sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]
  · simp only [select_operand_size_rexw hw, run_bind, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true,
      signed_bitslice_run (n := 16) (m := 48) (by decide) (by decide) _ (ash_left_int 8 3) rfl,
      run_pure, write_rgfi_size8_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    congr 4
    dsimp only
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sxVal, sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]

end KrakenRefinement.Model.AddrAny
