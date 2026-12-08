import KrakenRefinement.Model.Lib.Addr32
import KrakenRefinement.Model.Lib.MovLoad32
import KrakenRefinement.Model.Forms.MovLoad

/-!
# Address size 32, model side: `mov r, m` (`67 [REX] 8B /r`)

`x86_mov_op_en_rm` with a memory operand, after the decode with `adr = 67`, with the
effective-address run at `p4 = true` as a hypothesis (`effaddr_p4_run`):

* `mov67_load64_exec_run` (REX.W, operand size 8): the 8 bytes at `ea` to the `reg` register;
* `mov67_load32_exec_run` (no REX.W, no `66`, operand size 4): the 4 bytes at `ea`, zero-extended.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.Addr32

variable [SailChoice]

theorem mov67_load64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x8B#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (rbAcc 8 f 8)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  rw [dispatch_8B]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_rm]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [select_operand_size_rexw hw, select_segment_register_pf67 hseg hadr, hadr,
    BitVec.reduceBEq]
  generalize hs : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg : (seg == 4 || seg == 5) = false := by subst hs; split <;> rfl
  have hlog := h.log_register_writes
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    show ((8 : Int)).toNat = 8 from rfl, hea, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, rme_size8_run h hrip hcea f hmem seg hseg]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : Sail.BitVec.truncate
      (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 8 f 8) 256) 512) 64
      = rbAcc 8 f 8 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  generalize hR : gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
      (rbAcc 8 f 8) = R
  have hRo : ∀ k, (∀ q, gpr q ≠ k) → R.get? k = σ.regs.get? k := by
    intro k hk; rw [← hR]; exact get?_gprSet_of_not_gpr _ _ _ hk
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, ev, write_rgfi_size8_run _ _ _ hlog, hR]
  have nt : ∀ q, gpr q ≠ .fault_reg ∧ gpr q ≠ .ms_reg ∧ gpr q ≠ .log_register_writes := by
    intro q; cases q <;> decide
  simp only [fault, ms, readReg_run (σ := { σ with regs := R })
      (show R.get? .fault_reg = some false by rw [hRo _ (fun q => (nt q).1)]; exact h.fault_reg),
    readReg_run (σ := { σ with regs := R })
      (show R.get? .ms_reg = some false by rw [hRo _ (fun q => (nt q).2.1)]; exact h.ms_reg),
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact write_iptr_run hcn (by rw [hRo _ (fun q => (nt q).2.2)]; exact hlog)

theorem mov67_load32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 3, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 4, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x8B#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          ((rbAcc 4 f 4).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  rw [dispatch_8B]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_rm]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [select_operand_size_norexw hw hopr, select_segment_register_pf67 hseg hadr, hadr,
    BitVec.reduceBEq]
  generalize hs : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg : (seg == 4 || seg == 5) = false := by subst hs; split <;> rfl
  have hlog := h.log_register_writes
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    show ((4 : Int)).toNat = 4 from rfl, hea, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, rme_size4_run h hrip hcea f hmem seg hseg]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  generalize hR : gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
      ((rbAcc 4 f 4).setWidth 64) = R
  have ev : gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
      (((Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256)
        512) 64).setWidth 32).setWidth 64) = R := by
    rw [← hR]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hRo : ∀ k, (∀ q, gpr q ≠ k) → R.get? k = σ.regs.get? k := by
    intro k hk; rw [← hR]; exact get?_gprSet_of_not_gpr _ _ _ hk
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, write_rgfi_size4_run _ _ _ hlog, ev]
  have nt : ∀ q, gpr q ≠ .fault_reg ∧ gpr q ≠ .ms_reg ∧ gpr q ≠ .log_register_writes := by
    intro q; cases q <;> decide
  simp only [fault, ms, readReg_run (σ := { σ with regs := R })
      (show R.get? .fault_reg = some false by rw [hRo _ (fun q => (nt q).1)]; exact h.fault_reg),
    readReg_run (σ := { σ with regs := R })
      (show R.get? .ms_reg = some false by rw [hRo _ (fun q => (nt q).2.1)]; exact h.ms_reg),
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact write_iptr_run hcn (by rw [hRo _ (fun q => (nt q).2.2)]; exact hlog)

end KrakenRefinement.Model.Addr32
