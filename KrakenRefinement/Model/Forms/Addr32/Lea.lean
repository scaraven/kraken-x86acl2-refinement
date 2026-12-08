import KrakenRefinement.Model.Lib.Addr32
import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# Address size 32, model side: `lea` (`67 [REX] 8D /r`)

`x86_lea` takes the effective address at `p4 = (adr = 67)`, then masks it to the operand size.
After the decode with `adr = 67` (`Model/Lib/Addr32.lean`) and with the effective-address run at
`p4 = true` as a hypothesis (`effaddr_p4_run` gives it from any address-64 run):

* `lea67_64_exec_run`: REX.W, operand size 8: the address written to the `reg` register;
* `lea67_32_exec_run`: no REX.W, no `66`, operand size 4: the low 32 bits, zero-extended.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Addr32

variable [SailChoice]

theorem lea67_64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x8D#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) ea).insert
          .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  rw [dispatch_8D_raw]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [run_bind, hm3, hlck, BitVec.reduceBEq, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, x86_lea, select_operand_size_rexw hw,
    check_range_run 2 8 8 (by decide) (by decide), hadr, hea]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have em : ∀ x : BitVec 64, sail_mask 64 (trunc_signed (Int.toNat 8) x) = x := fun x => by
    simp [sail_mask, trunc_signed, sail_mask_signed, Sail.BitVec.truncate]
  have hlog := h.log_register_writes
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) (by omega) hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, em, write_rgfi_size8_run _ _ _ hlog]
  exact write_iptr_run hcn
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

theorem lea67_32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x8D#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          ((ea.setWidth 32).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  rw [dispatch_8D_raw]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [run_bind, hm3, hlck, BitVec.reduceBEq, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, x86_lea, select_operand_size_norexw hw hopr,
    check_range_run 2 8 4 (by decide) (by decide), hadr, hea]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have em : ((sail_mask 64 (trunc_signed (Int.toNat 4) ea)).setWidth 32).setWidth 64 =
      (ea.setWidth 32).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [sail_mask, trunc_signed, sail_mask_signed, Sail.BitVec.truncate, Sail.BitVec.zeroExtend,
      Sail.BitVec.length]
  have hlog := h.log_register_writes
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) (by omega) hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, write_rgfi_size4_run _ _ _ hlog, em]
  exact write_iptr_run hcn
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model.Addr32
