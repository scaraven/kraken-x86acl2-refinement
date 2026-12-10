import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Forms.Rot816.Grp2

/-!
# Stage T3, model side: `lea r16, m`

`lea16_exec_run`: `66 [REX] 8D /r` with a memory operand (mod ≠ 11) at address size 64, after
decode. The handler computes the effective address `ea`, masks it to the operand size 2 and
writes it into the `reg` register at size 2 (`hwr`; the write keeps bits 63:16). No memory is
read and no flag is written.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Model.NarrowMov

/-- The value `lea` writes at operand size 2 agrees with `ea` in its low 16 bits. -/
theorem lea16_mask (ea : BitVec 64) :
    (sail_mask 64 (trunc_signed (Int.toNat 2) ea)).setWidth 16 = ea.setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [sail_mask, trunc_signed, sail_mask_signed, Sail.BitVec.truncate, Sail.BitVec.zeroExtend,
    Sail.BitVec.length]

variable [SailChoice]

theorem lea16_exec_run {σ : XState} {pc : BitVec 64}
    (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int 2 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      (sail_mask 64 (trunc_signed (Int.toNat 2) ea)) rex).run σ = .ok () { σ with regs := R })
    (hlog : R.get? .log_register_writes = some false) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x8D#8 modrm sib).run σ = .ok ()
      { σ with regs := R.insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  rw [dispatch_8D_raw]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [run_bind, hm3, hlck, BitVec.reduceBEq, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, x86_lea, select_operand_size_66 hw hopr,
    check_range_run 2 8 2 (by decide) (by decide), hadr, hea]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) (by omega) hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, hwr]
  exact write_iptr_run hcn hlog

end KrakenRefinement.Model.NarrowMov
