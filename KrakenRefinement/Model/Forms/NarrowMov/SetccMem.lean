import KrakenRefinement.Model.Lib.Setcc
import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# Stage T3, model side: `setcc m8`

`setcc_mem_exec_run`: `[REX] 0F 90+cc /0` with a memory operand (mod ≠ 11) at address size 64,
after the two-byte decode. The handler computes the effective address `ea` and stores one byte,
1 when the condition holds and 0 otherwise. No register other than `rip` and no flag is written.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.NarrowMov

variable [SailChoice]

theorem setcc_mem_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) {mp rex op modrm sib : BitVec 8}
    (ho1 : 0x90 ≤ op.toNat) (ho2 : op.toNat ≤ 0x9F)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : Canonical ea) {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf mp rex op modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 1 σ.mem ea (if ccHolds (op.setWidth 4) fl then 1#8 else 0#8) } := by
  rw [dispatch_setcc _ _ _ _ _ _ _ _ _ ho1 ho2]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, x86_setcc, hm3,
    hadr, hea, select_segment_register_pf hseg hadr, en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, run_pure,
    setcc_cond_run op ho1 ho2 hf, x86_operand_to_reg_mem, alignment_checking_enabled_p_run h,
    Bool.and_false, zeroExtend128_256, wme_size1_run h hrip hcea _ (seg_ok _)]
  cases ccHolds (op.setWidth 4) fl <;>
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact write_iptr_run hcn h.log_register_writes

end KrakenRefinement.Model.NarrowMov
