import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# Stage T3, model side: `mov byte [m], r8` with any byte register

`mov_store8r_exec_run`: `[REX] 88 /r` with a memory operand, the source read through `hrd` (the
operand-size-1 register read, which names ah..bh for `reg` 4..7 without REX). The byte stored at
`ea` is the low byte of the value read. S1's `mov_store8_exec_run` is the low-byte instance.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.NarrowMov

variable [SailChoice]

theorem mov_store8r_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) {rex modrm sib : BitVec 8}
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : Canonical ea) {v : BitVec 64}
    (hrd : (rgfi_size (bits_of_int 1 4) (reg_index (_get_modr_m_reg modrm) rex 2#2) rex).run σ =
      .ok v σ) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x88#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 1 σ.mem ea (v.setWidth 8) } := by
  rw [dispatch_88]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.zeroExtend v 128).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size, run_pure, show ((1 : Int)).toNat = 1 from rfl,
    hrd, hm3, hadr, hea, select_segment_register_pf hseg hadr, Bool.and_false]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size1_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wrN 1 σ.mem ea (v.setWidth 8) }) hcn
    h.log_register_writes]

end KrakenRefinement.Model.NarrowMov
