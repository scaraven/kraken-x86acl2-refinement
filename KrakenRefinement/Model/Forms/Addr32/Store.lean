import KrakenRefinement.Model.Lib.Addr32
import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Lib.MovStore32

/-!
# Address size 32, model side: `mov m, r` (`67 [66] [REX] 88/89 /r`)

`x86_mov_op_en_mr` with a memory operand, after the decode with `adr = 67`, with the
effective-address run at `p4 = true` as a hypothesis (`effaddr_p4_run`). The source register's low
`n` bytes are written at `ea` (`wrN n`):

* `mov67_store8_exec_run` (`88 /r`), `mov67_store16_exec_run` (`66 89 /r`),
  `mov67_store32_exec_run` (`89 /r`), `mov67_store64_exec_run` (`REX.W 89 /r`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Addr32

variable [SailChoice]

theorem mov67_store8_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) {rex modrm sib : BitVec 8}
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : Canonical ea) {v : BitVec 64}
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_reg modrm) rex 2#2).toNat < 4)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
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
  have ev : (Sail.BitVec.zeroExtend ((v.setWidth 8).setWidth 64) 128).setWidth 8 =
      v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size, run_pure, show ((1 : Int)).toNat = 1 from rfl,
    AluImm.rgfi_size1_low_run _ _ σ hi, hsrc, hm3, hadr,
    hea, select_segment_register_pf67 hseg hadr, Bool.and_false]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size1_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wrN 1 σ.mem ea (v.setWidth 8) }) hcn
    h.log_register_writes]

theorem mov67_store16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 1, Canonical (ea + BitVec.ofNat 64 k)) {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x89#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 2 σ.mem ea (v.setWidth 16) } := by
  rw [dispatch_89]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.zeroExtend ((v.setWidth 16).setWidth 64) 128).setWidth 16 =
      v.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size, in_64bit_mode, hw, hopr, Bool.false_and,
    Bool.not_false, Bool.and_self, run_pure, show ((2 : Int)).toNat = 2 from rfl,
    rgfi_size2_run, hsrc, hm3, hadr,
    hea, select_segment_register_pf67 hseg hadr, Bool.and_false]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size2_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wrN 2 σ.mem ea (v.setWidth 16) }) hcn
    h.log_register_writes]

theorem mov67_store32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 3, Canonical (ea + BitVec.ofNat 64 k)) {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x89#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 4 σ.mem ea (v.setWidth 32) } := by
  rw [dispatch_89]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.zeroExtend ((v.setWidth 32).setWidth 64) 128).setWidth 32 =
      v.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size_norexw hw hopr, Bool.and_false,
    show ((4 : Int)).toNat = 4 from rfl, rgfi_size4_run, hsrc, hm3, hadr, hea,
    select_segment_register_pf67 hseg hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size4_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wr32 σ.mem ea (v.setWidth 32) }) hcn
    h.log_register_writes]
  rfl

theorem mov67_store64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x89#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 8 σ.mem ea v } := by
  rw [dispatch_89]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.zeroExtend v 128).setWidth 64 = v := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size_rexw hw, Bool.and_false,
    show ((8 : Int)).toNat = 8 from rfl, rgfi_size8_run, hsrc, hm3, hadr, hea,
    select_segment_register_pf67 hseg hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size8_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wr64 σ.mem ea v }) hcn h.log_register_writes]
  rfl

end KrakenRefinement.Model.Addr32
