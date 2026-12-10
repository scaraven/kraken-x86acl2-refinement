import KrakenRefinement.Model.Forms.NarrowMem.Mem
import KrakenRefinement.Model.Forms.NarrowMem.Decode
import KrakenRefinement.Model.Forms.AluImm.Rr08
import KrakenRefinement.Model.Lib.MovImm64
import KrakenRefinement.Model.Lib.RipRel

/-!
# B4 `NarrowMem`, model side: the store handlers and `lea` at size 4

Each lemma starts after the decode (any prefix vector `pf` with no lock, address-size or segment
prefix; `temp_rip = pc + L`) and takes the effective-address run at `pc + L` as a hypothesis
(`hea`, from the operand lemmas of `Sim/Forms/NarrowMem/Operand.lean`), so one lemma serves the
forms with and without a SIB byte and every prefix string.

* `effaddr_imm_irrel`: the immediate-size argument of `x86_effective_addr` matters only for
  rip-relative operands (mod = 00, r/m = 101);
* `select_segment_register_pf`: `select_segment_register` for any such `pf`;
* `mov_store8_exec_run` (`88 /r`), `mov_store16_exec_run` (`66 89 /r`): `x86_mov_op_en_mr` with a
  memory operand at sizes 1 and 2;
* `dispatch_C6_raw`: the `C6` group (`mov r/m8, imm8` is `/0`), used by `MovMI.lean`;
* `lea32_exec_run` (`8D /r` at operand size 4): the address truncated to 32 bits, zero-extended.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.NarrowMem

variable [SailChoice]

theorem effaddr_imm_irrel (p4 : Bool) (tr : BitVec 48) (rex : BitVec 8) (rm : BitVec 3)
    (md : BitVec 2) (sib : BitVec 8) (k : BitVec 3) (h : md = 0#2 → rm ≠ 5#3) :
    x86_effective_addr .Mode_64bit p4 tr rex rm md sib k =
      x86_effective_addr .Mode_64bit p4 tr rex rm md sib 0#3 := by
  unfold x86_effective_addr x86_effective_addr_32_64
  by_cases h0 : md = 0#2
  · have h5 := h h0
    subst h0
    have : eq_bits_nat rm 5 = false := by
      simp [eq_bits_nat]; intro e; apply h5; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNatInt] at e ⊢; omega
    simp [this]
  · have : eq_bits_nat md 0 = false := by
      simp [eq_bits_nat]; intro e; apply h0; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNatInt] at e ⊢; omega
    simp [this]

theorem select_segment_register_pf {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (md : BitVec 2) (rm : BitVec 3) (sib : BitVec 8)
    (σ : XState) :
    (select_segment_register .Mode_64bit pf md rm sib).run σ =
      .ok (if ((md == 1#2 || md == 2#2) && rm == 5#3 ||
          (!md == 3#2 && (rm == 4#3 && _get_sib_base sib == 4#3) ||
            (md == 1#2 || md == 2#2) && (rm == 4#3 && _get_sib_base sib == 5#3))) = true
        then 2 else 3) σ := by
  simp only [select_segment_register, hseg, select_address_size, hadr, in_64bit_mode,
    eq_bits_nat]
  simp +decide only [↓reduceIte, run_bind, run_pure]
  split <;> rfl

omit [SailChoice] in
theorem seg_ok (c : Bool) :
    ((if c = true then 2 else 3) == 4 || (if c = true then 2 else 3) == 5) = false := by
  cases c <;> rfl

set_option maxRecDepth 4000 in
theorem dispatch_88 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x88#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_mr pm sr tr pf rex 0x88#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_C6_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xC6#8 modrm sib =
      (if ((_get_modr_m_reg modrm) == 0b000#3) then (do
          if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_mi pm sr tr pf rex 0xC6#8 modrm sib)
        else if (((_get_modr_m_reg modrm) == 0b111#3) && (((_get_modr_m_mod modrm) == 0b11#2) &&
            ((_get_modr_m_r_m modrm) == 0b000#3))) then (do
          if (((feature_flags_fn [":RTM"]) == 0) || (0xF0#8 == (_get_prefixes_lck pf))) then
            x86_fault "(:UD)" else pure ()
          x86_model_error "Opcode Unimplemented in x86isa!")
        else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)") :=
  rfl

/-- `88 /r` with a memory operand: the low byte of the `reg` register (al..bl, or any low byte
under a REX prefix) stored at `ea`. -/
theorem mov_store8_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) {rex modrm sib : BitVec 8}
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    hea, select_segment_register_pf hseg hadr, Bool.and_false]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size1_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wrN 1 σ.mem ea (v.setWidth 8) }) hcn
    h.log_register_writes]

/-- `66 [REX] 89 /r` with a memory operand: the low 16 bits of the `reg` register stored at `ea`. -/
theorem mov_store16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    hea, select_segment_register_pf hseg hadr, Bool.and_false]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size2_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wrN 2 σ.mem ea (v.setWidth 16) }) hcn
    h.log_register_writes]

/-- `8D /r` at operand size 4 (no REX.W, no `66`): the low 32 bits of the effective address,
zero-extended, written to the `reg` register. -/
theorem lea32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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

end KrakenRefinement.Model.NarrowMem
