import KrakenRefinement.Model.Lib.AluSpec
import KrakenRefinement.Model.Lib.RipRel
import KrakenRefinement.Model.Sib

/-!
# Model side of B3 `MemAlu`: ALU and `lea` handlers with a memory operand, size 8

Each lemma starts after the decode: `hdec` says the step is the opcode's execution with
`temp_rip = pc + L` (`L = 3` after `fde_rex_modrm_run`, `L = 4` after `fde_rex_modrm_sib_run`) and
the given SIB byte, and `hea` is the effective-address run at `pc + L` (any of the pilot's
`effaddr_*` lemmas, through `memOperand`/`memOperandIdx`). So one lemma serves the forms with and
without a SIB byte.

* `alu_eg_mem_run`: the E-G handler `x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g n` (`01 09
  21 29 31` ...) with a memory `r/m` and REX.W: read 8 bytes at `ea`, the spec run, write the
  result back at `ea` (read-modify-write), reduced to `write_user_rflags; write_iptr` on the
  state with the store done, for every operation that writes (`n ≠ 7, 8, 38`).
* `alu_ge_mem_run`: the G-E handler `x86_add_adc_sub_sbb_or_and_xor_cmp_g_e n` (`03 0b ... 33`)
  with a memory source: read 8 bytes at `ea`, the result written to the `reg` register.
* `lea_mem_run`: `x86_lea` (`8d`) with REX.W and a memory operand: the effective address written
  to the `reg` register, no memory access.
* `dispatch_31_sib`, `dispatch_33_sib`: the library's `dispatch_31`/`dispatch_33` for any SIB byte.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.MemAlu

variable [SailChoice]

theorem dispatch_31_sib (sr tr rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x31#8 1#4) rex 0x31#8 modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 5 .Mode_64bit sr tr (pfOf 0x31#8 1#4) rex
        0x31#8 modrm sib := by
  rw [dispatch_31_raw]; simp [pfOf_lck]

theorem dispatch_33_sib (sr tr rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x33#8 1#4) rex 0x33#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 5 .Mode_64bit sr tr (pfOf 0x33#8 1#4) rex
        0x33#8 modrm sib := by
  rw [dispatch_33_raw]; simp [pfOf_lck]

/-- E-G ALU operation `n` with a memory destination at `ea` (read-modify-write), REX.W. -/
theorem alu_eg_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L n : Nat} (hL : L ≤ 4) (hn : n ≤ 4)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm sib : BitVec 8}
    (hdec : (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf op 1#4) rex op modrm sib).run σ)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (m : Nat) (hm : (m == 38) = false) (hm78 : (m == 8 || m == 7) = false)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op 1#4) rex op modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g m .Mode_64bit sr tr (pfOf op 1#4) rex op
        modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 m (rbAcc 8 g 8) b f).run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + n)).setWidth 48)).run
        { σ with mem := wr64 σ.mem ea r } := by
  rw [hdec, hdisp]
  have hw := rexw_facts rex hr1 hr2
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [run_bind, x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g, hbyte,
    select_operand_size_rexw hw, rgfi_size8_run, hsrc, select_segment_register_pfOf, pfOf_adr,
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
    run_pure, rme_size8_run h hrip hcea g hmem seg hseg]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : Sail.BitVec.truncate
      (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 8 g 8) 256) 512) 64
      = rbAcc 8 g 8 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e5 : (Sail.BitVec.zeroExtend r 128).setWidth 64 = r := by
    simp [Sail.BitVec.zeroExtend]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) (by omega) hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, ev, hspec, hm, hm78, x86_operand_to_reg_mem, hm3,
    alignment_checking_enabled_p_run h, Bool.and_false, run_pure, wme_size8_run h hrip hcea seg hseg,
    e5]

/-- G-E ALU operation `n` with a memory source at `ea`, REX.W. -/
theorem alu_ge_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L n : Nat} (hL : L ≤ 4) (hn : n ≤ 4)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm sib : BitVec 8}
    (hdec : (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf op 1#4) rex op modrm sib).run σ)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (m : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op 1#4) rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e m .Mode_64bit sr tr (pfOf op 1#4) rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {a : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some a)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 m a (rbAcc 8 g 8) f).run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + n)).setWidth 48)).run
        { σ with
          regs := aluWriteGE m σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) r } := by
  rw [hdec, hdisp]
  have hw := rexw_facts rex hr1 hr2
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_g_e, hbyte,
    select_operand_size_rexw hw, rgfi_size8_run, hdst, select_segment_register_pfOf, pfOf_adr,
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
    run_pure, rme_size8_run h hrip hcea g hmem seg hseg]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : Sail.BitVec.truncate
      (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 8 g 8) 256) 512) 64
      = rbAcc 8 g 8 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) (by omega) hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, ev, hspec]
  unfold aluWriteGE
  cases hw8 : (m == 8)
  · simp only [Bool.false_eq_true, ↓reduceIte, write_rgfi_size8_run _ _ _ hlog, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

/-- `lea r64, m` (`REX.W 8d /r`, memory operand): the effective address `ea` into `reg`. -/
theorem lea_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    {L n : Nat} (hL : L ≤ 4) (hn : n ≤ 4)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm sib : BitVec 8}
    (hdec : (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x8D#8 1#4) rex 0x8D#8 modrm sib).run σ)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) ea).insert
          .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  rw [hdec, dispatch_8D_raw]
  have hw := rexw_facts rex hr1 hr2
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [run_bind, hm3, pfOf_lck, BitVec.reduceBEq, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, x86_lea, select_operand_size_rexw hw,
    check_range_run 2 8 8 (by decide) (by decide), pfOf_adr, hea]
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

end KrakenRefinement.Model.MemAlu
