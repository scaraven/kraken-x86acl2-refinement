import KrakenRefinement.Model.Forms.MemIx.Run
import KrakenRefinement.Model.Forms.Addr32.Lea

/-!
# Stage S7 library (model side): 64-bit load, store, `lea` and G-E ALU after any decode

The address-size-32 lemmas `mov67_load64_exec_run`, `mov67_store64_exec_run`,
`lea67_64_exec_run` and `alu67_ge_mem_run` (`Model/Forms/Addr32/`) at address size 64, in the
manner of `Model/Forms/MemIx/Run.lean`: any prefix vector `pf` without lock, address-size or
segment prefix (the facts `decode_one` gives), and the effective-address run at `p4 = false` as a
hypothesis, so that every operand (base, base-less, rip-relative) is served by the same lemma.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32

namespace KrakenRefinement.Model.AddrAny

variable [SailChoice]

/-- `REX.W 8B /r` (no lock, address-size or segment prefix): the 8 bytes at `ea` to the `reg` register. -/
theorem mov_load64_pf_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
  simp only [select_operand_size_rexw hw, select_segment_register_pf hseg hadr, hadr,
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

/-- `REX.W 89 /r` (no lock, address-size or segment prefix): the `reg` register to the 8 bytes at `ea`. -/
theorem mov_store64_pf_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    select_segment_register_pf hseg hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size8_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wr64 σ.mem ea v }) hcn h.log_register_writes]
  rfl

/-- `REX.W 8D /r` (no lock or address-size prefix): the effective address to the `reg` register. -/
theorem lea64_pf_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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

/-- G-E ALU operation `m` with a memory source at `ea`, REX.W, no address-size or segment prefix. -/
theorem alu_ge_mem_pf_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L n : Nat} (hLn : L + n ≤ 15) (hn : n ≤ 4)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (m : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e m .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {a : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some a)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 m a (rbAcc 8 g 8) f).run σ' = .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + n)).setWidth 48)).run
        { σ with
          regs :=
            aluWriteGE m σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) r } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_g_e, hbyte,
    select_operand_size_rexw hw, rgfi_size8_run, hdst, select_segment_register_pf hseg hadr, hadr,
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
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, ev, hspec]
  unfold aluWriteGE
  cases hw8 : (m == 8)
  · simp only [Bool.false_eq_true, ↓reduceIte, write_rgfi_size8_run _ _ _ hlog, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model.AddrAny
