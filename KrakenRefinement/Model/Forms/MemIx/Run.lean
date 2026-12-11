import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Forms.Addr32.Load
import KrakenRefinement.Model.Forms.Addr32.Store
import KrakenRefinement.Model.Forms.Addr32.Xor

/-!
# Stage S2 (`MemIx`), model side: `mov r32, m`, `mov m, r32` and `xor m, r64` after any decode

The address-size-32 lemmas of `Model/Forms/Addr32/` (`mov67_load32_exec_run`,
`mov67_store32_exec_run`, `alu67_eg_mem_run`) at address size 64: any prefix vector `pf` with no
lock, address-size or segment prefix (the `decode_one` facts), and the effective-address run at
`p4 = false` as a hypothesis. They serve the operand with and without an index register
(`Sim/Forms/MemIx/`); the older address-64 lemmas (`mov_load32_exec_run`, `alu_eg_mem_run`) fix
the prefix vector to `pfOf op _`.

* `mov_load32_pf_exec_run` (`[REX] 8B /r`, no REX.W, no `66`): the 4 bytes at `ea`, zero-extended;
* `mov_store32_pf_exec_run` (`[REX] 89 /r`, no REX.W, no `66`): the low 32 bits at `ea`;
* `alu_eg_mem_pf_run` (E-G ALU operation `m`, REX.W): read-modify-write of 8 bytes at `ea`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32

namespace KrakenRefinement.Model.MemIx

variable [SailChoice]

theorem mov_load32_pf_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
  simp only [select_operand_size_norexw hw hopr, select_segment_register_pf hseg hadr,
    hadr,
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

theorem mov_store32_pf_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    select_segment_register_pf hseg hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, zeroExtend128_256, wme_size4_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wr32 σ.mem ea (v.setWidth 32) }) hcn
    h.log_register_writes]
  rfl

/-- E-G ALU operation `m` with a memory destination at `ea` (read-modify-write), REX.W, address
size 64, any prefix vector without lock, address-size or segment prefix. -/
theorem alu_eg_mem_pf_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L n : Nat} (hLn : L + n ≤ 15) (hn : n ≤ 4)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (m : Nat) (hm : (m == 38) = false) (hm78 : (m == 8 || m == 7) = false)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g m .Mode_64bit sr tr pf rex op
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
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + n)).setWidth 48)).run
        { σ with mem := wr64 σ.mem ea r } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [run_bind, x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g, hbyte,
    select_operand_size_rexw hw, rgfi_size8_run, hsrc,
    select_segment_register_pf hseg hadr, hadr,
    BitVec.reduceBEq]
  generalize hs : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg : (seg == 4 || seg == 5) = false := by subst hs; split <;> rfl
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
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, ev, hspec, hm, hm78, x86_operand_to_reg_mem, hm3,
    alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    zeroExtend128_256, wme_size8_run h hrip hcea seg hseg, e5]

end KrakenRefinement.Model.MemIx
