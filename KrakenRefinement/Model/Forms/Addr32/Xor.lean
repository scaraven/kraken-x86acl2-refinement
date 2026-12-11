import KrakenRefinement.Model.Lib.Addr32
import KrakenRefinement.Model.Forms.MemAlu.Core

/-!
# Address size 32, model side: the 64-bit ALU forms with a memory operand (`67 REX.W 31/33 /r`)

The address-64 `alu_eg_mem_run` and `alu_ge_mem_run` (`Model/Forms/MemAlu/Core.lean`) for any
prefix word with `adr = 67` and `seg = 0` (there: `pfOf op 1#4`), with REX.W given as
`logbitp_bits 3 rex = true`, the effective-address run at `p4 = true` (`effaddr_p4_run`), and
the conclusion stated for `one_byte_opcode_execute` (the decode, `decode_one32`, is the caller's):

* `alu67_eg_mem_run`: E-G operation `m` with a memory destination (read-modify-write);
* `alu67_ge_mem_run`: G-E operation `m` with a memory source;
* `dispatch_31_lck`, `dispatch_33_lck`: the dispatch to the `xor` handlers for any prefix word
  with `lck = 0`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.MemAlu

namespace KrakenRefinement.Model.Addr32

variable [SailChoice]

theorem dispatch_31_lck {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (sr tr rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x31#8 modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 5 .Mode_64bit sr tr pf rex 0x31#8 modrm
        sib := by
  rw [dispatch_31_raw]; simp [hlck]

theorem dispatch_33_lck {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (sr tr rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x33#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 5 .Mode_64bit sr tr pf rex 0x33#8 modrm sib := by
  rw [dispatch_33_raw]; simp [hlck]

/-- E-G ALU operation `m` with a memory destination at `ea` (read-modify-write), REX.W, address
size 32 (`67`). -/
theorem alu67_eg_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L n : Nat} (hLn : L + n ≤ 15) (hn : n ≤ 4)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0x67#8) (hseg : _get_prefixes_seg pf = 0)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (m : Nat) (hm : (m == 38) = false) (hm78 : (m == 8 || m == 7) = false)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g m .Mode_64bit sr tr pf rex op
        modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    select_operand_size_rexw hw, rgfi_size8_run, hsrc, select_segment_register_pf67 hseg hadr, hadr,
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

/-- G-E ALU operation `m` with a memory source at `ea`, REX.W, address size 32 (`67`). -/
theorem alu67_ge_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L n : Nat} (hLn : L + n ≤ 15) (hn : n ≤ 4)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0x67#8) (hseg : _get_prefixes_seg pf = 0)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (m : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e m .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    select_operand_size_rexw hw, rgfi_size8_run, hdst, select_segment_register_pf67 hseg hadr, hadr,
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

end KrakenRefinement.Model.Addr32
