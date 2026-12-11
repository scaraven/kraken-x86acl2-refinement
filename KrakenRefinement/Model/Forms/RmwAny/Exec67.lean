import KrakenRefinement.Model.Forms.RmwAny.ExecK
import KrakenRefinement.Model.Forms.Rmw.Unary
import KrakenRefinement.Model.Lib.Addr32

/-!
# Stage T5 (pass 2, model side): the ALU and unary read-modify-write runs at address size 32

The `_67` twins of `rmw_eg_run`, `rmw_ge_run` (`Rmw/Exec.lean`), `rmw_ei_run_k`
(`RmwAny/ExecK.lean`), `rmw_incdec_run`, `rmw_neg_run`, `rmw_not_run` (`Rmw/Unary.lean`) for a
prefix word with `adr = 67`: the handler's `p4` is then `true`, so the effective address `hea` is
taken at `p4 = true` (truncated to 32 bits and zero-extended), and the segment register comes from
`select_segment_register_pf67` (the same register as at address size 64). The proofs are the
address-size-64 proofs with these two substitutions (`test/hw/t5/tools/mk67.py`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Shift2 KrakenRefinement.Model.Addr32

namespace KrakenRefinement.Model.Rmw

variable [SailChoice]

/-- E-G operation `n` (`op r/m, reg`) with a memory `r/m` at `ea`, operand size `sz`. -/
theorem rmw_eg_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0x67#8) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0#1 == Sail.BitVec.truncate (0x01#8 &&& op) 1)
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (n : Nat) (hn : (n == 38) = false)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g n .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hsrc : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok b σ)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz n ((rbAcc sz g sz).setWidth 64) b f).run σ' =
      .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run
        { σ with mem := rmwMem n sz σ.mem ea r } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  simp only [run_bind, x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g, hsz, hsrc,
    select_segment_register_pf67 hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, trunc_ze_rbAcc sz hs8, hspec, hn]
  unfold rmwMem
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, hm3,
      alignment_checking_enabled_p_run h, Bool.and_false, run_bind, run_pure,
      zeroExtend128_256, Rep.wme_sizeN_run h hrip sz hsz4 hcea _ (seg_ok _), ze128_setWidth sz hs8]
  · simp only [↓reduceIte]
    rw [run_bind]

/-- G-E operation `n` (`op reg, r/m`) with a memory source at `ea`, operand size `sz`. -/
theorem rmw_ge_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0x67#8) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0#1 == Sail.BitVec.truncate (0x01#8 &&& op) 1)
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e n .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {a : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok a σ)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz n a ((rbAcc sz g sz).setWidth 64) f).run σ' =
      .ok (r, out, undef) σ')
    {σW : XState}
    (hw : if (n == 8) = true then σW = σ else
      (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2) r
        rex).run σ = .ok () σW) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run σW := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_g_e, hsz, hdst,
    select_segment_register_pf67 hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, trunc_ze_rbAcc sz hs8, hspec]
  cases hw8 : (n == 8)
  · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at hw
    simp only [Bool.false_eq_true, ↓reduceIte, hw, run_bind]
  · simp only [hw8, ↓reduceIte] at hw
    subst hw
    simp only [↓reduceIte]
    rw [run_bind]

/-- E-I operation `n` (`80`/`81`/`83 /d`, and `F6`/`F7 /0` for `test`) with a memory destination
at `ea`, operand size `sz` and an immediate of `isz` bytes after the displacement. -/
theorem rmw_ei_run_k_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d isz : Nat) (hd : d ≤ 4) (hisz4 : isz ≤ 4)
    (hisz1 : 1 ≤ isz) (hL : L + d + isz ≤ 15)
    (hc : ∀ k ≤ L + d + isz, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0x67#8) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit
      ((op == 0x80#8) || ((op == 0x82#8) || (op == 0xF6#8))) rex false pf false false false).run
        σ' = .ok (sz : Int) σ')
    (hisz : ∀ σ', (select_operand_size .Mode_64bit
      ((op == 0x80#8) || ((op == 0x82#8) || ((op == 0x83#8) || (op == 0xF6#8)))) rex true pf
        false false false).run σ' = .ok (isz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib (bits_of_int (isz : Int) 3)).run σ = .ok
          (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 (L + d)) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (ash_left_int isz 3)
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {b : BitVec 64} (hb : bits_of_int (loghead_int (ash_left_int sz 3) z) 64 = b)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz n ((rbAcc sz g sz).setWidth 64) b f).run σ' =
      .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d + isz)).setWidth 48)).run
        { σ with mem := rmwMem n sz σ.mem ea r } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcd : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (by omega)
  have hcdi : Canonical (pc + BitVec.ofNat 64 (L + d + isz)) := hc _ (Nat.le_refl _)
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i, hsz, hisz,
    check_range_run 1 4 isz (by omega) (by omega), select_segment_register_pf67 hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, BitVec.reduceBEq, ↓reduceIte, hea,
    alignment_checking_enabled_p_run h, Bool.and_false, run_pure, BitVec.reduceBEq,
    Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  rw [bits_of_int_natCast, add_to_iptr_off σ pc L d hcL (by omega) hcd]
  simp only [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + d)).setWidth 48) 64 =
    pc + BitVec.ofNat 64 (L + d) from hcd, hread, hz, bits_of_int_natCast,
    add_to_iptr_off σ pc (L + d) isz hcd (by omega) hcdi, truncate_signExtend_49,
    check_instruction_length_ok (L + d + isz) hL hc0 hcdi,
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hb,
    trunc_ze_rbAcc sz hs8, hspec]
  unfold rmwMem
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, hm3,
      alignment_checking_enabled_p_run h, Bool.and_false, run_bind, run_pure,
      zeroExtend128_256, Rep.wme_sizeN_run h hrip sz hsz4 hcea _ (seg_ok _), ze128_setWidth sz hs8]
  · simp only [↓reduceIte]
    rw [run_bind]

/-- `inc`/`dec` (`FE`/`FF /0|/1`) with a memory operand at `ea`, operand size `sz`. -/
theorem rmw_incdec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0x67#8) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_inc_dec_fe_ff .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {r : BitVec 64} {out : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz (if _get_modr_m_reg modrm == 0#3 then 0 else 4)
      ((rbAcc sz g sz).setWidth 64) 1#64 f).run σ' = .ok (r, out, 0#32) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags (_update_rflagsbits_cf out (_get_rflagsbits_cf f)) 0#32
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run
        { σ with mem := wrN sz σ.mem ea (r.setWidth (8 * sz)) } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  simp only [run_bind, x86_inc_dec_fe_ff, hsz, select_segment_register_pf67 hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  have h1 := userMode64_flags h hf (_update_rflagsbits_cf out (_get_rflagsbits_cf f))
  have hrip1 : ∀ X, ({ σ with regs := σ.regs.insert .rflags X } : XState).regs.get? .rip =
      some pc := fun X => by rw [get?_insert_ne (by decide)]; exact hrip
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, trunc_ze_rbAcc sz hs8, hspec,
    write_user_rflags_run _ hf, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h1,
    Bool.and_false, run_pure, zeroExtend128_256,
    Rep.wme_sizeN_run h1 (hrip1 _) sz hsz4 hcea _ (seg_ok _),
    ze128_setWidth sz hs8]
  rw [write_user_rflags_run _ (show ({ σ with mem := wrN sz σ.mem ea (r.setWidth
    (8 * sz)) } : XState).regs.get? .rflags = some f from hf)]

/-- `neg` (`F6`/`F7 /3`) with a memory operand at `ea`, operand size `sz`. -/
theorem rmw_neg_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0x67#8) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 3#3)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_not_neg_f6_f7 .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {r : BitVec 64} {out : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz 4 0#64 ((rbAcc sz g sz).setWidth 64) f).run σ' = .ok
        (r, out, 0#32) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (do write_user_rflags (_update_rflagsbits_cf out (if (rbAcc sz g sz).setWidth 64 = 0 then 0#1
          else 1#1)) 0#32
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run
        { σ with mem := wrN sz σ.mem ea (r.setWidth (8 * sz)) } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  simp only [run_bind, x86_not_neg_f6_f7, hsz, select_segment_register_pf67 hseg hadr, hadr, hreg]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  have h1 := userMode64_flags h hf (_update_rflagsbits_cf out (if (rbAcc sz g sz).setWidth 64 = 0
      then 0#1 else 1#1))
  have hrip1 : ∀ X, ({ σ with regs := σ.regs.insert .rflags X } : XState).regs.get? .rip =
      some pc := fun X => by rw [get?_insert_ne (by decide)]; exact hrip
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, trunc_ze_rbAcc sz hs8, hspec,
    write_user_rflags_run _ hf, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h1,
    Bool.and_false, run_pure, zeroExtend128_256,
    Rep.wme_sizeN_run h1 (hrip1 _) sz hsz4 hcea _ (seg_ok _),
    ze128_setWidth sz hs8, show eq_bits_nat (3#3) 3 = true from rfl,
    ze_rbAcc_zero sz hs8, decide_eq_true_eq]
  rw [write_user_rflags_run _ (show ({ σ with mem := wrN sz σ.mem ea (r.setWidth
    (8 * sz)) } : XState).regs.get? .rflags = some f from hf)]

/-- `not` (`F6`/`F7 /2`) with a memory operand at `ea`, operand size `sz`: no flags. -/
theorem rmw_not_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0x67#8) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 2#3)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_not_neg_f6_f7 .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run
        { σ with mem := wrN sz σ.mem ea (~~~(rbAcc sz g sz)) } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  simp only [run_bind, x86_not_neg_f6_f7, hsz, select_segment_register_pf67 hseg hadr, hadr, hreg]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run hf, show eq_bits_nat (2#3) 3 = false from rfl, run_pure,
    x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    zeroExtend128_256, Rep.wme_sizeN_run h hrip sz hsz4 hcea _ (seg_ok _), not_val sz hs8]


end KrakenRefinement.Model.Rmw
