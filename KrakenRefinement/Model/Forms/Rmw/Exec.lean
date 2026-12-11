import KrakenRefinement.Model.Forms.Narrow.Exec
import KrakenRefinement.Model.Forms.Rep.Mem
import KrakenRefinement.Model.Forms.MemAlu.Core
import KrakenRefinement.Model.Forms.NarrowRI.Exec
import KrakenRefinement.Model.Forms.NarrowMem.Alu8

/-!
# Stage S4 (read-modify-write), model side: the ALU handlers with a memory operand, any size

The memory twins of `nalu_eg_exec_run`/`nalu_ge_exec_run` (`Model/Forms/Narrow/Exec.lean`), for
operand size `sz ∈ {1, 2, 4, 8}` (a hypothesis `hsz` on `select_operand_size`, so one lemma serves
the byte opcodes, the `66` prefix, no prefix and REX.W), after decode, reduced to their last two
actions:
* `rmw_eg_run`: E-G (`op r/m, reg`) with a memory `r/m` at `ea`: the model reads `sz` bytes at
  `ea` (`rme_sizeN_run`), runs the spec, and unless the operation is `cmp`/`test` writes the
  result's low `sz` bytes back at the same `ea` (`wme_sizeN_run`), the read-modify-write;
* `rmw_ge_run`: G-E (`op reg, r/m`) with a memory source: the result goes to the `reg` register;
* `rmw_ei_run`: E-I (`80`/`81`/`83 /d`) with a memory destination and an immediate of `ib` bytes
  (sign-extended by the model's `logext` to 64 bits), as `rmw_eg_run`.
The effective address `ea` and its displacement length `d` come from `hea` (`OpAt` in
`Sim/Forms/NarrowMem/OperandIx.lean`); the memory bytes at `ea` from `hmem`. No hypothesis
concerns alignment: the model's alignment check is off in user mode (`UserMode64`, I-9), and a
page-crossing operand is an ordinary `sz`-byte access of the byte map.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Rmw

variable [SailChoice]

/-- The memory after the E-G/E-I operation `n` with result `r`: `cmp` (8) and `test` (7) write
nothing. -/
def rmwMem (n sz : Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (ea r : BitVec 64) :
    Std.ExtHashMap Nat (BitVec 8) :=
  if (n == 8 || n == 7) = true then m else wrN sz m ea (r.setWidth (8 * sz))

omit [SailChoice] in
theorem trunc_ze_rbAcc (sz : Nat) (hsz : sz ≤ 8) (g : Nat → BitVec 8) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc sz g sz) 256)
      512) 64 = (rbAcc sz g sz).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := (rbAcc sz g sz).isLt
  have h2 : 2 ^ (8 * sz) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

omit [SailChoice] in
theorem ze128_setWidth (sz : Nat) (_hsz : sz ≤ 8) (r : BitVec 64) :
    (Sail.BitVec.zeroExtend r 128).setWidth (8 * sz) = r.setWidth (8 * sz) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
  have := r.isLt
  have h2 : 2 ^ 64 ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (a := r.toNat) (by omega)]

/-- E-G operation `n` (`op r/m, reg`) with a memory `r/m` at `ea`, operand size `sz`. -/
theorem rmw_eg_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0#1 == Sail.BitVec.truncate (0x01#8 &&& op) 1)
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (n : Nat) (hn : (n == 38) = false)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g n .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    select_segment_register_pf hseg hadr, hadr]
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
theorem rmw_ge_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0#1 == Sail.BitVec.truncate (0x01#8 &&& op) 1)
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e n .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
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
    select_segment_register_pf hseg hadr, hadr]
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
theorem rmw_ei_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d isz : Nat) (hd : d ≤ 4) (hisz4 : isz ≤ 4)
    (hisz1 : 1 ≤ isz) (hL : L + d + isz ≤ 15)
    (hc : ∀ k ≤ L + d + isz, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit
      ((op == 0x80#8) || ((op == 0x82#8) || (op == 0xF6#8))) rex false pf false false false).run
        σ' = .ok (sz : Int) σ')
    (hisz : ∀ σ', (select_operand_size .Mode_64bit
      ((op == 0x80#8) || ((op == 0x82#8) || ((op == 0x83#8) || (op == 0xF6#8)))) rex true pf
        false false false).run σ' = .ok (isz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr pf rex op modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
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
    check_range_run 1 4 isz (by omega) (by omega), select_segment_register_pf hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, effaddr_imm_irrel false _ rex _ _ sib _ hnr, hea,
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

end KrakenRefinement.Model.Rmw
