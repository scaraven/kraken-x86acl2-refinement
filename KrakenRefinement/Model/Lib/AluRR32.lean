import KrakenRefinement.Model.Lib.AluImm

/-!
# Stage C1 library: ModRM decode without REX, and the ALU group on two 32-bit registers

* `fde_modrm_run`: one opcode byte and a ModRM byte, no prefix, no SIB (the no-REX twin of
  `fde_rex_modrm_run`; every 32-bit and 8-bit ModRM form whose registers are below r8);
* `select_operand_size_norexw`, `rgfi_size4_run`, `operand_rm_reg4_run`: operand size 4 and
  32-bit register reads (the low half, zero-extended);
* `alu_eg_rr32_exec_run`, `alu_ge_rr32_exec_run`: the two ALU handlers at operand size 4 and
  mod = 11, after decode, for any prefix count `n` (0: no REX, 1: REX without REX.W), reduced
  to their last two actions like `alu_eg_rr_run`; the register write zero-extends
  (`write_rgfi_size4_run`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- Opcode, ModRM, no prefix, no SIB. -/
theorem fde_modrm_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {op modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some op)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some modrm)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hns : x86_decode_sib_p modrm false = false) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 2).setWidth 48)
        (pfOf op 0#4) 0#8 op modrm 0#8).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfOf op 0#4, 0#8) σ := by
    rw [get_prefixes, get_prefixes_opcode_run h hrip hb0 hcode hnrex _ (by decide) _ (by decide)]
    rfl
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, pfOf_num,
    pfOf_nxt]
  rw [show (1 + BitVec.toNatInt (0#4) : Int) = ((1 : Nat) : Int) by decide, bits_of_int_natCast,
    add_to_iptr_run σ 1 hc0 (by decide) (hc 1 (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and,
      Bool.or_self,
    run_pure, rme08_fetch_run h hrip (pc + BitVec.ofNat 64 1) hb1,
    add_to_iptr_off σ pc 1 1 (hc 1 (by omega)) (by decide) (hc 2 (by omega)), Nat.reduceAdd,
    select_address_size, pfOf_adr, Mk_modr_m, Mk_sib, Bool.true_and]
  simp only [in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    Int.reduceBEq, hns]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + 2#64).setWidth 48)
    (pfOf op 0#4) 0#8 op modrm 0#8).run σ <;> rfl

theorem select_operand_size_norexw {rex : BitVec 8} (hw : logbitp_bits 3 rex = false)
    {pf : BitVec 52} (hopr : _get_prefixes_opr pf = 0) (σ : XState) :
    (select_operand_size .Mode_64bit false rex false pf false false false).run σ = .ok 4 σ := by
  simp [select_operand_size, in_64bit_mode, hw, hopr]

theorem rgfi_size4_run (i : BitVec 4) (rex : BitVec 8) (σ : XState) :
    (rgfi_size (bits_of_int 4 4) i rex).run σ =
      match gprGet? σ.regs (regOfIdx i) with
      | some v => .ok ((v.setWidth 32).setWidth 64) σ
      | none => .error .Unreachable σ := by
  simp +decide only [rgfi_size, rr32, ↓reduceIte, run_bind, rgfi_run]
  cases gprGet? σ.regs (regOfIdx i) <;> simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]

theorem operand_rm_reg4_run (sz4 : Nat) (hs : sz4 = 4) (ac mp : Bool) (seg : Nat) (p4 : Bool)
    (rip : BitVec 48) (rex : BitVec 8) (rm : BitVec 3) (sib : BitVec 8) (k : BitVec 3) {σ : XState}
    {a : BitVec 64} (ha : gprGet? σ.regs (regOfIdx (reg_index rm rex 0#2)) = some a) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 sz4 ac mp seg p4 rip rex rm 3#2 sib
        k).run σ =
      .ok (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512, 0, 0#64) σ := by
  subst hs
  simp only [x86_operand_from_modr_m_and_sib_bytes, BitVec.reduceBEq, ↓reduceIte, run_bind,
    run_pure, show ((4 : Nat) : Int) = 4 from rfl, rgfi_size4_run, ha]

/-- The register file after the 32-bit `r/m`-direction ALU operation `n` wrote `r` (zero-extended;
nothing for `cmp`, `test`). -/
def aluWrite32 (n : Nat) (R : Std.ExtDHashMap Register RegisterType) (d : Reg64)
    (r : BitVec 64) : Std.ExtDHashMap Register RegisterType :=
  if (n == 8 || n == 7) = true then R else gprSet R d ((r.setWidth 32).setWidth 64)

/-- The E-G handler at operand size 4 with mod = 11, after decode (`L` bytes up to and including
the ModRM byte), reduced to its last two actions. -/
theorem alu_eg_rr32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (n : Nat) (hn : (n == 38) = false)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op pn) rex op modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g n .Mode_64bit sr tr (pfOf op pn) rex op
        modrm 0#8)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 n ((a.setWidth 32).setWidth 64)
      ((b.setWidth 32).setWidth 64) f).run σ' = .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf op pn) rex op modrm 0#8).run σ =
      (do write_user_rflags out undef; write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run
        { σ with regs := aluWrite32 n σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) r } := by
  rw [hdisp]
  simp only [run_bind, hmod, x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g]
  simp only [hbyte, select_operand_size_norexw hw (pfOf_opr op pn)]
  simp only [rgfi_size4_run, hsrc, select_segment_register_pfOf]
  simp +decide only [operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3]
  have e4 : Int.toNat 4 = 4 := rfl
  have hlog := h.log_register_writes
  simp only [e4, hspec, hn, Bool.false_eq_true, ↓reduceIte]
  unfold aluWrite32
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, BitVec.reduceBEq,
      show ((4 : Nat) : Int) = 4 from rfl]
    have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
      simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
    simp only [e5, write_rgfi_size4_run _ _ _ hlog, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

/-- The register file after the 32-bit `reg`-direction ALU operation `n` wrote `r` (nothing for
`cmp`). -/
def aluWriteGE32 (n : Nat) (R : Std.ExtDHashMap Register RegisterType) (d : Reg64)
    (r : BitVec 64) : Std.ExtDHashMap Register RegisterType :=
  if (n == 8) = true then R else gprSet R d ((r.setWidth 32).setWidth 64)

/-- The G-E handler at operand size 4 with mod = 11, after decode, reduced to its last two
actions. -/
theorem alu_ge_rr32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op pn) rex op modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e n .Mode_64bit sr tr (pfOf op pn) rex op modrm 0#8)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 n ((a.setWidth 32).setWidth 64)
      ((b.setWidth 32).setWidth 64) f).run σ' = .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf op pn) rex op modrm 0#8).run σ =
      (do write_user_rflags out undef; write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run
        { σ with regs := aluWriteGE32 n σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) r } := by
  rw [hdisp]
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_g_e]
  simp only [hbyte, select_operand_size_norexw hw (pfOf_opr op pn)]
  simp only [rgfi_size4_run, hdst, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512) 64 =
      (b.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3]
  have e4 : Int.toNat 4 = 4 := rfl
  have hlog := h.log_register_writes
  simp only [e4, hspec]
  unfold aluWriteGE32
  cases hw8 : (n == 8)
  · simp only [Bool.false_eq_true, ↓reduceIte, write_rgfi_size4_run _ _ _ hlog, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model
