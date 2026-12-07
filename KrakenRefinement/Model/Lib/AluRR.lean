import KrakenRefinement.Model.Forms.AddFlags

/-!
# Model library: the ALU group on two 64-bit registers, generic in the operation

`x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g n` (opcodes `01 09 21 29 31 39 85`, the `r/m, r`
direction) and `x86_add_adc_sub_sbb_or_and_xor_cmp_g_e n` (opcodes `03 0b 23 2b 33 3b`, the
`r, r/m` direction the encoder emits under the `swap` hint), with REX.W and mod = 11, reduced to
their last two actions `write_user_rflags out undef; write_iptr`, for every operation number
`n` and every result `(r, out, undef)` of `gpr_arith_logic_spec 8 n`. The per-operation flag
facts and the two shapes of `write_user_rflags` (no undefined flag; AF undefined) are separate
lemmas (`Model/Lib/AluSpec.lean`), so one decode proof serves `add or and sub xor cmp test`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- The register file after the `r/m`-direction ALU operation `n` wrote `r` (or nothing, for
`cmp` = 8 and `test` = 7). -/
def aluWrite (n : Nat) (R : Std.ExtDHashMap Register RegisterType) (d : Reg64)
    (r : BitVec 64) : Std.ExtDHashMap Register RegisterType :=
  if (n == 8 || n == 7) = true then R else gprSet R d r

/-- REX.W, op, ModRM with mod = 11: the E-G handler (`r/m := r/m ∘ reg`), reduced to its last
two actions. `hdisp` is the opcode dispatch (proved by `rfl` per opcode). -/
theorem alu_eg_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (n : Nat) (hn : (n == 38) = false)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op 1#4) rex op modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g n .Mode_64bit sr tr (pfOf op 1#4) rex op
        modrm 0#8)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 n a b f).run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef; write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := aluWrite n σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) r } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2 hcode hnrex hvex hevex hmp hns, hdisp]
  simp only [run_bind, hmod, x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g]
  have hw := rexw_facts rex hr1 hr2
  simp only [hbyte, select_operand_size_rexw hw]
  simp only [rgfi_size8_run, hsrc, select_segment_register_pfOf]
  simp +decide only [operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc 3 0 (hc 3 (by omega)) (by decide) (hc 3 (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc)
    (hc 3 (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3]
  have e4 : Int.toNat 8 = 8 := rfl
  have hlog := h.log_register_writes
  simp only [e4, hspec, hn, Bool.false_eq_true, ↓reduceIte]
  unfold aluWrite
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, BitVec.reduceBEq,
      show ((8 : Nat) : Int) = 8 from rfl]
    have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
      simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
    simp only [e5, write_rgfi_size8_run _ _ _ hlog, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

/-- The register file after the `reg`-direction ALU operation `n` wrote `r` (nothing for `cmp`). -/
def aluWriteGE (n : Nat) (R : Std.ExtDHashMap Register RegisterType) (d : Reg64)
    (r : BitVec 64) : Std.ExtDHashMap Register RegisterType :=
  if (n == 8) = true then R else gprSet R d r

/-- REX.W, op, ModRM with mod = 11: the G-E handler (`reg := reg ∘ r/m`), reduced to its last
two actions. -/
theorem alu_ge_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& op) 1) = false)
    (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op 1#4) rex op modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e n .Mode_64bit sr tr (pfOf op 1#4) rex op modrm 0#8)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 n a b f).run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef; write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := aluWriteGE n σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) r } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2 hcode hnrex hvex hevex hmp hns, hdisp]
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_g_e]
  have hw := rexw_facts rex hr1 hr2
  simp only [hbyte, select_operand_size_rexw hw]
  simp only [rgfi_size8_run, hdst, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend b 512) 64 = b := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc 3 0 (hc 3 (by omega)) (by decide) (hc 3 (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc)
    (hc 3 (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3]
  have e4 : Int.toNat 8 = 8 := rfl
  have hlog := h.log_register_writes
  simp only [e4, hspec]
  unfold aluWriteGE
  cases hw8 : (n == 8)
  · simp only [Bool.false_eq_true, ↓reduceIte, write_rgfi_size8_run _ _ _ hlog, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model
