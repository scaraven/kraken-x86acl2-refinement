import KrakenRefinement.Model.Lib.Setcc
import KrakenRefinement.Model.Lib.AluSpec

/-!
# Batch B1 (`AluReg`), model side: `imul r64, r64` (`REX.W 0F AF /r`, mod = 11)

The two-byte handler lemma for `0F AF`, after the `setcc_exec_run` template:
* `imul_spec_8_eq`: at operand size 8 the model's product low half is the 64-bit product, and
  its CF/OF bit is set exactly when the signed product does not fit in 64 bits;
* `undef_flg_run`: one undefined flag draw;
* `dispatch_imulAF`, `imulAF_modrm`: the opcode `0xAF`;
* `imul_exec_run`: the two-byte decode and `x86_imul_op_en_rm` at operand size 8 with a register
  source, after the one-byte stage (`L` bytes up to and including `0F`, prefix count `pn`). The
  destination (ModRM `reg`) receives the product; CF and OF receive the overflow bit; PF, AF, ZF,
  SF receive four undefined draws, stated existentially with the final choice state.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.AluReg

/-! ## The product at size 8 (pure) -/

theorem ofInt_mul_toInt (x y : BitVec 64) : BitVec.ofInt 64 (x.toInt * y.toInt) = x * y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem extract_ofInt128 (i : Int) : (BitVec.ofInt 128 i).extractLsb 63 0 = BitVec.ofInt 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb, BitVec.toNat_ofInt]
  omega

theorem mul_toInt_bound (x y : BitVec 64) :
    -(2 ^ 127 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ 127 := by
  have hx1 := BitVec.toInt_lt (x := x); have hx2 := BitVec.le_toInt (x := x)
  have hy1 := BitVec.toInt_lt (x := y); have hy2 := BitVec.le_toInt (x := y)
  have ha : x.toInt.natAbs ≤ 2 ^ 63 := by simp at hx1 hx2; omega
  have hb : y.toInt.natAbs ≤ 2 ^ 63 := by simp at hy1 hy2; omega
  have hab : (x.toInt * y.toInt).natAbs ≤ 2 ^ 126 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)
  omega

theorem imul_spec_8_eq (x y : BitVec 64) : ∃ h p, imul_spec 8 x y =
    (h, x * y, p, bool_to_bits ((x * y).toInt != x.toInt * y.toInt)) := by
  simp only [imul_spec, imul_spec_64, Sail.BitVec.extractLsb, Sail.BitVec.signExtend,
    bits_of_int_eq]
  refine ⟨BitVec.extractLsb 127 64 (BitVec.ofInt 128 (x.toInt * y.toInt)),
    BitVec.ofInt 128 (x.toInt * y.toInt), ?_⟩
  have e : BitVec.extractLsb 63 0 (BitVec.ofInt 128 (x.toInt * y.toInt)) = x * y := by
    rw [extract_ofInt128, ofInt_mul_toInt]
  rw [e]
  obtain ⟨h1, h2⟩ := mul_toInt_bound x y
  have : (BitVec.signExtend 128 (x * y) == BitVec.ofInt 128 (x.toInt * y.toInt)) =
      ((x * y).toInt == x.toInt * y.toInt) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toInt_inj,
      BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  rw [this]; rfl

variable [SailChoice]

/-! ## The handler -/

theorem undef_flg_run (σ : XState) :
    (undef_flg () : SailM (BitVec 1)).run σ =
      .ok (undefBit σ) { σ with choiceState := undefNext σ } := by
  simp only [undef_flg, undef_flg_logic, undef_read, undef_read_logic, run_bind,
    undefined_nat_run, run_pure]
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_imulAF (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xAF#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_imul_op_en_rm pm sr tr pf rex 0xAF#8 modrm sib) := rfl

omit [SailChoice] in
theorem imulAF_modrm (pn : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit 0xAF#8 (pfOf 15#8 pn))
      0xAF#8 = true := by
  revert pn; decide

theorem imul_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 2 ≤ 15)
    (hc : ∀ k ≤ L + 2, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex modrm : BitVec 8} (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some 0xAF#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hw : logbitp_bits 3 rex = true) {x y : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some x)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some y)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            (x * y)).insert .rflags
              (updFlags fl (bool_to_bits ((x * y).toInt != x.toInt * y.toInt)) p a z s
                (bool_to_bits ((x * y).toInt != x.toInt * y.toInt)))).insert
          .rip (pc + BitVec.ofNat 64 (L + 2))
        choiceState := cs } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  have hmp := imulAF_modrm pn
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hlog := h.log_register_writes
  obtain ⟨hi, pr, he⟩ := imul_spec_8_eq x y
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, Bool.or_false, hns,
    show L + 1 + 1 = L + 2 by omega,
    dispatch_imulAF, pfOf_lck, x86_imul_op_en_rm, hmod,
    select_operand_size_rexw hw, select_segment_register_pfOf,
    operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have hz : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 512) 64 = x := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, check_instruction_length_ok (L + 2) hL hc0 hcL2, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size8_run, hdst, ev, show Int.toNat 8 = 8 from rfl, he,
    write_rgfi_size8_run _ _ _ hlog]
  rw [readReg_run' .rflags]
  simp only [get?_gprSet_of_not_gpr (k := .rflags) _ _ _ (by intro q; cases q <;> decide), hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcL2 (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩
end KrakenRefinement.Model.AluReg
