import KrakenRefinement.Model.Forms.AluImm.AluRI8

/-!
# Stage C2 (B2 `AluImm`): `inc r8` (`FE /0`) on a low-byte register

* `addFlags8 a b f`: the rflags word of the 8-bit `add` (all six flags defined), the 8-bit twin of
  the pilot's `addFlags`; `gpr_add_spec_1_run`.
* `inc8_exec_run`: `[REX] FE /0` with mod = 11 after decode (`L` bytes, any prefix count), on a
  low-byte register: the flags of `a + 1` with CF kept, then the low byte replaced.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

/-- The rflags word after the 8-bit `a + b` from flags `f`. -/
def addFlags8 (a b : BitVec 8) (f : BitVec 32) : BitVec 32 :=
  let r := a + b
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_af
    (_update_rflagsbits_pf (_update_rflagsbits_cf f
      (bool_to_bits (r.toNat != a.toNat + b.toNat)))
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
      (bool_to_bits (r.toNat % 16 != a.toNat % 16 + b.toNat % 16)))
      (bool_to_bits (r == 0)))
      (bool_to_bits r.msb))
      (bool_to_bits (r.toInt != a.toInt + b.toInt))

private theorem pow_8 : ((2 : Int) ^i (8 : Int)) = 256 := rfl
private theorem pow_7 : ((2 : Int) ^i ((8 : Int) -i 1)) = 128 := rfl

variable (a b : BitVec 8)

theorem add8_cf_eq : (!((0 ≤b (bits_of_int (a.toNatInt + b.toNatInt) 9).toNatInt) &&
    ((bits_of_int (a.toNatInt + b.toNatInt) 9).toNatInt <b 2 ^i 8))) =
    ((a + b).toNat != a.toNat + b.toNat) := by
  simp only [bits_of_int_eq, Sail.BitVec.toNatInt, pow_8]
  have ha := a.isLt; have hb := b.isLt
  have : (BitVec.ofInt 9 (Int.ofNat a.toNat + Int.ofNat b.toNat)).toNat = a.toNat + b.toNat := by
    apply Int.ofNat.inj
    rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega
  rw [this, BitVec.toNat_add, Bool.eq_iff_iff]; simp; omega

theorem add8_of_eq :
    (!((-(2 ^i (8 -i 1)) ≤b (bits_of_int (a.toInt + b.toInt) 9).toInt) &&
      ((bits_of_int (a.toInt + b.toInt) 9).toInt <b 2 ^i (8 -i 1)))) =
    ((a + b).toInt != a.toInt + b.toInt) := by
  simp only [bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toInt_add, pow_7]
  have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
  simp only [Int.bmod] at *
  rw [Bool.eq_iff_iff]; simp; split <;> split <;> omega

theorem add_af_spec8_eq :
    add_af_spec8 a b = bool_to_bits ((a + b).toNat % 16 != a.toNat % 16 + b.toNat % 16) := by
  simp only [add_af_spec8, bits_of_int_eq, Sail.BitVec.extractLsb, Sail.BitVec.toNatInt]
  congr 1
  simp only [BitVec.toNat_ofInt, BitVec.extractLsb_toNat, BitVec.toNat_add]
  rw [Bool.eq_iff_iff]; simp; omega

theorem add8_res : Sail.BitVec.truncate (bits_of_int (a.toNatInt + b.toNatInt) 9) 8 = a + b := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNatInt, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

variable [SailChoice]

theorem gpr_add_spec_1_run (f : BitVec 32) (σ : XState) :
    (gpr_add_spec_1 a b f).run σ = .ok (a + b, addFlags8 a b f, 0#32) σ := by
  simp only [gpr_add_spec_1, cf_spec8, pf_spec8, of_spec8, unsigned_byte_p_int,
    signed_byte_p_int, logbitp_int, run_bind, run_pure]
  simp only [addFlags8, add8_res, add_af_spec8_eq, sf_spec8_eq, zf_spec8_eq]
  rw [← pf8_eq, ← add8_of_eq, ← add8_cf_eq]
  rfl

omit [SailChoice] in
/-- `addFlags8` in the `updFlags` shape. -/
theorem addFlags8_eq (f : BitVec 32) : addFlags8 a b f = updFlags f
    (bool_to_bits ((a + b).toNat != a.toNat + b.toNat))
    (bool_to_bits (bitCount ((a + b).toNat % 256) % 2 == 0))
    (bool_to_bits ((a + b).toNat % 16 != a.toNat % 16 + b.toNat % 16))
    (bool_to_bits (a + b == 0)) (bool_to_bits (a + b).msb)
    (bool_to_bits ((a + b).toInt != a.toInt + b.toInt)) := rfl

/-- `[REX] FE /0` on a low-byte register (mod = 11), after decode: `r8 := r8 + 1`, the 8-bit add
flags with CF kept. -/
theorem inc8_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 0#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat < 4)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xFE#8 pn) rex 0xFE#8 modrm 0#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          (mergeLow8 a (a.setWidth 8 + 1#8))).insert .rflags (rflagsMerge f
            (_update_rflagsbits_cf (addFlags8 (a.setWidth 8) 1#8 f) (_get_rflagsbits_cf f)))).insert
          .rip (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_FE_raw, grp4_inc _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_inc_dec_fe_ff, run_bind, show (0x00#8 == (0x01#8 &&& 0xFE#8)) = true from rfl,
    select_operand_size, ↓reduceIte, run_pure, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg1_run (Int.toNat 1) rfl _ _ _ _ _ _ _ _ _ hi hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 8).setWidth 64) 512) 64 =
      (a.setWidth 8).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hreg,
    BitVec.reduceBEq, e3, show Int.toNat 1 = 1 from rfl, gpr_arith_logic_spec,
    gpr_arith_logic_spec_1]
  have e7 : Sail.BitVec.truncate ((a.setWidth 8).setWidth 64) 8 = a.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate]
  simp only [e7, show Sail.BitVec.truncate 0x0000000000000001#64 8 = 1#8 from rfl,
    gpr_add_spec_1_run, run_pure]
  rw [write_user_rflags_run _ hf]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((1 : Nat) : Int) = 1 from rfl]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend
      (Sail.BitVec.zeroExtend (a.setWidth 8 + 1#8) 64) 128) 64 =
      (a.setWidth 8 + 1#8).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog' : (σ.regs.insert .rflags (rflagsMerge f
      (_update_rflagsbits_cf (addFlags8 (a.setWidth 8) 1#8 f) (_get_rflagsbits_cf f)))).get?
      .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  have hdst' : gprGet? (σ.regs.insert .rflags (rflagsMerge f
      (_update_rflagsbits_cf (addFlags8 (a.setWidth 8) 1#8 f) (_get_rflagsbits_cf f))))
      (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a := by
    rw [gprGet?_insert_of_not_gpr _ _ (fun q => by cases q <;> decide)]; exact hdst
  simp only [e5]
  generalize hRR : σ.regs.insert .rflags (rflagsMerge f
    (_update_rflagsbits_cf (addFlags8 (a.setWidth 8) 1#8 f) (_get_rflagsbits_cf f))) = RR
    at hlog' hdst' ⊢
  rw [write_rgfi_size1_run (σ := { σ with regs := RR }) _ _ _ hlog' hi hdst']
  dsimp only
  have e8 : ((a.setWidth 8 + 1#8).setWidth 64).setWidth 8 = a.setWidth 8 + 1#8 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e8, write_iptr_run (hc L (by omega))
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog')]
  subst hRR
  rw [gprSet_insert_rflags]

end KrakenRefinement.Model.AluImm
