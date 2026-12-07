import KrakenRefinement.Model.Common
import KrakenRefinement.Model.Dispatch

/-!
# Model step: `add r/m64, r64` with mod = 11 (REX.W 01 /r)
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- The model's `add` result and output flags, as a pure term (PF kept as the model's opaque
`logcount_int` expression). -/
def addOut (a b : BitVec 64) (f : BitVec 32) : BitVec 64 × BitVec 32 × BitVec 32 :=
  let raw : BitVec 65 := bits_of_int (a.toNatInt + b.toNatInt) 65
  let sraw : BitVec 65 := bits_of_int (a.toInt + b.toInt) 65
  let res : BitVec 64 := Sail.BitVec.truncate raw 64
  let cf := bool_to_bits (!((0 ≤b raw.toNatInt) && (raw.toNatInt <b 2 ^i 64)))
  let pf := bool_to_bits (!bits_to_bool (get_slice_int 1 (logcount_int (loghead_bits 8 res).toNatInt) 0))
  let of := bool_to_bits (!((-(2 ^i (64 -i 1)) ≤b sraw.toInt) && (sraw.toInt <b 2 ^i (64 -i 1))))
  (res, _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_zf
    (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf f cf) pf)
      (add_af_spec64 a b)) (zf_spec res.toNatInt)) (sf_spec64 res)) of, Mk_rflagsbits 0#32)

theorem gpr_add_spec_8_run (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_add_spec_8 a b f).run σ = .ok (addOut a b f) σ := by
  simp only [gpr_add_spec_8, cf_spec64, pf_spec64, of_spec64, unsigned_byte_p_int,
    signed_byte_p_int, logbitp_int, run_bind, run_pure]
  rfl

theorem addOut_fst (a b : BitVec 64) (f : BitVec 32) : (addOut a b f).1 = a + b := by
  simp only [addOut, bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNatInt, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega


theorem add_rr_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x01#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) (a + b)).insert
          .rflags (rflagsMerge f (addOut a b f).2.1)).insert .rip (pc + BitVec.ofNat 64 3) } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2 (by decide) (by decide) (by decide)
    (by decide) (by decide) hns, dispatch_01]
  simp only [run_bind, hmod, pfOf_lck, BitVec.reduceBEq, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, run_pure, x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g]
  have hw := rexw_facts rex hr1 hr2
  have e1 : (0#1 == Sail.BitVec.truncate (1#8 &&& 1#8) 1) = false := by decide
  rw [e1, select_operand_size_rexw hw]
  simp only [rgfi_size8_run, hsrc, run_bind, select_segment_register_pfOf]
  simp +decide only [↓reduceIte, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst, BitVec.reduceBEq, Bool.false_eq_true]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc 3 0 (hc 3 (by omega)) (by decide) (hc 3 (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok 3 (by omega) (by simpa using hc 0 (by omega))
    (hc 3 (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3,
    gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_add_spec_8_run]
  have e4 : Int.toNat 8 = 8 := rfl
  have hfl : (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) (a + b)).get?
      .rflags = some f := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hf
  have hlog := h.log_register_writes
  simp only [e4, run_bind, gpr_add_spec_8_run, x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl, e3, addOut_fst, write_rgfi_size8_run _ _ _ hlog]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (a + b) 128) 64 = a + b := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e6 : (addOut a b f).2.2 = 0#32 := rfl
  have hlog' : ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) (a + b)).insert
      .rflags (rflagsMerge f (addOut a b f).2.1)).get? .log_register_writes = some false := by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog
  simp only [e5, e6]
  generalize hR : gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) (a + b) = R
    at hfl hlog' ⊢
  rw [write_user_rflags_run (σ := { σ with regs := R }) _ hfl]
  exact write_iptr_run (σ := { σ with regs := R.insert .rflags (rflagsMerge f (addOut a b f).2.1) })
    (hc 3 (by omega)) hlog'

/-- Frame of `add_rr_step`: only the destination GPR, `rflags` and `rip` change; in particular
`ms` and `fault` stay clear. -/
theorem add_rr_frame (m : Std.ExtDHashMap Register RegisterType) (d : Reg64) (v : BitVec 64)
    (rip : RegisterType .rip) (fl : RegisterType .rflags) {k : Register} (hd : k ≠ gpr d)
    (hf : k ≠ .rflags) (hr : k ≠ .rip) :
    (((gprSet m d v).insert .rflags fl).insert .rip rip).get? k = m.get? k := by
  rw [get?_insert_ne (Ne.symm hr), get?_insert_ne (Ne.symm hf), get?_gprSet_ne_gpr _ _ _ hd]

end KrakenRefinement.Model
