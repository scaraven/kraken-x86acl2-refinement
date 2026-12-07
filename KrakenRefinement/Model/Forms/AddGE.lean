import KrakenRefinement.Model.Forms.AddFlags

/-!
# Model step: `add r64, r/m64` with mod = 11 (REX.W 03 /r)

The other direction of `add r64, r64`: the encoder's `swap` hint (`03 /r`) puts the destination in
the ModRM `reg` field. Same structure as `add_rr_step` (Forms/Add), with the operands of
`gpr_add_spec_8` taken as (reg, r/m) and the result written to the `reg` register.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem dispatch_03 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x03#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 0 pm sr tr pf rex 0x03#8 modrm sib) := by
  rfl

/-- `add r64, r/m64` (REX.W 03 /r, mod = 11), with the model's own flag term. -/
theorem add_ge_rr_step_merge {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x03#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs :=
          ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (a + b)).insert
          .rflags (rflagsMerge f (addOut a b f).2.1)).insert .rip (pc + BitVec.ofNat 64 3) } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2 (by decide) (by decide) (by decide)
    (by decide) (by decide) hns, dispatch_03]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, x86_add_adc_sub_sbb_or_and_xor_cmp_g_e]
  have hw := rexw_facts rex hr1 hr2
  have e1 : (0#1 == Sail.BitVec.truncate (1#8 &&& 3#8) 1) = false := by decide
  rw [e1, select_operand_size_rexw hw]
  simp only [rgfi_size8_run, hdst, select_segment_register_pfOf]
  simp +decide only [↓reduceIte, hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend b 512) 64 = b := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc 3 0 (hc 3 (by omega)) (by decide) (hc 3 (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc)
    (hc 3 (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3,
    gpr_arith_logic_spec, gpr_arith_logic_spec_8]
  have e4 : Int.toNat 8 = 8 := rfl
  have hlog := h.log_register_writes
  simp only [e4, gpr_add_spec_8_run, addOut_fst, write_rgfi_size8_run _ _ _ hlog]
  have hfl : (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (a + b)).get?
      .rflags = some f := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hf
  have e6 : (addOut a b f).2.2 = 0#32 := rfl
  have hlog' :
      ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (a + b)).insert
      .rflags (rflagsMerge f (addOut a b f).2.1)).get? .log_register_writes = some false := by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog
  simp only [e6]
  generalize hR : gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (a + b) = R
    at hfl hlog' ⊢
  rw [write_user_rflags_run (σ := { σ with regs := R }) _ hfl]
  exact write_iptr_run (σ := { σ with regs := R.insert .rflags (rflagsMerge f (addOut a b f).2.1) })
    (hc 3 (by omega)) hlog'

/-- `add r64, r/m64` (REX.W 03 /r, mod = 11): `reg := reg + r/m`, flags of `add` on (reg, r/m),
stated semantically through `addFlags`. -/
theorem add_ge_rr_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x03#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {a b : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (a + b)).insert .rflags (addFlags a b f)).insert .rip (pc + BitVec.ofNat 64 3) } := by
  rw [add_ge_rr_step_merge h hrip hc hb0 hb1 hb2 hr1 hr2 hmod hf hdst hsrc, addOut_flags,
    rflagsMerge_addFlags]

end KrakenRefinement.Model
