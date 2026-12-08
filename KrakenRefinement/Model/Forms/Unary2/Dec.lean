import KrakenRefinement.Model.Forms.Unary2.Neg

/-!
# Stage E2 (`Unary2`), model side: `dec r64`, `dec r32` (`[REX] FF /1`, mod = 11)

* `grp5_dec`: group 5 with ModRM `reg` = 1 is `x86_inc_dec_fe_ff`;
* `decFlags`, `decFlags32`: the sub flags of `a - 1`, CF kept from the input flags
  (`x86_inc_dec_fe_ff`, `Out/ArithAndLogic.lean:264-301`);
* `dec64_exec_run`, `dec32_exec_run`: the handler after decode, at operand size 8 and 4.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Unary2

variable [SailChoice]

theorem grp5_dec (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 1#3) :
    grp5Chain pm sr tr pf rex op modrm sib = x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib := by
  simp [grp5Chain, hreg, hlck]

/-- The flags after `dec r64`: the sub flags of `a - 1`, CF kept from `f`. -/
def decFlags (a : BitVec 64) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_cf (subFlags a 1#64 f) (_get_rflagsbits_cf f)

/-- The flags after `dec r32`: the 32-bit sub flags of `a - 1`, CF kept from `f`. -/
def decFlags32 (a : BitVec 32) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_cf (subFlags32 a 1#32 f) (_get_rflagsbits_cf f)

/-- `dec r64` after decode: `r := r - 1`, the sub flags with CF kept. -/
theorem dec64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8} (pn : BitVec 4)
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 1#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xFF#8 pn) rex 0xFF#8 modrm 0#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          (a - 1)).insert .rflags (rflagsMerge f (decFlags a f))).insert .rip
          (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_FF_raw, grp5_dec _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_inc_dec_fe_ff, run_bind, show (0x00#8 == (0x01#8 &&& 0xFF#8)) = false from rfl,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hreg,
    BitVec.reduceBEq, e3, show Int.toNat 8 = 8 from rfl, gpr_arith_logic_spec,
    gpr_arith_logic_spec_8, gpr_sub_spec_8_run]
  rw [show _update_rflagsbits_cf (subFlags a 1#64 f) (_get_rflagsbits_cf f) = decFlags a f
    from rfl, write_user_rflags_run _ hf]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (a - 1#64) 128) 64 = a - 1 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog' : (σ.regs.insert .rflags (rflagsMerge f (decFlags a f))).get?
      .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  simp only [e5]
  generalize hRR : σ.regs.insert .rflags (rflagsMerge f (decFlags a f)) = RR at hlog' ⊢
  rw [write_rgfi_size8_run (σ := { σ with regs := RR }) _ _ _ hlog']
  dsimp only
  rw [write_iptr_run (hc L (by omega))
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog')]
  subst hRR
  rw [gprSet_insert_rflags]

/-- `dec r32` after decode: `r := zeroExtend (r[31:0] - 1)`, the 32-bit sub flags with CF
kept. -/
theorem dec32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8} (pn : BitVec 4)
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 1#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xFF#8 pn) rex 0xFF#8 modrm 0#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          ((a.setWidth 32 - 1).setWidth 64)).insert .rflags
            (rflagsMerge f (decFlags32 (a.setWidth 32) f))).insert .rip
          (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_FF_raw, grp5_dec _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_inc_dec_fe_ff, run_bind, show (0x00#8 == (0x01#8 &&& 0xFF#8)) = false from rfl,
    select_operand_size_norexw hw (pfOf_opr _ _), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hreg,
    BitVec.reduceBEq, e3, show Int.toNat 4 = 4 from rfl, gpr_sub_spec_size4_run 4 (.inl rfl)]
  have e7 : ((a.setWidth 32).setWidth 64).setWidth 32 = a.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have e6 : (1#64 : BitVec 64).setWidth 32 = 1#32 := rfl
  rw [e6, e7, show _update_rflagsbits_cf (subFlags32 (a.setWidth 32) 1#32 f)
    (_get_rflagsbits_cf f) = decFlags32 (a.setWidth 32) f from rfl, write_user_rflags_run _ hf]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32 - 1#32).setWidth 64) 128)
      64 = (a.setWidth 32 - 1).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog' : (σ.regs.insert .rflags (rflagsMerge f (decFlags32 (a.setWidth 32) f))).get?
      .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  simp only [e5]
  generalize hRR : σ.regs.insert .rflags (rflagsMerge f (decFlags32 (a.setWidth 32) f)) = RR
    at hlog' ⊢
  rw [write_rgfi_size4_run (σ := { σ with regs := RR }) _ _ _ hlog']
  dsimp only
  have e8 : ((a.setWidth 32 - 1).setWidth 64).setWidth 32 = a.setWidth 32 - 1 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e8, write_iptr_run (hc L (by omega))
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog')]
  subst hRR
  rw [gprSet_insert_rflags]

end KrakenRefinement.Model.Unary2
