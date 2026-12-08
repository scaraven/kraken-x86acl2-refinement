import KrakenRefinement.Model.Forms.AluImm.Acc
import KrakenRefinement.Model.Forms.Add

/-!
# Stage C2 (B2 `AluImm`): the unary groups 3 (`F6 F7`) and 4/5 (`FE FF`) on a register

* `grp3Chain`, `dispatch_F6_raw`, `dispatch_F7_raw`, `grp3_not`, `grp3_test`: the opcode chain
  of `F6`/`F7`, selected by the ModRM `reg` field (test imm, not/neg, mul, imul, div, idiv);
* `grp4Chain`, `dispatch_FE_raw`, `grp5Chain`, `dispatch_FF_raw`, `grp4_inc`, `grp5_inc`: the
  chains of `FE` (inc/dec) and `FF` (inc/dec, call, jmp, push);
* `not64_run`: `REX.W F7 /2` on a register: `r := ~~~r`, flags untouched;
* `inc64_run`: `REX.W FF /0` on a register: `r := r + 1`, the add flags with CF kept.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The opcode chain of group 3 (`F6`, `F7`). -/
def grp3Chain (pm : proc_mode) (sr tr : BitVec 48) (pf : BitVec 52) (rex op modrm sib : BitVec 8) :
    SailM Unit :=
  if ((_get_modr_m_reg modrm) == 0b000#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 7 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b010#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_not_neg_f6_f7 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b011#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_not_neg_f6_f7 pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b100#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_mul pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b101#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_imul_op_en_m pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b110#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_div pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b111#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_idiv pm sr tr pf rex op modrm sib)
  else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"

set_option maxRecDepth 4000 in
theorem dispatch_F6_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xF6#8 modrm sib =
      grp3Chain pm sr tr pf rex 0xF6#8 modrm sib := rfl

set_option maxRecDepth 4000 in
theorem dispatch_F7_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xF7#8 modrm sib =
      grp3Chain pm sr tr pf rex 0xF7#8 modrm sib := rfl

theorem grp3_not (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 2#3) :
    grp3Chain pm sr tr pf rex op modrm sib = x86_not_neg_f6_f7 pm sr tr pf rex op modrm sib := by
  simp [grp3Chain, hreg, hlck]

theorem grp3_test (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 0#3) :
    grp3Chain pm sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i 7 pm sr tr pf rex op modrm sib := by
  simp [grp3Chain, hreg, hlck]

/-- The opcode chain of group 4 (`FE`). -/
def grp4Chain (pm : proc_mode) (sr tr : BitVec 48) (pf : BitVec 52) (rex op modrm sib : BitVec 8) :
    SailM Unit :=
  if ((_get_modr_m_reg modrm) == 0b000#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b001#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib)
  else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"

set_option maxRecDepth 4000 in
theorem dispatch_FE_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xFE#8 modrm sib =
      grp4Chain pm sr tr pf rex 0xFE#8 modrm sib := rfl

theorem grp4_inc (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 0#3) :
    grp4Chain pm sr tr pf rex op modrm sib = x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib := by
  simp [grp4Chain, hreg, hlck]

/-- The opcode chain of group 5 (`FF`). -/
def grp5Chain (pm : proc_mode) (sr tr : BitVec 48) (pf : BitVec 52) (rex op modrm sib : BitVec 8) :
    SailM Unit :=
  if ((_get_modr_m_reg modrm) == 0b000#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b001#3) then (do
      if (((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) then
        x86_fault "(:UD)" else pure ()
      x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b010#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_call_ff_2_op_en_m pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b011#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_model_error "Opcode Unimplemented in x86isa!")
  else
  if ((_get_modr_m_reg modrm) == 0b100#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_near_jmp_op_en_m pm sr tr pf rex op modrm sib)
  else
  if (((_get_modr_m_reg modrm) == 0b101#3) && (! ((_get_modr_m_mod modrm) == 0b11#2))) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_far_jmp_op_en_d pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b110#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_push_ev pm sr tr pf rex op modrm sib)
  else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"

set_option maxRecDepth 4000 in
theorem dispatch_FF_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xFF#8 modrm sib =
      grp5Chain pm sr tr pf rex 0xFF#8 modrm sib := rfl

theorem grp5_inc (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 0#3) :
    grp5Chain pm sr tr pf rex op modrm sib = x86_inc_dec_fe_ff pm sr tr pf rex op modrm sib := by
  simp [grp5Chain, hreg, hlck]

omit [SailChoice] in
theorem gprSet_insert_rflags (m : Std.ExtDHashMap Register RegisterType) (r : Reg64)
    (v : BitVec 64) (x : BitVec 32) :
    gprSet (m.insert .rflags x) r v = (gprSet m r v).insert .rflags x := by
  cases r <;> exact insert_insert_ne m (by decide) _ _

/-- `REX.W F7 /2` on a register (mod = 11): `r := ~~~r`; the flags are not written. -/
theorem not64_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xF7#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 2#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          (~~~a)).insert .rip (pc + BitVec.ofNat 64 3) } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2 (by decide) (by decide) (by decide)
    (by decide) (by decide) hns, dispatch_F7_raw, grp3_not _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  have hw := rexw_facts rex hr1 hr2
  simp only [x86_not_neg_f6_f7, run_bind, show (0x00#8 == (0x01#8 &&& 0xF7#8)) = false from rfl,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc 3 0 (hc 3 (by omega)) (by decide) (hc 3 (by omega))]
  have hlog := h.log_register_writes
  simp only [Nat.add_zero, check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc)
    (hc 3 (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hreg,
    BitVec.reduceBEq, eq_bits_nat, x86_operand_to_reg_mem,
    show Int.toNat 8 = 8 from rfl, show ((8 : Nat) : Int) = 8 from rfl]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 8)
      (Complement.complement (Sail.BitVec.zeroExtend a 512)))) 128) 64 = ~~~a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, sail_mask, trunc, Sail.BitVec.length, hi]
  have e4 : (BitVec.toNatInt (2#3) == ((3 : Nat) : Int)) = false := by decide
  simp only [e4, Bool.false_eq_true, ↓reduceIte, run_pure]
  simp only [e5, write_rgfi_size8_run _ _ _ hlog]
  exact write_iptr_run (hc 3 (by omega))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- The flags after `inc`: the add flags of `a + 1`, CF kept from `f`. -/
def incFlags (a : BitVec 64) (f : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_cf (addOut a 1#64 f).2.1 (_get_rflagsbits_cf f)

/-- `REX.W FF /0` on a register (mod = 11): `r := r + 1`, the add flags with CF kept. -/
theorem inc64_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xFF#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 0#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          (a + 1)).insert .rflags (rflagsMerge f (incFlags a f))).insert .rip
          (pc + BitVec.ofNat 64 3) } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2 (by decide) (by decide) (by decide)
    (by decide) (by decide) hns, dispatch_FF_raw, grp5_inc _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  have hw := rexw_facts rex hr1 hr2
  simp only [x86_inc_dec_fe_ff, run_bind, show (0x00#8 == (0x01#8 &&& 0xFF#8)) = false from rfl,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc 3 0 (hc 3 (by omega)) (by decide) (hc 3 (by omega))]
  have hlog := h.log_register_writes
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc)
    (hc 3 (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hreg,
    BitVec.reduceBEq, e3, show Int.toNat 8 = 8 from rfl, gpr_arith_logic_spec,
    gpr_arith_logic_spec_8, gpr_add_spec_8_run]
  have e6 : (addOut a 1#64 f).2.2 = 0#32 := by simp only [addOut]; rfl
  rw [e6, write_user_rflags_run _ hf]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (addOut a 1#64 f).1 128) 64 = a + 1 := by
    rw [addOut_fst]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog' : (σ.regs.insert .rflags (rflagsMerge f
      (_update_rflagsbits_cf (addOut a 1#64 f).2.1 (_get_rflagsbits_cf f)))).get?
      .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  simp only [e5]
  generalize hRR : σ.regs.insert .rflags (rflagsMerge f
    (_update_rflagsbits_cf (addOut a 1#64 f).2.1 (_get_rflagsbits_cf f))) = RR at hlog' ⊢
  rw [write_rgfi_size8_run (σ := { σ with regs := RR }) _ _ _ hlog']
  dsimp only
  rw [write_iptr_run (hc 3 (by omega))
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog')]
  subst hRR
  rw [gprSet_insert_rflags]
  rfl

end KrakenRefinement.Model.AluImm
