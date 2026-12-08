import KrakenRefinement.Model.Forms.AluImm.Shift32

/-!
# Stage E3 (`S_shift2`): group 2 for every ModRM `reg` digit

`Model/Forms/AluImm/Shift.lean` covers `rol`/`shl`/`shr` (digits 0, 4, 5). This file has the
same model runs for every digit the handler `x86_sal_sar_shl_shr_rcl_rcr_rol_ror` accepts
(0-5 and 7: rol ror rcl rcr shl shr sar):
* `shiftSpecX k`: the spec function the handler selects for `reg = k` (`grp2_selX`);
* `shift64X_ib_run`, `shift64X_one_run`, `shift64X_cl_run`: `REX.W C1 /k ib`, `REX.W D1 /k`,
  `REX.W D3 /k` on a 64-bit register, from the fetch;
* `shift32X_ib_exec_run`, `shift32X_one_exec_run`, `shift32X_cl_exec_run`: `[REX] C1/D1/D3 /k`
  on a 32-bit register after decode; the count is masked to 5 bits, and the size-4 write is the
  zero-extending one (`write_rgfi_size4_eq8`), for every count including 0.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Shift2

variable [SailChoice]

/-- The spec function the group-2 handler selects for ModRM `reg = k` (`k ≠ 6`). -/
def shiftSpecX (k sz : Nat) (a : BitVec 64) (c : BitVec 6) (f : BitVec 32) :
    SailM (BitVec 64 × BitVec 32 × BitVec 32) :=
  if k = 0 then rol_spec sz a c f else if k = 1 then ror_spec sz a c f
  else if k = 2 then rcl_spec sz a c f else if k = 3 then rcr_spec sz a c f
  else if k = 4 then sal_shl_spec sz a c f else if k = 5 then shr_spec sz a c f
  else sar_spec sz a c f

/-- The digits the handler accepts. -/
def Digit (k : Nat) : Prop := k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7

theorem shiftSpecX_eq (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) : shiftSpecX k = shiftSpec k := by
  rcases hk with rfl | rfl | rfl <;> rfl

theorem grp2_selX (r : BitVec 3) (k : Nat) (hk : Digit k) (hr : r = BitVec.ofNat 3 k)
    (sz : Nat) (a : BitVec 64) (c : BitVec 6) (f : BitVec 32) :
    (if (BitVec.toNatInt r == ((0 : Nat) : Int)) = true then rol_spec sz a c f
      else if (BitVec.toNatInt r == ((1 : Nat) : Int)) = true then ror_spec sz a c f
      else if (BitVec.toNatInt r == ((2 : Nat) : Int)) = true then rcl_spec sz a c f
      else if (BitVec.toNatInt r == ((3 : Nat) : Int)) = true then rcr_spec sz a c f
      else if (BitVec.toNatInt r == ((4 : Nat) : Int)) = true then sal_shl_spec sz a c f
      else if (BitVec.toNatInt r == ((5 : Nat) : Int)) = true then shr_spec sz a c f
      else if (BitVec.toNatInt r == ((7 : Nat) : Int)) = true then sar_spec sz a c f
      else pure (0#64, Mk_rflagsbits 0#32, Mk_rflagsbits 0#32)) = shiftSpecX k sz a c f := by
  subst hr
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [SailChoice] in
theorem digit_ne6 {modrm : BitVec 8} {k : Nat} (hk : Digit k)
    (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k) : _get_modr_m_reg modrm ≠ 6#3 := by
  rw [hreg]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## 64-bit register -/

/-- `REX.W C1 /k ib` on a register (mod = 11). -/
theorem shift64X_ib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ j ≤ 4, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm ib : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xC1#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some ib)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 8 a (ib.setWidth 6) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 4).setWidth 48)).run σ := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip (fun j hj => hc j (by omega)) hb0 hb1 hb2 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hns, dispatch_C1_raw,
    grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  have hw := rexw_facts rex hr1 hr2
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hc3 : Canonical (pc + BitVec.ofNat 64 3) := hc 3 (by omega)
  rw [e2, add_to_iptr_off σ pc 3 0 hc3 (by decide) hc3]
  simp only [Nat.add_zero, eq_bits_nat,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 3).setWidth 48) 64 =
      pc + BitVec.ofNat 64 3 from hc3,
    rme_size1_run h hrip hc3 (fun _ => ib) hb3 1 (by decide), run_pure,
    add_to_iptr_off σ pc 3 1 hc3 (by decide) (hc 4 (by omega)), truncate_signExtend_49,
    check_instruction_length_ok 4 (by omega) (canonical_of_offsets hc) (hc 4 (by omega)), is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false, Bool.true_and]
  rw [grp2_selX _ k hk hreg]
  simp only [trunc_zext_a, rbAcc_one, count_mask63, show Int.toNat 8 = 8 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  simp only [trunc_mask_res, Nat.reduceAdd]

/-- `REX.W D1 /k` on a register (mod = 11): count 1. -/
theorem shift64X_one_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ j ≤ 3, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xD1#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 8 a 1#6 f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 3).setWidth 48)).run σ := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hns, dispatch_D1_raw,
    grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  have hw := rexw_facts rex hr1 hr2
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hc3 : Canonical (pc + BitVec.ofNat 64 3) := hc 3 (by omega)
  rw [e2, add_to_iptr_off σ pc 3 0 hc3 (by decide) hc3]
  have e1 : Sail.BitVec.truncate (bits_of_int 63 256 &&& 1#256) 6 = 1#6 := by
    have := count_mask63 1#8
    rwa [show Sail.BitVec.zeroExtend (1#8) 256 = 1#256 from rfl] at this
  simp only [Nat.add_zero, eq_bits_nat, run_pure, truncate_signExtend_49,
    check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc) hc3, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false, Bool.true_and]
  rw [grp2_selX _ k hk hreg]
  simp only [trunc_zext_a, e1, show Int.toNat 8 = 8 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  simp only [trunc_mask_res]

/-- `REX.W D3 /k` on a register (mod = 11): count from `cl`. -/
theorem shift64X_cl_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ j ≤ 3, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xD3#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 8 a (c.setWidth 6) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 3).setWidth 48)).run σ := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hns, dispatch_D3_raw,
    grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  have hw := rexw_facts rex hr1 hr2
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hc3 : Canonical (pc + BitVec.ofNat 64 3) := hc 3 (by omega)
  rw [e2, add_to_iptr_off σ pc 3 0 hc3 (by decide) hc3]
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some c := hcx
  simp only [Nat.add_zero, eq_bits_nat, run_pure, truncate_signExtend_49,
    rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc) hc3, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false, Bool.true_and]
  rw [grp2_selX _ k hk hreg]
  have ec : (c.setWidth 8).setWidth 6 = c.setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  simp only [trunc_zext_a, count_mask63, ec, show Int.toNat 8 = 8 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  simp only [trunc_mask_res]

/-! ## 32-bit register (after decode) -/

omit [SailChoice] in
theorem trunc_zext_a32 (a : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

/-- `[REX] C1 /k ib` on a 32-bit register (mod = 11, no REX.W), after decode. -/
theorem shift32X_ib_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ j ≤ L + 1, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm ib : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    (hb : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 4 ((a.setWidth 32).setWidth 64) ((ib.setWidth 5).setWidth 6)
      f).run σ' = .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xC1#8 pn) rex 0xC1#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48)).run σ := by
  rw [dispatch_C1_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_norexw hw (pfOf_opr _ _), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  simp only [Nat.add_zero, eq_bits_nat,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
      pc + BitVec.ofNat 64 L from hcL,
    rme_size1_run h hrip hcL (fun _ => ib) hb 1 (by decide), run_pure,
    add_to_iptr_off σ pc L 1 hcL (by decide) (hc (L + 1) (by omega)), truncate_signExtend_49,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) (hc (L + 1) (by omega)),
    is_some, Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false,
    Bool.true_and]
  rw [grp2_selX _ k hk hreg]
  simp only [trunc_zext_a32, rbAcc_one, count_mask31, show Int.toNat 4 = 4 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl]
  simp only [write_rgfi_size4_eq8]

/-- `[REX] D1 /k` on a 32-bit register (mod = 11, no REX.W), after decode: count 1. -/
theorem shift32X_one_exec_run {σ : XState} {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ j ≤ L, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 4 ((a.setWidth 32).setWidth 64) 1#6 f).run σ' =
      .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xD1#8 pn) rex 0xD1#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [dispatch_D1_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_norexw hw (pfOf_opr _ _), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e1 : Sail.BitVec.truncate (bits_of_int 31 256 &&& 1#256) 6 = 1#6 := by
    have := count_mask31 1#8
    rwa [show Sail.BitVec.zeroExtend (1#8) 256 = 1#256 from rfl] at this
  simp only [Nat.add_zero, eq_bits_nat, run_pure, truncate_signExtend_49,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false, Bool.true_and]
  rw [grp2_selX _ k hk hreg]
  simp only [trunc_zext_a32, e1, show Int.toNat 4 = 4 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl]
  simp only [write_rgfi_size4_eq8]

/-- `[REX] D3 /k` on a 32-bit register (mod = 11, no REX.W), after decode: count from `cl`,
masked to 5 bits. -/
theorem shift32X_cl_exec_run {σ : XState} {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ j ≤ L, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 4 ((a.setWidth 32).setWidth 64) ((c.setWidth 5).setWidth 6)
      f).run σ' = .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xD3#8 pn) rex 0xD3#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [dispatch_D3_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_norexw hw (pfOf_opr _ _), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some c := hcx
  simp only [Nat.add_zero, eq_bits_nat, run_pure, truncate_signExtend_49,
    rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false, Bool.true_and]
  rw [grp2_selX _ k hk hreg]
  have ec : ((c.setWidth 8).setWidth 5).setWidth 6 = (c.setWidth 5).setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  simp only [trunc_zext_a32, count_mask31, ec, show Int.toNat 4 = 4 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl]
  simp only [write_rgfi_size4_eq8]

end KrakenRefinement.Model.Shift2
