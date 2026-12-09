import KrakenRefinement.Model.Forms.Rot816.Grp2

/-!
# Stage S6 (`S_narrowShift`): group 2 by `cl` at operand sizes 1 and 2

`Model/Forms/Rot816/Grp2.lean` runs `C0`/`D0` and `66 C1`/`66 D1` (immediate counts). This file
adds the `cl` forms for every `Digit`:
* `shift8_cl_exec_run`: `[REX] D2 /k` on a low-byte register after decode;
* `shift16_cl_exec_run`: `66 [REX] D3 /k` on a 16-bit register after decode.
In both the count is the low byte of `rcx` masked to 5 bits (`count_mask31`), read after the
destination; the register write merges the low 8 or 16 bits (`mergeLow8`, `mergeLow16`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Model.NarrowShift

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_D2_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xD2#8 modrm sib =
      grp2Chain pm sr tr pf rex 0xD2#8 modrm sib := rfl

omit [SailChoice] in
theorem cl_count6 (c : BitVec 64) :
    ((c.setWidth 8).setWidth 5).setWidth 6 = (c.setWidth 5).setWidth 6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

/-- `[REX] D2 /k` on a low-byte register (mod = 11), after decode: count from `cl`. -/
theorem shift8_cl_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ j ≤ L, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a c : BitVec 64}
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat < 4)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 1 ((a.setWidth 8).setWidth 64) ((c.setWidth 5).setWidth 6)
      f).run σ' = .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xD2#8 pn) rex 0xD2#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow8 a (res.setWidth 8)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [dispatch_D2_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    Bool.or_true, select_operand_size, ↓reduceIte, run_pure,
    select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg1_run (Int.toNat 1) rfl _ _ _ _ _ _ _ _ _ hi hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some c := hcx
  simp only [Nat.add_zero, eq_bits_nat, truncate_signExtend_49, run_pure,
    rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, Bool.not_true, Bool.false_and]
  rw [grp2_selX _ k hk hreg]
  simp only [trunc_zext_a8, count_mask31, cl_count6, show Int.toNat 1 = 1 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((1 : Nat) : Int) = 1 from rfl]
  have hw := wur_write1_run h.log_register_writes hf out undef _
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 1) res)) 128) 64)
    rex hi hdst (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48))
  simp only [run_bind, trunc_mask_res8] at hw
  exact hw

/-- `66 [REX] D3 /k` on a 16-bit register (mod = 11, no REX.W), after decode: count from `cl`. -/
theorem shift16_cl_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ j ≤ L, Canonical (pc + BitVec.ofNat 64 j)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 2 ((a.setWidth 16).setWidth 64) ((c.setWidth 5).setWidth 6)
      f).run σ' = .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xD3#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow16 a (res.setWidth 16)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [dispatch_D3_raw, grp2_exec _ _ _ _ _ _ _ _ hlck (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_66 hw hopr, select_segment_register_pf hseg hadr]
  simp +decide only [hmod, operand_rm_reg2_run (Int.toNat 2) rfl _ _ _ _ _ _ _ _ _ hdst,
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
  simp only [trunc_zext_a16, count_mask31, cl_count6, show Int.toNat 2 = 2 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((2 : Nat) : Int) = 2 from rfl]
  have hw := wur_write2_run h.log_register_writes hf out undef _
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 2) res)) 128) 64)
    rex hdst (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48))
  simp only [run_bind, trunc_mask_res16] at hw
  exact hw

end KrakenRefinement.Model.NarrowShift
