import KrakenRefinement.Model.Forms.Shift2.Spec32
import KrakenRefinement.Model.Forms.AluImm.Shift8
import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# Stage E7 (`S_rot816`): group 2 at operand sizes 1 and 2, every digit

`Model/Forms/AluImm/Shift8.lean` runs `C0`/`D0` for `shl`/`shr` (digits 4, 5) only. This file has
the same runs for every `Digit` (`shiftSpecX`), and the 16-bit runs:
* `rot8_ib_exec_run`, `rot8_one_exec_run`: `[REX] C0 /k ib`, `[REX] D0 /k` on a low-byte register
  after decode; the size-1 write is the size-8 write of the merged register (`mergeLow8`);
* `mergeLow16`, `write_rgfi_size2_run`, `wur_write2_run`: an operand-size-2 GPR write replaces
  bits 0..15 of the register and keeps the rest;
* `rot16_ib_exec_run`, `rot16_one_exec_run`: `66 [REX] C1 /k ib`, `66 [REX] D1 /k` on a 16-bit
  register after decode (any prefix vector `pf` with the `66` operand-size override, no lock,
  segment or address-size prefix, no REX.W); the count byte is masked to 5 bits.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Rot816

variable [SailChoice]

/-! ## Operand size 1 -/

/-- `[REX] C0 /k ib` on a low-byte register (mod = 11), after decode, any `Digit k`. -/
theorem rot8_ib_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ j ≤ L + 1, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm ib : BitVec 8} (pn : BitVec 4) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    (hb : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat < 4)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 1 ((a.setWidth 8).setWidth 64) ((ib.setWidth 5).setWidth 6)
      f).run σ' = .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xC0#8 pn) rex 0xC0#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow8 a (res.setWidth 8)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48)).run σ := by
  rw [dispatch_C0_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size, ↓reduceIte, run_pure, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg1_run (Int.toNat 1) rfl _ _ _ _ _ _ _ _ _ hi hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  simp only [Nat.add_zero, eq_bits_nat,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
      pc + BitVec.ofNat 64 L from hcL,
    rme_size1_run h hrip hcL (fun _ => ib) hb 1 (by decide),
    add_to_iptr_off σ pc L 1 hcL (by decide) (hc (L + 1) (by omega)), truncate_signExtend_49,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) (hc (L + 1) (by omega)),
    is_some, Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, Bool.not_true,
    Bool.false_and]
  rw [grp2_selX _ k hk hreg]
  simp only [trunc_zext_a8, rbAcc_one, count_mask31, show Int.toNat 1 = 1 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((1 : Nat) : Int) = 1 from rfl]
  have hw := wur_write1_run h.log_register_writes hf out undef _
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 1) res)) 128) 64)
    rex hi hdst (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48))
  simp only [run_bind, trunc_mask_res8] at hw
  exact hw

/-- `[REX] D0 /k` on a low-byte register (mod = 11), after decode: count 1, any `Digit k`. -/
theorem rot8_one_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ j ≤ L, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat < 4)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 1 ((a.setWidth 8).setWidth 64) 1#6 f).run σ' =
      .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xD0#8 pn) rex 0xD0#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow8 a (res.setWidth 8)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [dispatch_D0_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    Bool.false_or, select_operand_size, ↓reduceIte, run_pure,
    select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg1_run (Int.toNat 1) rfl _ _ _ _ _ _ _ _ _ hi hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e1 : Sail.BitVec.truncate (bits_of_int 31 256 &&& 1#256) 6 = 1#6 := by
    have := count_mask31 1#8
    rwa [show Sail.BitVec.zeroExtend (1#8) 256 = 1#256 from rfl] at this
  simp only [Nat.add_zero, eq_bits_nat, truncate_signExtend_49, run_pure,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, Bool.not_true, Bool.false_and]
  rw [grp2_selX _ k hk hreg]
  simp only [trunc_zext_a8, e1, show Int.toNat 1 = 1 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((1 : Nat) : Int) = 1 from rfl]
  have hw := wur_write1_run h.log_register_writes hf out undef _
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 1) res)) 128) 64)
    rex hi hdst (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48))
  simp only [run_bind, trunc_mask_res8] at hw
  exact hw

/-! ## Operand size 2: the register write -/

/-- The model's low-word merge: bits 0..15 replaced by `b`. -/
def mergeLow16 (old : BitVec 64) (b : BitVec 16) : BitVec 64 := changeSlice_bits old 0 16 b

theorem write_rgfi_size2_run (i : BitVec 4) (v : BitVec 64) (rex : BitVec 8) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false)
    {old : BitVec 64} (hold : gprGet? σ.regs (regOfIdx i) = some old) :
    (write_rgfi_size (bits_of_int 2 4) i v rex).run σ =
      .ok () { σ with regs := gprSet σ.regs (regOfIdx i) (mergeLow16 old (v.setWidth 16)) } := by
  simp +decide only [write_rgfi_size, wr16, ↓reduceIte, run_bind, rgfi_run, hold]
  rw [write_rgfi_run _ _ hlog]
  have ex : BitVec.extractLsb 63 0 old = old := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp; omega
  simp [mergeLow16, Sail.BitVec.extractLsb, Sail.BitVec.truncate, ex]

/-- After `write_user_rflags`, the size-2 register write is the size-8 write of the register
with its low word replaced. -/
theorem wur_write2_run {σ : XState} (hlog : σ.regs.get? .log_register_writes = some false)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) (out undef : BitVec 32) (i : BitVec 4)
    (v : BitVec 64) (rex : BitVec 8) {old : BitVec 64}
    (hold : gprGet? σ.regs (regOfIdx i) = some old) (rest : SailM Unit) :
    (do write_user_rflags out undef
        write_rgfi_size (bits_of_int 2 4) i v rex
        rest).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) i (mergeLow16 old (v.setWidth 16)) rex
          rest).run σ := by
  obtain ⟨c, p, a, z, s, o, cs, -, -, -, -, -, -, hw⟩ := write_user_rflags_ex out undef hf
  have hlog' : (σ.regs.insert .rflags (updFlags f c p a z s o)).get? .log_register_writes =
      some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  have hold' : gprGet? (σ.regs.insert .rflags (updFlags f c p a z s o)) (regOfIdx i) =
      some old := by
    rw [gprGet?_insert_of_not_gpr _ _ (fun q => by cases q <;> decide)]; exact hold
  rw [run_bind, hw, run_bind, hw]
  dsimp only
  generalize σ.regs.insert .rflags (updFlags f c p a z s o) = RR at hlog' hold' ⊢
  rw [run_bind, run_bind,
    write_rgfi_size2_run (σ := { σ with regs := RR, choiceState := cs }) _ _ _ hlog' hold',
    write_rgfi_size8_run (σ := { σ with regs := RR, choiceState := cs }) _ _ _ hlog']

omit [SailChoice] in
theorem trunc_mask_res16 (res : BitVec 64) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 2) res)) 128)
      64).setWidth 16 = res.setWidth 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, sail_mask, trunc, Sail.BitVec.length]

omit [SailChoice] in
theorem trunc_zext_a16 (a : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 16).setWidth 64) 512) 64 =
      (a.setWidth 16).setWidth 64 := by
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

theorem select_operand_size_66 {rex : BitVec 8} (hw : logbitp_bits 3 rex = false)
    {pf : BitVec 52} (hopr : _get_prefixes_opr pf = 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit false rex false pf false false false).run σ = .ok 2 σ := by
  simp [select_operand_size, in_64bit_mode, hw, hopr]

theorem operand_rm_reg2_run (sz2 : Nat) (hs : sz2 = 2) (ac mp : Bool) (seg : Nat) (p4 : Bool)
    (rip : BitVec 48) (rex : BitVec 8) (rm : BitVec 3) (sib : BitVec 8) (k : BitVec 3)
    {σ : XState} {a : BitVec 64} (ha : gprGet? σ.regs (regOfIdx (reg_index rm rex 0#2)) = some a) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 sz2 ac mp seg p4 rip rex rm 3#2 sib
        k).run σ =
      .ok (Sail.BitVec.zeroExtend ((a.setWidth 16).setWidth 64) 512, 0, 0#64) σ := by
  subst hs
  simp only [x86_operand_from_modr_m_and_sib_bytes, BitVec.reduceBEq, ↓reduceIte, run_bind,
    run_pure, show ((2 : Nat) : Int) = 2 from rfl, rgfi_size2_run _ _ σ, ha]

/-! ## Operand size 2: the handler -/

/-- `66 [REX] C1 /k ib` on a 16-bit register (mod = 11, no REX.W), after decode. -/
theorem rot16_ib_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ j ≤ L + 1, Canonical (pc + BitVec.ofNat 64 j)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm ib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    (hb : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 2 ((a.setWidth 16).setWidth 64) ((ib.setWidth 5).setWidth 6)
      f).run σ' = .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xC1#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow16 a (res.setWidth 16)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48)).run σ := by
  rw [dispatch_C1_raw, grp2_exec _ _ _ _ _ _ _ _ hlck (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_66 hw hopr, select_segment_register_pf hseg hadr]
  simp +decide only [hmod, operand_rm_reg2_run (Int.toNat 2) rfl _ _ _ _ _ _ _ _ _ hdst,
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
  simp only [trunc_zext_a16, rbAcc_one, count_mask31, show Int.toNat 2 = 2 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((2 : Nat) : Int) = 2 from rfl]
  have hw := wur_write2_run h.log_register_writes hf out undef _
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 2) res)) 128) 64)
    rex hdst (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48))
  simp only [run_bind, trunc_mask_res16] at hw
  exact hw

/-- `66 [REX] D1 /k` on a 16-bit register (mod = 11, no REX.W), after decode: count 1. -/
theorem rot16_one_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ j ≤ L, Canonical (pc + BitVec.ofNat 64 j)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 2 ((a.setWidth 16).setWidth 64) 1#6 f).run σ' =
      .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xD1#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow16 a (res.setWidth 16)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [dispatch_D1_raw, grp2_exec _ _ _ _ _ _ _ _ hlck (digit_ne6 hk hreg)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_66 hw hopr, select_segment_register_pf hseg hadr]
  simp +decide only [hmod, operand_rm_reg2_run (Int.toNat 2) rfl _ _ _ _ _ _ _ _ _ hdst,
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
  simp only [trunc_zext_a16, e1, show Int.toNat 2 = 2 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((2 : Nat) : Int) = 2 from rfl]
  have hw := wur_write2_run h.log_register_writes hf out undef _
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 2) res)) 128) 64)
    rex hdst (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48))
  simp only [run_bind, trunc_mask_res16] at hw
  exact hw

end KrakenRefinement.Model.Rot816
