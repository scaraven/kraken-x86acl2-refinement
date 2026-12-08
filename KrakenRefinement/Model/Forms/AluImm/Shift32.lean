import KrakenRefinement.Model.Forms.AluImm.ShiftSpec32
import KrakenRefinement.Model.Lib.AluRR32

/-!
# Stage C2 (B2 `AluImm`): group 2 on a 32-bit register

* `shift32_ib_exec_run`: `[REX] C1 /k ib` with mod = 11 and no REX.W, after decode (`L` bytes up
  to and including the ModRM byte, any prefix count `pn`), `k` one of rol 0, shl 4, shr 5: the count
  byte is read at `pc + L` and masked to 5 bits;
* `shift32_one_exec_run`: `[REX] D1 /k`, count 1.
Both end in `write_user_rflags`, the register write and `write_iptr`. The size-4 write of the
model (`wr32`, zero-extending) is stated as the size-8 write of the zero-extended low half
(`write_rgfi_size4_eq8`), so the 64-bit post lemma applies.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

omit [SailChoice] in
theorem count_mask31 (x : BitVec 8) :
    Sail.BitVec.truncate (bits_of_int 31 256 &&& Sail.BitVec.zeroExtend x 256) 6 =
      (x.setWidth 5).setWidth 6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h31 : (31#6)[i] = (decide (i < 5)) := by revert i; decide
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, bits_of_int_eq, hi, h31]

/-- The model's size-4 register write of the handler's result is the size-8 write of its
zero-extended low half. -/
theorem write_rgfi_size4_eq8 (i : BitVec 4) (res : BitVec 64) (rex : BitVec 8) :
    write_rgfi_size (bits_of_int 4 4) i
        (Sail.BitVec.truncate
          (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 4) res)) 128) 64) rex =
      write_rgfi_size (bits_of_int 8 4) i ((res.setWidth 32).setWidth 64) rex := by
  simp +decide only [write_rgfi_size, wr32, ↓reduceIte]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, sail_mask, trunc, Sail.BitVec.length]

/-- `[REX] C1 /k ib` on a 32-bit register (mod = 11, no REX.W), after decode. -/
theorem shift32_ib_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ j ≤ L + 1, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm ib : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    (hb : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpec k 4 ((a.setWidth 32).setWidth 64) ((ib.setWidth 5).setWidth 6)
      f).run σ' = .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xC1#8 pn) rex 0xC1#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48)).run σ := by
  have hreg6 : _get_modr_m_reg modrm ≠ 6#3 := by
    rw [hreg]; rcases hk with rfl | rfl | rfl <;> decide
  rw [dispatch_C1_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg6]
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
  rw [grp2_sel _ k (by omega) hreg]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, rbAcc_one, count_mask31, show Int.toNat 4 = 4 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl]
  simp only [write_rgfi_size4_eq8]

/-- `[REX] D1 /k` on a 32-bit register (mod = 11, no REX.W), after decode: count 1. -/
theorem shift32_one_exec_run {σ : XState} {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ j ≤ L, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpec k 4 ((a.setWidth 32).setWidth 64) 1#6 f).run σ' =
      .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xD1#8 pn) rex 0xD1#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  have hreg6 : _get_modr_m_reg modrm ≠ 6#3 := by
    rw [hreg]; rcases hk with rfl | rfl | rfl <;> decide
  rw [dispatch_D1_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg6]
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
  rw [grp2_sel _ k (by omega) hreg]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, e1, show Int.toNat 4 = 4 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl]
  simp only [write_rgfi_size4_eq8]

end KrakenRefinement.Model.AluImm
