import KrakenRefinement.Model.Lib.MovImm
import KrakenRefinement.Model.Forms.AluImm.Unary
import KrakenRefinement.Model.Forms.AluReg.Spec32

/-!
# Batch `Reg32` (EXTEND-ABC A-16), model side: `not r32` and `inc r32`

The 32-bit twins of `not64_run`/`inc64_run` (`Model/Forms/AluImm/Unary.lean`), stated after
decode (`L` bytes up to and including the ModRM byte, prefix count `pn`, a REX value `rex`
without REX.W: 0 when there is no REX byte), like `alu_eg_rr32_exec_run`:

* `not32_exec_run`: `[REX] F7 /2`, mod = 11: `r := zext (~~~r[31:0])`, flags untouched;
* `inc32_exec_run`: `[REX] FF /0`, mod = 11: `r := zext (r[31:0] + 1)`, the 32-bit add flags
  (`addFlags32 · 1`) with CF kept.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Model.Reg32

variable [SailChoice]

/-- `[REX] F7 /2` on a 32-bit register (mod = 11), after decode. -/
theorem not32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2) (hreg : _get_modr_m_reg modrm = 2#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xF7#8 pn) rex 0xF7#8 modrm 0#8).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          ((~~~(a.setWidth 32)).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_F7_raw, grp3_not _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_not_neg_f6_f7, run_bind, show (0x00#8 == (0x01#8 &&& 0xF7#8)) = false from rfl,
    select_operand_size_norexw hw (pfOf_opr _ pn), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hreg,
    BitVec.reduceBEq, eq_bits_nat, x86_operand_to_reg_mem,
    show Int.toNat 4 = 4 from rfl, show ((4 : Nat) : Int) = 4 from rfl]
  have e4 : (BitVec.toNatInt (2#3) == ((3 : Nat) : Int)) = false := by decide
  simp only [e4, Bool.false_eq_true, ↓reduceIte, run_pure]
  have e5 : ((Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 4)
      (~~~Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512))) 128) 64).setWidth 32).setWidth
      64 = (~~~(a.setWidth 32)).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, sail_mask, trunc, Sail.BitVec.length, hi]
  simp only [readReg_run hf, write_rgfi_size4_run _ _ _ hlog, e5]
  exact write_iptr_run (hc L (by omega))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- `[REX] FF /0` on a 32-bit register (mod = 11), after decode. -/
theorem inc32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2) (hreg : _get_modr_m_reg modrm = 0#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xFF#8 pn) rex 0xFF#8 modrm 0#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          ((a.setWidth 32 + 1).setWidth 64)).insert .rflags (rflagsMerge f
            (_update_rflagsbits_cf (addFlags32 (a.setWidth 32) 1 f)
              (_get_rflagsbits_cf f)))).insert .rip (pc + BitVec.ofNat 64 L) } := by
  rw [dispatch_FF_raw, grp5_inc _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_inc_dec_fe_ff, run_bind, show (0x00#8 == (0x01#8 &&& 0xFF#8)) = false from rfl,
    select_operand_size_norexw hw (pfOf_opr _ pn), select_segment_register_pfOf]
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
    BitVec.reduceBEq, e3, show Int.toNat 4 = 4 from rfl, gpr_add_spec_4_run]
  have e6 : ((a.setWidth 32).setWidth 64).setWidth 32 = a.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have e7 : (1#64).setWidth 32 = 1 := rfl
  rw [e6, e7, write_user_rflags_run _ hf]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl]
  have hlog' : (σ.regs.insert .rflags (rflagsMerge f
      (_update_rflagsbits_cf (addFlags32 (a.setWidth 32) 1 f) (_get_rflagsbits_cf f)))).get?
      .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  generalize hRR : σ.regs.insert .rflags (rflagsMerge f
    (_update_rflagsbits_cf (addFlags32 (a.setWidth 32) 1 f) (_get_rflagsbits_cf f))) = RR
    at hlog' ⊢
  have e5 : ((Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32 + 1).setWidth 64) 128)
      64).setWidth 32).setWidth 64 = (a.setWidth 32 + 1).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [write_rgfi_size4_run (σ := { σ with regs := RR }) _ _ _ hlog']
  dsimp only
  rw [e5, write_iptr_run (hc L (by omega))
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog')]
  subst hRR
  rw [gprSet_insert_rflags]

end KrakenRefinement.Model.Reg32
