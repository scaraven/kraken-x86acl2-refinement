import KrakenRefinement.Model.Lib.Setcc
import KrakenRefinement.Model.Forms.AluImm.Rr08
import KrakenRefinement.Model.Forms.NarrowMem.Mem

/-!
# Stage E8 (`Narrow`), model side: 8- and 16-bit register writes, and the register operand

* `mergeHigh8 old b`, `write_rgfi_size1_high_run`: the operand-size-1 write to `ah`..`bh`
  (no REX, index 4..7) replaces bits 8..15 of GPR `index - 4` (`wr08`'s second branch);
* `mergeLow16 old v`, `write_rgfi_size2_run`: the operand-size-2 write replaces bits 0..15;
* `operand_rm_reg_run`: `x86_operand_from_modr_m_and_sib_bytes` at mod = 11 is the register read
  `rgfi_size` of the `r/m` field, at any operand size (the read is a hypothesis, so one lemma
  serves the low-byte, high-byte and 16-bit reads).
The low-byte write is `write_rgfi_size1_run` (`Model/Lib/Setcc.lean`), the reads are
`rgfi_size1_low_run`, `rgfi_size1_high_run` (`Model/Forms/AluImm/Rr08.lean`) and
`rgfi_size2_run` (`Model/Forms/NarrowMem/Mem.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.Narrow

/-- The model's high-byte merge: bits 8..15 replaced by `b`. -/
def mergeHigh8 (old : BitVec 64) (b : BitVec 8) : BitVec 64 := changeSlice_bits old 8 8 b

/-- The model's 16-bit merge: bits 0..15 replaced by `v`. -/
def mergeLow16 (old : BitVec 64) (v : BitVec 16) : BitVec 64 := changeSlice_bits old 0 16 v

theorem extractLsb_63_0 (x : BitVec 64) : Sail.BitVec.extractLsb x 63 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [Sail.BitVec.extractLsb]; omega

variable [SailChoice]

/-- The operand-size-1 write to `ah`..`bh`: no REX byte, index 4..7. -/
theorem write_rgfi_size1_high_run (i : BitVec 4) (v : BitVec 64) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) (h4 : 4 ≤ i.toNat)
    {old : BitVec 64} (hold : gprGet? σ.regs (regOfIdx (i - 4#4)) = some old) :
    (write_rgfi_size (bits_of_int 1 4) i v 0#8).run σ =
      .ok () { σ with
        regs := gprSet σ.regs (regOfIdx (i - 4#4)) (mergeHigh8 old (v.setWidth 8)) } := by
  have hc : ((!((0#8 : BitVec 8) == 0#8)) || ((BitVec.toNatInt i).toNat <b 4)) = false := by
    have : ¬ ((BitVec.toNatInt i).toNat < 4) := by simp [BitVec.toNatInt]; omega
    simp [this]
  have e : bits_of_int ((BitVec.toNatInt (bits_of_int ((BitVec.toNatInt i).toNat : Int) 4)) -i 4) 4
      = i - 4#4 := by
    simp only [BitVec.toNatInt, bits_of_int_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, BitVec.toNat_sub]
    omega
  simp +decide only [write_rgfi_size, wr08, ↓reduceIte, hc, Bool.false_eq_true, run_bind, e,
    rgfi_run, hold]
  rw [write_rgfi_run _ _ hlog]
  simp [mergeHigh8, extractLsb_63_0, Sail.BitVec.truncate]

/-- The operand-size-2 write: bits 0..15 of GPR `i`, any REX byte. -/
theorem write_rgfi_size2_run (i : BitVec 4) (v : BitVec 64) (rex : BitVec 8) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false)
    {old : BitVec 64} (hold : gprGet? σ.regs (regOfIdx i) = some old) :
    (write_rgfi_size (bits_of_int 2 4) i v rex).run σ =
      .ok () { σ with regs := gprSet σ.regs (regOfIdx i) (mergeLow16 old (v.setWidth 16)) } := by
  have e : ((BitVec.toNatInt i).toNat : Int) = BitVec.toNatInt i := by simp [BitVec.toNatInt]
  simp +decide only [write_rgfi_size, wr16, ↓reduceIte, run_bind, rgfi_run, hold]
  rw [write_rgfi_run _ _ hlog]
  simp [mergeLow16, extractLsb_63_0, Sail.BitVec.truncate]

/-- The `r/m` operand at mod = 11 is the register read of the `r/m` field, at any operand size. -/
theorem operand_rm_reg_run (sz : Nat) (ac mp : Bool) (seg : Nat) (p4 : Bool) (rip : BitVec 48)
    (rex : BitVec 8) (rm : BitVec 3) (sib : BitVec 8) (k : BitVec 3) {σ : XState} {a : BitVec 64}
    (ha : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index rm rex 0#2) rex).run σ = .ok a σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 sz ac mp seg p4 rip rex rm 3#2 sib
        k).run σ =
      .ok (Sail.BitVec.zeroExtend a 512, 0, 0#64) σ := by
  simp only [x86_operand_from_modr_m_and_sib_bytes, BitVec.reduceBEq, ↓reduceIte, run_bind,
    run_pure, ha]

end KrakenRefinement.Model.Narrow
