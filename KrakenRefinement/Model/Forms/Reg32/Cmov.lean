import KrakenRefinement.Model.Forms.AluReg.Cmov
import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.MovImm

/-!
# Batch `Reg32` (EXTEND-ABC A-16), model side: `cmovcc r32, r32`

`cmov32_exec_run`: `[REX] 0F 40+cc /r` (no REX.W, mod = 11) after the one-byte stage, the 32-bit
twin of `cmov_exec_run`. At operand size 4 in 64-bit mode `x86_cmovcc` writes the destination in
both branches: the source's low half when the condition holds, else its own low half
(`loghead_bits 32`), zero-extended in both cases.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Model.Reg32

variable [SailChoice]

/-- `[REX] 0F 40+cc /r` on two 32-bit registers, after the one-byte stage. -/
theorem cmov32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 2 ≤ 15)
    (hc : ∀ k ≤ L + 2, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex op modrm : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (ho1 : 0x40 ≤ op.toNat) (ho2 : op.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hw : logbitp_bits 3 rex = false) {v y : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some v)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some y)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            ((if ccHolds (op.setWidth 4) fl then v.setWidth 32 else y.setWidth 32).setWidth 64)
          ).insert .rip (pc + BitVec.ofNat 64 (L + 2)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  obtain ⟨hmp, -, -, -, -, hcr⟩ := cmov_op_facts ho1 ho2 pn
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hlog := h.log_register_writes
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hcr, hns, show L + 1 + 1 = L + 2 by omega,
    dispatch_cmovcc _ _ _ _ _ _ _ _ _ ho1 ho2, pfOf_lck, x86_cmovcc, hmod,
    select_operand_size_norexw hw (pfOf_opr _ pn), select_segment_register_pfOf,
    operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have hz : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, check_instruction_length_ok (L + 2) hL hc0 hcL2, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, cmov_cond_run op ho1 ho2 hf]
  cases hcc : ccHolds (op.setWidth 4) fl
  · simp only [Bool.false_eq_true, ↓reduceIte, run_bind,
      rgfi_size4_run, hdst, write_rgfi_size4_run _ _ _ hlog]
    have e : ((Sail.BitVec.zeroExtend (loghead_bits 32 ((y.setWidth 32).setWidth 64)) 64).setWidth
        32).setWidth 64 = (y.setWidth 32).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp [Sail.BitVec.zeroExtend, loghead_bits, sail_mask, Sail.BitVec.truncate,
        Sail.BitVec.length]
    rw [e]
    exact write_iptr_run hcL2
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)
  · have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((v.setWidth 32).setWidth 64) 512) 64 =
        (v.setWidth 32).setWidth 64 := by
      simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
    simp only [↓reduceIte, ev, write_rgfi_size4_run _ _ _ hlog,
      run_bind]
    have e : (((v.setWidth 32).setWidth 64).setWidth 32).setWidth 64 =
        (v.setWidth 32).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [e]
    exact write_iptr_run hcL2
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model.Reg32
