import KrakenRefinement.Model.Forms.NarrowMov.Cmov

/-!
# Stage T3, model side: `cmovcc r16, m16`

`ncmov16m_exec_run`: `66 [REX] 0F 40+cc /r` with any `r/m` operand (`MemSrc.OperandRead` at size
2) after decode. The handler reads the operand whatever the condition (so a memory read that
faults faults either way); when the condition holds it writes the 16 bits into the destination
(`hwr`), otherwise it writes nothing.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemSrc
open KrakenRefinement.Model.AluReg KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Model.NarrowMov

variable [SailChoice]

theorem ncmov16m_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex op modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (ho1 : 0x40 ≤ op.toNat) (ho2 : op.toNat ≤ 0x4F)
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L 2 rex modrm sib v n a)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int 2 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      (Sail.BitVec.truncate v 64) rex).run σ = .ok () { σ with regs := R })
    (hlog : R.get? .log_register_writes = some false) :
    (x86_cmovcc .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      { σ with
        regs := (if ccHolds (op.setWidth 4) fl then R else σ.regs).insert .rip
          (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog0 := h.log_register_writes
  simp only [x86_cmovcc, run_bind, select_operand_size_66 hw hopr,
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    show (2 : Int).toNat = 2 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, cmov_cond_run op ho1 ho2 hf]
  cases hcc : ccHolds (op.setWidth 4) fl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Int.reduceBEq]
    exact write_iptr_run hcn hlog0
  · simp only [↓reduceIte, hwr, run_bind]
    exact write_iptr_run hcn hlog

end KrakenRefinement.Model.NarrowMov
