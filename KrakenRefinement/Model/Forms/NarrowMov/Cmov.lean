import KrakenRefinement.Model.Forms.MemSrc.Exec
import KrakenRefinement.Model.Forms.NarrowMem.Movzx
import KrakenRefinement.Model.Forms.Rot816.Grp2

/-!
# Stage T3, model side: `cmovcc r16, r16`

`ncmov16_exec_run`: `66 [REX] 0F 40+cc /r` with a register source (mod = 11) after decode. The
handler reads the source at operand size 2 whatever the condition; when the condition holds it
writes the 16 bits into the destination (`hwr`), otherwise it writes nothing (the zero-extending
write of the condition-false path is only taken at operand size 4).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemSrc
open KrakenRefinement.Model.AluReg KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Model.NarrowMov

variable [SailChoice]

theorem ncmov16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex op modrm : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (ho1 : 0x40 ≤ op.toNat) (ho2 : op.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {x : BitVec 64}
    (hsrc : (rgfi_size (bits_of_int 2 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) rex).run σ =
      .ok x σ)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int 2 4) (reg_index (_get_modr_m_reg modrm) rex 2#2) x
      rex).run σ = .ok () { σ with regs := R })
    (hlog : R.get? .log_register_writes = some false) :
    (x86_cmovcc .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        0#8).run σ = .ok ()
      { σ with
        regs := (if ccHolds (op.setWidth 4) fl then R else σ.regs).insert .rip
          (pc + BitVec.ofNat 64 L) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have e2 := zeroExtend_bits_of_int_3 (show 0 < 8 by decide)
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 512) 64 = x := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog0 := h.log_register_writes
  simp only [x86_cmovcc, run_bind, select_operand_size_66 hw hopr,
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    show (2 : Int).toNat = 2 from rfl, operand_reg_run 2 _ true false _ hmod hsrc, run_pure, e2,
    add_to_iptr_off σ pc L 0 hcL (by decide) (by simpa using hcL), Nat.add_zero,
    check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte,
    cmov_cond_run op ho1 ho2 hf]
  cases hcc : ccHolds (op.setWidth 4) fl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Int.reduceBEq]
    exact write_iptr_run hcL hlog0
  · simp only [↓reduceIte, ev, hwr, run_bind]
    exact write_iptr_run hcL hlog

end KrakenRefinement.Model.NarrowMov
