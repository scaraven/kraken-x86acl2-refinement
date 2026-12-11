import KrakenRefinement.Model.Forms.NarrowMem.MovMI
import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.MovStore32

/-!
# `mov m32, imm32` (`C7 /0 id`, no REX.W, no `66`), model side

The one instruction form of leanVM 3a2085219b's xmss_verify that `S_xmss` does not cover
(`movl $imm32, disp(%rsp)`, twice). As `movmi64_exec_run` and `movmi16_exec_run`
(`Model/Forms/NarrowMem/MovMI.lean`): `x86_mov_op_en_mi` with a memory operand, after decode, for
a prefix vector without lock, address-size, segment or operand-size prefix, and a REX byte (if
any) without W, so the operand size is 4 (`select_operand_size_norexw`). The immediate dword
follows the displacement (at `pc + L + n`) and is stored at `ea` unchanged.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Programs3a20.MovMI32

variable [SailChoice]

/-- Operand size 4 for an instruction with an immediate, without REX.W or `66`. -/
theorem select_operand_size_imm_norexw {rex : BitVec 8} (hw : logbitp_bits 3 rex = false)
    {pf : BitVec 52} (hopr : _get_prefixes_opr pf = 0) (σ : XState) :
    (select_operand_size .Mode_64bit false rex true pf false false false).run σ = .ok 4 σ := by
  simp [select_operand_size, in_64bit_mode, hw, hopr]

/-- `[REX] C7 /0 id` (no REX.W, no `66`) with a memory operand: the immediate dword stored at
`ea`. -/
theorem movmi32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 4 ≤ 15)
    (hc : ∀ k ≤ L + n + 4, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 0#3)
    (hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 3, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (L + n) + BitVec.ofNat 64 k)]? =
      some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xC7#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n + 4)),
               mem := wr32 σ.mem ea (rbAcc 4 f 4) } := by
  rw [dispatch_C7_raw]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hcn4 : Canonical (pc + BitVec.ofNat 64 (L + n + 4)) := hc (L + n + 4) (Nat.le_refl _)
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 (L + n) + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (L + n + k) (by omega)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256) 128).setWidth 32 =
      rbAcc 4 f 4 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  simp only [hreg, BitVec.reduceBEq, ↓reduceIte, run_bind, hlck, Bool.false_eq_true,
    x86_mov_op_en_mi, hm3, select_operand_size_imm_norexw hw hopr, hw,
    effaddr_imm_irrel false _ rex _ _ sib (bits_of_int 4 3) hnr, hea,
    select_segment_register_pf hseg hadr, hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn, show Int.toNat 4 = 4 from rfl,
    rme_size4_run h hrip hci f himm 1 (by decide), show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc (L + n) 4 hcn (by decide) hcn4,
    check_instruction_length_ok (L + n + 4) hLn hc0 hcn4, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, Int.reduceBEq, Bool.and_false, zeroExtend128_256,
    wme_size4_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wr32 σ.mem ea (rbAcc 4 f 4) }) hcn4
    h.log_register_writes]

end KrakenRefinement.Programs3a20.MovMI32
