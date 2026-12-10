import KrakenRefinement.Model.Forms.MemSrc.Exec
import KrakenRefinement.Model.Forms.ExtMisc.Movsx
import KrakenRefinement.Model.Forms.Rot816.Grp2

/-!
# Stage T3 (`NarrowMovx`), model side: `movzx`/`movsx r16, r/m8` (`66 0F B6 /r`, `66 0F BE /r`)

The handlers `x86_movzx` and `x86_movsx` after decode at operand size 2 (`66`, no REX.W), stated
for the operand read `hrd` (`MemSrc.OperandRead` at size 1) and the destination write `hwr` (any
`write_rgfi_size 2` run), so the 16-bit merge into the destination is the caller's (`NCorr`):
* `movzx16_exec_run`: the destination gets the byte zero-extended;
* `movsx16_exec_run`: the destination gets the byte sign-extended to 16 bits.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemSrc
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Model.NarrowMovx

variable [SailChoice]

/-- `66 [REX] 0F B6 /r` after decode: the destination (ModRM `reg`, operand size 2) is written
with the operand's low 64 bits (the read zero-extends the byte). -/
theorem movzx16_exec_run {σ : XState} (_h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) {v : BitVec 512} {a : BitVec 64}
    (hrd : OperandRead σ pc L 1 rex modrm sib v n a) {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int 2 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      (Sail.BitVec.truncate v 64) rex).run σ = .ok () { σ with regs := R })
    (hlog : R.get? .log_register_writes = some false) :
    (x86_movzx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0xB6#8
        modrm sib).run σ = .ok () { σ with regs := R.insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [x86_movzx, run_bind, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    ↓reduceIte, show (1 : Int).toNat = 1 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, select_operand_size_66 hw hopr, hwr]
  exact write_iptr_run hcn hlog

/-- `66 [REX] 0F BE /r` after decode: the destination (ModRM `reg`, operand size 2) is written
with the operand's low byte sign-extended to 16 bits (then zero-extended to 64). -/
theorem movsx16_exec_run {σ : XState} (_h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) {v : BitVec 512} {a : BitVec 64}
    (hrd : OperandRead σ pc L 1 rex modrm sib v n a) {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int 2 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      (((Sail.BitVec.truncate v 8).signExtend 16).setWidth 64) rex).run σ =
        .ok () { σ with regs := R })
    (hlog : R.get? .log_register_writes = some false) :
    (x86_movsx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0xBE#8
        modrm sib).run σ = .ok () { σ with regs := R.insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hwr' : ∀ V : BitVec 64, V = ((Sail.BitVec.truncate v 8).signExtend 16).setWidth 64 →
      (write_rgfi_size (bits_of_int 2 4) (reg_index (_get_modr_m_reg modrm) rex 2#2) V rex).run σ =
        .ok () { σ with regs := R } := fun V hV => hV ▸ hwr
  simp only [x86_movsx, run_bind, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    ↓reduceIte, show (1 : Int).toNat = 1 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, select_operand_size_66 hw hopr,
    signed_bitslice_run (n := 8) (m := 8) (by decide) (by decide) _ (ash_left_int 2 3) rfl,
    run_pure]
  rw [hwr' _ ?_]
  · exact write_iptr_run hcn hlog
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]

end KrakenRefinement.Model.NarrowMovx
