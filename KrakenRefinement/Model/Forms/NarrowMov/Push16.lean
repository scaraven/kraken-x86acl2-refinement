import KrakenRefinement.Model.Lib.Push
import KrakenRefinement.Model.Forms.NarrowMem.Mem
import KrakenRefinement.Model.Forms.Rot816.Grp2

/-!
# Stage T3, model side: `push r16`

`push16_exec_run`: `66 [REX] 50+r` after decode. At operand size 2 (`66`, no REX.W) the handler
reads the low word of the register (before `rsp` moves, so `push sp` stores the old `sp`), stores
the two bytes at `rsp - 2`, and writes `rsp := rsp - 2` (all 64 bits) and `rip`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.NarrowMov

theorem add_ofInt_neg2 (sp : BitVec 64) : sp + BitVec.ofInt 64 (-2) = sp - 2#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

variable [SailChoice]

theorem select_operand_size_push66 {rex : BitVec 8} (hw : logbitp_bits 3 rex = false)
    {pf : BitVec 52} (hopr : _get_prefixes_opr pf = 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit false rex false pf true true false).run σ = .ok 2 σ := by
  simp [select_operand_size, in_64bit_mode, hw, hopr]

theorem push16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (n : Nat) (hn : n ≤ 15) (hc0 : Canonical pc)
    (hcn : Canonical (pc + BitVec.ofNat 64 n)) {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex op : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (h1 : 0x50 ≤ op.toNat) (h2 : op.toNat ≤ 0x57) {sp v : BitVec 64}
    (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 1, Canonical (sp - 2#64 + BitVec.ofNat 64 k))
    (hv : gprGet? σ.regs (regOfIdx (reg_index (loghead_bits 3 op) rex 0b00#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 n).setWidth 48)
        pf rex op 0#8 0#8).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + BitVec.ofNat 64 n)) .rsp (sp - 2#64)
        mem := wrN 2 σ.mem (sp - 2#64) (v.setWidth 16) } := by
  have hsp2 : Canonical (sp - 2#64) := canonical_of_offsets hs
  have hlog := h.log_register_writes
  rw [dispatch_push _ _ _ _ _ _ _ _ h1 h2]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_push_general_register, select_operand_size_push66 hw hopr]
  simp only [run_bind, read_sptr_run hsp,
    show bits_of_int (-2) 64 = BitVec.ofInt 64 (-2) from rfl, add_ofInt_neg2,
    add_to_sptr_run sp (BitVec.ofInt 64 (-2)) (by rw [add_ofInt_neg2]; exact hsp2),
    rgfi_size2_run, hv,
    check_instruction_length_ok n hn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    alignment_checking_enabled_p_run h,
    show Sail.BitVec.signExtend (Sail.BitVec.truncate (sp - 2#64) 48) 64 = sp - 2#64 from hsp2,
    show Int.toNat 2 = 2 from rfl, zeroExtend256 ((v.setWidth 16).setWidth 64) (by decide),
    wme_size2_run h hrip hs 2 (by decide)]
  have hz : (Sail.BitVec.zeroExtend ((v.setWidth 16).setWidth 64) 128).setWidth 16 =
      v.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  have hlog' : (gprSet σ.regs .rsp (sp - 2#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [hz, write_sptr_run (σ := { σ with mem := wrN 2 σ.mem (sp - 2#64) (v.setWidth 16) }) hlog]
  dsimp only
  rw [write_iptr_run hcn hlog', gprSet_insert_rip]

end KrakenRefinement.Model.NarrowMov
