import KrakenRefinement.Model.Lib.Pop
import KrakenRefinement.Model.Forms.NarrowMov.Push16

/-!
# Stage T3, model side: `pop r16`

`pop16_exec_run`: `66 [REX] 58+r` after decode. At operand size 2 (`66`, no REX.W) the handler
reads two bytes at `rsp`, checks `rsp + 2` canonical, writes `rsp := rsp + 2` (all 64 bits), then
the low word of the destination (`hwr`, at size 2, which keeps bits 63:16), then `rip`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.NarrowMov

variable [SailChoice]

theorem pop16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (n : Nat) (hn : n ≤ 15) (hc0 : Canonical pc)
    (hcn : Canonical (pc + BitVec.ofNat 64 n)) {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex op : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (h1 : 0x58 ≤ op.toNat) (h2 : op.toNat ≤ 0x5F) {sp : BitVec 64}
    (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 2, Canonical (sp + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 2, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k))
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int 2 4)
      (reg_index (Sail.BitVec.truncate (op &&& 0x07#8) 3) rex 0b00#2) ((rbAcc 2 f 2).setWidth 64)
      rex).run { σ with regs := gprSet σ.regs .rsp (sp + 2#64) } = .ok () { σ with regs := R })
    (hlog : R.get? .log_register_writes = some false) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 n).setWidth 48)
        pf rex op 0#8 0#8).run σ = .ok ()
      { σ with regs := R.insert .rip (pc + BitVec.ofNat 64 n) } := by
  have hs2 : Canonical (sp + 2#64) := hs 2 (by omega)
  have hc1 : ∀ k ≤ 1, Canonical (sp + BitVec.ofNat 64 k) := fun k hk => hs k (by omega)
  have hlog0 := h.log_register_writes
  have e2 : bits_of_int 2 64 = 2#64 := by decide
  rw [dispatch_pop _ _ _ _ _ _ _ _ h1 h2]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_pop_general_register, select_operand_size_push66 hw hopr]
  simp only [run_bind, read_sptr_run hsp, e2, add_to_sptr_run sp 2#64 hs2,
    alignment_checking_enabled_p_run h, show Int.toNat 2 = 2 from rfl,
    rme_size2_run h hrip hc1 f hmem 2 (by decide),
    check_instruction_length_ok n hn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte]
  have hz : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 2 f 2) 256) 64 =
      (rbAcc 2 f 2).setWidth 64 := by
    simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  rw [hz, write_sptr_run hlog0]
  dsimp only
  rw [hwr]
  exact write_iptr_run hcn hlog

end KrakenRefinement.Model.NarrowMov
