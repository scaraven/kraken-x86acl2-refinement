import KrakenRefinement.Model.Mem64
import KrakenRefinement.Model.Dispatch

/-!
# Model step: near `ret` (C3)
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem ret_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0xC3#8)
    {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 8, Canonical (sp + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k))
    (htos : Canonical (rbAcc 8 f 8)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (gprSet σ.regs .rsp (sp + 8#64)).insert .rip (rbAcc 8 f 8) } := by
  rw [fde_plain_run h hrip hc hb0 (by decide) (by decide) (by decide) (by decide) (by decide),
    dispatch_C3]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_ret, read_sptr_run hsp, select_operand_size, in_64bit_mode, Mk_prefixes]
  have hs0 : Canonical sp := by simpa using hs 0 (by omega)
  have hs8 : Canonical (sp + 8#64) := hs 8 (by omega)
  have e8 : bits_of_int 8 64 = 8#64 := by decide
  have ex : Sail.BitVec.signExtend (Sail.BitVec.truncate (sp + 8#64) 48) 64 = sp + 8#64 := hs8
  have htos' := (canonical_iff _).1 htos
  have hc7 : ∀ k ≤ 7, Canonical (sp + BitVec.ofNat 64 k) := fun k hk => hs k (by omega)
  simp only [Bool.not_true, Bool.and_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    run_pure, check_range_run 2 8 8 (by decide) (by decide), e8, run_bind,
    add_to_sptr_run sp 8#64 hs8, Bool.false_and, alignment_checking_enabled_p_run h,
    Int.reduceBEq, show Int.toNat 8 = 8 from rfl,
    rime_size8_run h hrip hc7 f hmem 2 (by decide), canonical_address_p_run,
    decide_eq_true htos', ex, fault_run h, ms_run h, Bool.or_false]
  rw [write_sptr_run h.log_register_writes]
  have hlog : (gprSet σ.regs .rsp (sp + 8#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_ne_gpr _ _ _ (by decide)]; exact h.log_register_writes
  rw [show Sail.BitVec.truncate (rbAcc 8 f 8) 48 = (rbAcc 8 f 8).setWidth 48 from rfl]
  dsimp only
  rw [write_rip_run (σ := { σ with regs := gprSet σ.regs .rsp (sp + 8#64) }) _ hlog]
  simp only [show Sail.BitVec.signExtend ((rbAcc 8 f 8).setWidth 48) 64 = rbAcc 8 f 8 from htos]

end KrakenRefinement.Model
