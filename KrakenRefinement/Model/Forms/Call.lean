import KrakenRefinement.Model.Mem64
import KrakenRefinement.Model.Dispatch

/-!
# Model step: near `call rel32` (E8)
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem call_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 5, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0xE8#8) (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + 1#64 + BitVec.ofNat 64 k)]? = some (f k))
    (htgt : Canonical (pc + 5#64 + (rbAcc 4 f 4).signExtend 64))
    {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 8, Canonical (sp - 8#64 + BitVec.ofNat 64 k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + 5#64 + (rbAcc 4 f 4).signExtend 64)) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) (pc + 5#64) } := by
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 (by decide) (by decide) (by decide)
    (by decide) (by decide), dispatch_E8]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_call_e8_op_en_m, select_operand_size, in_64bit_mode, pfOf_opr, Bool.not_true, Bool.and_false,
    run_pure, check_range_run 0 4 4 (by decide) (by decide)]
  have hc0 : Canonical pc := by simpa using hc 0 (by omega)
  have hc1 : Canonical (pc + 1#64) := hc 1 (by omega)
  have hc5 : Canonical (pc + 5#64) := hc 5 (by omega)
  have hci : ∀ k ≤ 3, Canonical (pc + 1#64 + BitVec.ofNat 64 k) := by
    intro k hk
    have := hc (1 + k) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hsp8 : Canonical (sp - 8#64) := by simpa using hs 0 (by omega)
  have hlog := h.log_register_writes
  rw [show Sail.BitVec.signExtend ((pc + 1#64).setWidth 48) 64 = pc + 1#64 from hc1]
  simp only [show Int.toNat 4 = 4 from rfl, rime_size4_run h hrip hci f himm 1 (by decide),
    truncate_signExtend_32, show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc 1 4 hc1 (by decide) hc5, Nat.reduceAdd, truncate_signExtend_49,
    check_instruction_length_ok 5 (by omega) hc0 hc5, is_some, Bool.false_eq_true, ↓reduceIte,
    signExtend_48_eq_ofInt, select_address_size, in_64bit_mode]
  have hst : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k) := fun k hk => hs k (by omega)
  simp only [run_bind, run_pure,
    add_to_iptr_int_run σ (rbAcc 4 f 4).toInt hc5 (toInt_bv32_range _)
      (by rw [ofInt_toInt_eq_signExtend]; exact htgt),
    ofInt_toInt_eq_signExtend, read_sptr_run hsp,
    show bits_of_int (-8) 64 = BitVec.ofInt 64 (-8) from rfl, add_ofInt_neg8,
    add_to_sptr_run sp (BitVec.ofInt 64 (-8)) (by rw [add_ofInt_neg8]; exact hsp8),
    alignment_checking_enabled_p_run h, show Int.toNat 8 = 8 from rfl,
    show Sail.BitVec.signExtend (Sail.BitVec.truncate (sp - 8#64) 48) 64 = sp - 8#64 from hsp8,
    wime_size8_run h hrip hst 2 (by decide), setWidth_signExtend_128,
    show BitVec.signExtend 64 ((pc + 5#64).setWidth 48) = pc + 5#64 from hc5]
  rw [write_iptr_run (σ := { σ with mem := wr64 σ.mem (sp - 8#64) (pc + 5#64) }) htgt hlog]
  dsimp only
  rw [write_sptr_run (by rw [get?_insert_ne (by decide)]; exact hlog)]

end KrakenRefinement.Model
