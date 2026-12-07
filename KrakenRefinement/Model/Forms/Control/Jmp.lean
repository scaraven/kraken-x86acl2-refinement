import KrakenRefinement.Model.Mem64
import KrakenRefinement.Model.Dispatch
import KrakenRefinement.Model.EffAddr

/-!
# Model step: near `jmp rel8` (EB) and `jmp rel32` (E9)

Both go through `x86_near_jmp_op_en_d`: the offset (1 byte for `EB`, 4 bytes for `E9`) is read
right after the opcode, sign-extended and added to the end of the instruction; the target must be
canonical (`add_to_iptr`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.Control

/-- The jump offset as `x86_near_jmp_op_en_d` uses it: the byte read sign-extended to 64 bits,
truncated to 32 and sign-extended to 48, is the byte's signed value. -/
theorem trunc_ext8 (d : BitVec 8) :
    Sail.BitVec.signExtend (Sail.BitVec.truncate (Sail.BitVec.signExtend d 64) 32) 48 =
      BitVec.ofInt 48 d.toInt := by
  simp only [Sail.BitVec.signExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_toInt_eq
  rw [← BitVec.signExtend_eq_setWidth_of_le _ (by omega), BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend, BitVec.toInt_signExtend, BitVec.toInt_ofInt,
    show min 64 8 = 8 from rfl, show min 32 64 = 32 from rfl]
  have h1 := BitVec.toInt_lt (x := d); have h2 := BitVec.le_toInt (x := d)
  simp only [Nat.reduceSub] at h1 h2
  have e1 : d.toInt.bmod (2 ^ 8) = d.toInt := Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1, Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-- `trunc_ext8` for the 4-byte offset. -/
theorem trunc_ext32 (d : BitVec 32) :
    Sail.BitVec.signExtend (Sail.BitVec.truncate (Sail.BitVec.signExtend d 64) 32) 48 =
      BitVec.ofInt 48 d.toInt := by
  simp only [Sail.BitVec.signExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_toInt_eq
  rw [← BitVec.signExtend_eq_setWidth_of_le _ (by omega), BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend, BitVec.toInt_signExtend, BitVec.toInt_ofInt,
    show min 64 32 = 32 from rfl, show min 32 64 = 32 from rfl]
  have h1 := BitVec.toInt_lt (x := d); have h2 := BitVec.le_toInt (x := d)
  simp only [Nat.reduceSub] at h1 h2
  have e1 : d.toInt.bmod (2 ^ 32) = d.toInt := Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1, e1, Int.bmod_eq_of_le (by omega) (by omega)]

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_EB (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xEB#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_near_jmp_op_en_d pm sr tr pf rex 0xEB#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_E9 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xE9#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_near_jmp_op_en_d pm sr tr pf rex 0xE9#8 modrm sib) := by
  rfl

/-- `jmp rel8` (EB): the target is the end of the instruction plus the sign-extended byte. -/
theorem jmp8_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0xEB#8) {d : BitVec 8}
    (hb1 : σ.mem[memKey (pc + 1#64)]? = some d)
    (htgt : Canonical (pc + 2#64 + d.signExtend 64)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + 2#64 + d.signExtend 64) } := by
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 (by decide) (by decide) (by decide)
    (by decide) (by decide), dispatch_EB]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc1 : Canonical (pc + 1#64) := hc 1 (by omega)
  have hc2 : Canonical (pc + 2#64) := hc 2 (by omega)
  have hlog := h.log_register_writes
  have e : pc + 2#64 + BitVec.ofInt 64 d.toInt = pc + 2#64 + d.signExtend 64 := rfl
  have hr : -(2 ^ 47 : Int) ≤ d.toInt ∧ d.toInt < 2 ^ 47 := by
    have := BitVec.toInt_lt (x := d); have := BitVec.le_toInt (x := d)
    constructor <;> omega
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_near_jmp_op_en_d, select_operand_size, run_pure, check_range_run 0 4 1 (by decide)
    (by decide)]
  rw [show Sail.BitVec.signExtend ((pc + 1#64).setWidth 48) 64 = pc + 1#64 from hc1]
  simp only [show Int.toNat 1 = 1 from rfl, rime_size1_run h hrip hc1 hb1,
    show bits_of_int 1 48 = BitVec.ofNat 48 1 from rfl,
    add_to_iptr_off σ pc 1 1 hc1 (by decide) hc2, Nat.reduceAdd,
    check_instruction_length_ok 2 (by omega) hc0 hc2, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind]
  rw [trunc_ext8, add_to_iptr_int_run σ d.toInt hc2 hr (by rw [e]; exact htgt), e]
  simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact write_iptr_run htgt hlog

/-- `jmp rel32` (E9): the target is the end of the instruction plus the sign-extended
4-byte offset. -/
theorem jmp32_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 5, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0xE9#8) (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + 1#64 + BitVec.ofNat 64 k)]? = some (f k))
    (htgt : Canonical (pc + 5#64 + (rbAcc 4 f 4).signExtend 64)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + 5#64 + (rbAcc 4 f 4).signExtend 64) } := by
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 (by decide) (by decide) (by decide)
    (by decide) (by decide), dispatch_E9]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc1 : Canonical (pc + 1#64) := hc 1 (by omega)
  have hc5 : Canonical (pc + 5#64) := hc 5 (by omega)
  have hci : ∀ k ≤ 3, Canonical (pc + 1#64 + BitVec.ofNat 64 k) :=
    canonical_offsets_shift hc (by omega)
  have hlog := h.log_register_writes
  have e : pc + 5#64 + BitVec.ofInt 64 (rbAcc 4 f 4).toInt =
      pc + 5#64 + (rbAcc 4 f 4).signExtend 64 := rfl
  have hr : -(2 ^ 47 : Int) ≤ (rbAcc 4 f 4).toInt ∧ (rbAcc 4 f 4).toInt < 2 ^ 47 := by
    have := BitVec.toInt_lt (x := rbAcc 4 f 4); have := BitVec.le_toInt (x := rbAcc 4 f 4)
    constructor <;> omega
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_near_jmp_op_en_d, select_operand_size, in_64bit_mode, pfOf_opr, Bool.not_true,
    Bool.and_false, run_pure, check_range_run 0 4 4 (by decide) (by decide)]
  rw [show Sail.BitVec.signExtend ((pc + 1#64).setWidth 48) 64 = pc + 1#64 from hc1]
  simp only [show Int.toNat 4 = 4 from rfl, rime_size4_run h hrip hci f himm 1 (by decide),
    show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc 1 4 hc1 (by decide) hc5, Nat.reduceAdd,
    check_instruction_length_ok 5 (by omega) hc0 hc5, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind]
  rw [trunc_ext32, add_to_iptr_int_run σ _ hc5 hr (by rw [e]; exact htgt), e]
  simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact write_iptr_run htgt hlog

end KrakenRefinement.Model.Control
