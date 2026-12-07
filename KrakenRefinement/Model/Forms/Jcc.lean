import KrakenRefinement.Model.Mem64
import KrakenRefinement.Model.Dispatch
import KrakenRefinement.Model.Flags

/-!
# Model step: `jcc rel32` (0F 80..8F) with a symbolic condition
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem jcc_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 6, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0x0F#8) {op : BitVec 8}
    (hb1 : σ.mem[memKey (pc + 1#64)]? = some op) (ho1 : 0x80 ≤ op.toNat) (ho2 : op.toNat ≤ 0x8F)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + 2#64 + BitVec.ofNat 64 k)]? = some (f k))
    {cond : Bool} (hcond : (jcc_cmovcc_setcc_spec op).run σ = .ok cond σ)
    (htgt : cond = true → Canonical (pc + 6#64 + (rbAcc 4 f 4).signExtend 64)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (σ.regs.insert .rip
          (if cond then pc + 6#64 + (rbAcc 4 f 4).signExtend 64 else pc + 6#64)) } := by
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 (by decide) (by decide) (by decide)
    (by decide) (by decide), dispatch_0F]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc1 : Canonical (pc + 1#64) := hc 1 (by omega)
  have hc2 : Canonical (pc + 2#64) := hc 2 (by omega)
  have hop : op = 0x80#8 ∨ op = 0x81#8 ∨ op = 0x82#8 ∨ op = 0x83#8 ∨ op = 0x84#8 ∨ op = 0x85#8 ∨
      op = 0x86#8 ∨ op = 0x87#8 ∨ op = 0x88#8 ∨ op = 0x89#8 ∨ op = 0x8A#8 ∨ op = 0x8B#8 ∨
      op = 0x8C#8 ∨ op = 0x8D#8 ∨ op = 0x8E#8 ∨ op = 0x8F#8 := by bv_omega
  have hmp : two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op (pfOf 15#8 0#4)) op = false := by
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip (pc + 1#64) hb1,
    add_to_iptr_off σ pc 1 1 hc1 (by decide) hc2, hmp, Bool.false_eq_true, ↓reduceIte, run_pure,
    Bool.false_and, Nat.reduceAdd, dispatch_jcc _ _ _ _ _ _ _ _ _ ho1 ho2]
  have hc6 : Canonical (pc + 6#64) := hc 6 (by omega)
  have hlog := h.log_register_writes
  simp only [select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, run_pure, pfOf_lck, Int.reduceBEq]
  generalize (if (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = true then
    _update_modr_m_mod (Mk_modr_m 0#8) 3#2 else Mk_modr_m 0#8) = m
  simp only [x86_two_byte_jcc, run_bind, select_operand_size, in_64bit_mode, pfOf_opr,
    Bool.not_true, Bool.and_false, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    check_range_run 0 4 4 (by decide) (by decide),
    check_instruction_length_ok' 2 (bits_of_int 4 3) (by decide) hc0 (hc _ (by decide)),
    is_some, hcond]
  rw [show Sail.BitVec.signExtend ((pc + 2#64).setWidth 48) 64 = pc + 2#64 from hc2]
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte, run_bind,
      show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
      add_to_iptr_off σ pc 2 4 hc2 (by decide) (hc 6 (by omega)), Nat.reduceAdd]
    exact write_iptr_run hc6 hlog
  · have hci : ∀ k ≤ 3, Canonical (pc + 2#64 + BitVec.ofNat 64 k) :=
      canonical_offsets_shift hc (by omega)
    have ht := htgt rfl
    have e : pc + 2#64 + BitVec.ofInt 64 (4 + (rbAcc 4 f 4).toInt) =
        pc + 6#64 + (rbAcc 4 f 4).signExtend 64 := by
      rw [BitVec.ofInt_add, ← ofInt_toInt_eq_signExtend, BitVec.add_assoc, ← BitVec.add_assoc 2#64,
        BitVec.add_assoc pc]
      rfl
    have hr : -(2 ^ 47 : Int) ≤ 4 + (rbAcc 4 f 4).toInt ∧ 4 + (rbAcc 4 f 4).toInt < 2 ^ 47 := by
      have := BitVec.toInt_lt (x := rbAcc 4 f 4); have := BitVec.le_toInt (x := rbAcc 4 f 4)
      constructor <;> omega
    simp only [↓reduceIte, run_bind, show Int.toNat 4 = 4 from rfl,
      rime_size4_run h hrip hci f himm 1 (by decide), Sail.BitVec.signExtend,
      BitVec.toInt_signExtend_of_le (show 32 ≤ 64 by omega), bits_of_int_eq,
      add_to_iptr_int_run σ (4 + (rbAcc 4 f 4).toInt) hc2 hr (by rw [e]; exact ht), e]
    exact write_iptr_run ht hlog

/-- The condition hypothesis of `jcc_step` is always satisfiable: for each jcc opcode the model's
condition evaluation only reads `rflags` and returns. -/
theorem jcc_cond_total (op : BitVec 8) (ho1 : 0x80 ≤ op.toNat) (ho2 : op.toNat ≤ 0x8F) {σ : XState}
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    ∃ cond, (jcc_cmovcc_setcc_spec op).run σ = .ok cond σ := by
  have hop : op = 0x80#8 ∨ op = 0x81#8 ∨ op = 0x82#8 ∨ op = 0x83#8 ∨ op = 0x84#8 ∨ op = 0x85#8 ∨
      op = 0x86#8 ∨ op = 0x87#8 ∨ op = 0x88#8 ∨ op = 0x89#8 ∨ op = 0x8A#8 ∨ op = 0x8B#8 ∨
      op = 0x8C#8 ∨ op = 0x8D#8 ∨ op = 0x8E#8 ∨ op = 0x8F#8 := by bv_omega
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp +decide [jcc_cmovcc_setcc_spec, run_map, readReg_run hf, Classical.em]

/-- The x86 condition codes (SDM Vol. 2, Appendix B, Table B-1) on the rflags bits CF = 0,
PF = 2, ZF = 6, SF = 7, OF = 11. Written from the manual, not from the model. -/
def ccHolds (cc : BitVec 4) (f : BitVec 32) : Bool :=
  let cf := f.getLsbD 0; let pf := f.getLsbD 2; let zf := f.getLsbD 6
  let sf := f.getLsbD 7; let of := f.getLsbD 11
  match cc.toNat with
  | 0 => of | 1 => !of | 2 => cf | 3 => !cf | 4 => zf | 5 => !zf
  | 6 => cf || zf | 7 => !cf && !zf | 8 => sf | 9 => !sf | 10 => pf | 11 => !pf
  | 12 => sf != of | 13 => sf == of | 14 => zf || sf != of | _ => !zf && sf == of

/-- The model's jcc condition is `ccHolds` of the opcode's low nibble. -/
theorem jcc_cond_run (op : BitVec 8) (ho1 : 0x80 ≤ op.toNat) (ho2 : op.toNat ≤ 0x8F)
    {σ : XState} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    (jcc_cmovcc_setcc_spec op).run σ = .ok (ccHolds (op.setWidth 4) f) σ := by
  have hop : op = 0x80#8 ∨ op = 0x81#8 ∨ op = 0x82#8 ∨ op = 0x83#8 ∨ op = 0x84#8 ∨ op = 0x85#8 ∨
      op = 0x86#8 ∨ op = 0x87#8 ∨ op = 0x88#8 ∨ op = 0x89#8 ∨ op = 0x8A#8 ∨ op = 0x8B#8 ∨
      op = 0x8C#8 ∨ op = 0x8D#8 ∨ op = 0x8E#8 ∨ op = 0x8F#8 := by bv_omega
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp +decide [jcc_cmovcc_setcc_spec, run_map, readReg_run hf, ccHolds, _get_rflagsbits_cf,
    _get_rflagsbits_pf, _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of,
    extractLsb_eq_ofBool, -BitVec.getLsbD_eq_getElem] <;>
  cases f.getLsbD 6 <;> cases f.getLsbD 7 <;> cases f.getLsbD 11 <;> rfl

/-- `jcc_step` with the condition evaluated: the branch is taken iff `ccHolds` holds. -/
theorem jcc_step_cc {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 6, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0x0F#8) {op : BitVec 8}
    (hb1 : σ.mem[memKey (pc + 1#64)]? = some op) (ho1 : 0x80 ≤ op.toNat) (ho2 : op.toNat ≤ 0x8F)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + 2#64 + BitVec.ofNat 64 k)]? = some (f k))
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    (htgt : ccHolds (op.setWidth 4) fl = true →
      Canonical (pc + 6#64 + (rbAcc 4 f 4).signExtend 64)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (σ.regs.insert .rip (if ccHolds (op.setWidth 4) fl
          then pc + 6#64 + (rbAcc 4 f 4).signExtend 64 else pc + 6#64)) } :=
  jcc_step h hrip hc hb0 hb1 ho1 ho2 f himm (jcc_cond_run op ho1 ho2 hf) htgt

end KrakenRefinement.Model
