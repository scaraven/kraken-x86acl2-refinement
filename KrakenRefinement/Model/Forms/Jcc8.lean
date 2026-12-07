import KrakenRefinement.Model.Forms.Jcc
import KrakenRefinement.Model.EffAddr

/-!
# Model step: `jcc rel8` (70..7F)

The short conditional branch. The encoder picks it under the default hint whenever the offset fits
in 8 bits (and always under `rel := .short`), so a jcc bridge needs it next to `jcc_step_cc`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

set_option maxRecDepth 4000 in
/-- The one-byte jcc opcodes 0x70..0x7F, for a symbolic opcode. -/
theorem dispatch_jcc8 (pm sr tr pf rex op modrm sib) (h1 : 0x70 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x7F) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_one_byte_jcc pm sr tr pf rex op modrm sib) := by
  have : op = 0x70#8 ∨ op = 0x71#8 ∨ op = 0x72#8 ∨ op = 0x73#8 ∨ op = 0x74#8 ∨ op = 0x75#8 ∨
      op = 0x76#8 ∨ op = 0x77#8 ∨ op = 0x78#8 ∨ op = 0x79#8 ∨ op = 0x7A#8 ∨ op = 0x7B#8 ∨
      op = 0x7C#8 ∨ op = 0x7D#8 ∨ op = 0x7E#8 ∨ op = 0x7F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

/-- The model's condition for a one-byte jcc opcode is `ccHolds` of its low nibble. -/
theorem jcc8_cond_run (op : BitVec 8) (ho1 : 0x70 ≤ op.toNat) (ho2 : op.toNat ≤ 0x7F)
    {σ : XState} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    (jcc_cmovcc_setcc_spec op).run σ = .ok (ccHolds (op.setWidth 4) f) σ := by
  have hop : op = 0x70#8 ∨ op = 0x71#8 ∨ op = 0x72#8 ∨ op = 0x73#8 ∨ op = 0x74#8 ∨ op = 0x75#8 ∨
      op = 0x76#8 ∨ op = 0x77#8 ∨ op = 0x78#8 ∨ op = 0x79#8 ∨ op = 0x7A#8 ∨ op = 0x7B#8 ∨
      op = 0x7C#8 ∨ op = 0x7D#8 ∨ op = 0x7E#8 ∨ op = 0x7F#8 := by bv_omega
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp +decide [jcc_cmovcc_setcc_spec, run_map, readReg_run hf, ccHolds, _get_rflagsbits_cf,
    _get_rflagsbits_pf, _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of,
    extractLsb_eq_ofBool, -BitVec.getLsbD_eq_getElem] <;>
  cases f.getLsbD 6 <;> cases f.getLsbD 7 <;> cases f.getLsbD 11 <;> rfl

/-- `jcc rel8` (70..7F): the branch is taken iff `ccHolds` holds; the target is the end of the
instruction plus the sign-extended byte. -/
theorem jcc8_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op) (ho1 : 0x70 ≤ op.toNat)
    (ho2 : op.toNat ≤ 0x7F) {d : BitVec 8} (hb1 : σ.mem[memKey (pc + 1#64)]? = some d)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    (htgt : ccHolds (op.setWidth 4) fl = true → Canonical (pc + 2#64 + d.signExtend 64)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (σ.regs.insert .rip (if ccHolds (op.setWidth 4) fl
          then pc + 2#64 + d.signExtend 64 else pc + 2#64)) } := by
  have hop : op = 0x70#8 ∨ op = 0x71#8 ∨ op = 0x72#8 ∨ op = 0x73#8 ∨ op = 0x74#8 ∨ op = 0x75#8 ∨
      op = 0x76#8 ∨ op = 0x77#8 ∨ op = 0x78#8 ∨ op = 0x79#8 ∨ op = 0x7A#8 ∨ op = 0x7B#8 ∨
      op = 0x7C#8 ∨ op = 0x7D#8 ∨ op = 0x7E#8 ∨ op = 0x7F#8 := by bv_omega
  have hpre : get_one_byte_prefix_array_code op = 0 ∧
      (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
      (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
      one_byte_opcode_modr_m_p .Mode_64bit op = false := by
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide
  obtain ⟨p1, p2, p3, p4, p5⟩ := hpre
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 p1 p2 p3 p4 p5,
    dispatch_jcc8 _ _ _ _ _ _ _ _ ho1 ho2]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc1 : Canonical (pc + 1#64) := hc 1 (by omega)
  have hc2 : Canonical (pc + 2#64) := hc 2 (by omega)
  have hlog := h.log_register_writes
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_one_byte_jcc, check_instruction_length_ok' 1 1#3 (by decide) hc0 hc2, is_some,
    jcc8_cond_run op ho1 ho2 hf]
  rw [show Sail.BitVec.signExtend ((pc + 1#64).setWidth 48) 64 = pc + 1#64 from hc1]
  cases hcc : ccHolds (op.setWidth 4) fl
  · simp only [Bool.false_eq_true, ↓reduceIte, run_bind,
      add_to_iptr_off σ pc 1 1 hc1 (by decide) hc2, Nat.reduceAdd]
    exact write_iptr_run hc2 hlog
  · have ht := htgt hcc
    have e : pc + 1#64 + BitVec.ofInt 64 (1 + d.toInt) = pc + 2#64 + d.signExtend 64 := by
      rw [BitVec.ofInt_add, show BitVec.ofInt 64 d.toInt = d.signExtend 64 from rfl,
        BitVec.add_assoc, ← BitVec.add_assoc 1#64, BitVec.add_assoc pc]
      rfl
    have hr : -(2 ^ 47 : Int) ≤ 1 + d.toInt ∧ 1 + d.toInt < 2 ^ 47 := by
      have := BitVec.toInt_lt (x := d); have := BitVec.le_toInt (x := d)
      constructor <;> omega
    simp only [↓reduceIte, run_bind, rime_size1_run h hrip hc1 hb1, Sail.BitVec.signExtend,
      BitVec.toInt_signExtend_of_le (show 8 ≤ 64 by omega), bits_of_int_eq,
      add_to_iptr_int_run σ (1 + d.toInt) hc1 hr (by rw [e]; exact ht), e]
    exact write_iptr_run ht hlog

end KrakenRefinement.Model
