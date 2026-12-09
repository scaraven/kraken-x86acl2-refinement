import KrakenRefinement.Sim.Forms.Narrow.Regs
import KrakenRefinement.Model.Forms.Narrow.Exec

/-!
# Stage E8 (`Narrow`): encoder shapes and opcode facts of the register-register forms

* `BOp.base`, `egOpc`, `geOpc`: the opcode bytes. The E-G opcode `egOpc o w` puts the source in the
  ModRM `reg` field and the destination in `rm`; the G-E opcode `geOpc o w` the other way round.
  `test` has only the E-G opcodes (`84`/`85`), used in both directions.
* `enc_bop_rr`: the encoder's bytes for `op d, s` at width 8 or 16, for every hint: `pre REX opc
  ModRM` with `pre` the operand-size prefix (`66` at width 16) and the REX byte the two register
  codes ask for; without `swap` the E-G form, with `swap` the G-E form (`test`: E-G, swapped
  fields).
* `egOpc_facts`, `geOpc_facts`: the decode facts of these opcodes, their dispatch and the
  model's operation number.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Narrow

/-- The base opcode of an operation (`00 08 20 28 30 38`, `test`: `84`). -/
def BOp.base : BOp → Nat
  | .add => 0x00 | .or => 0x08 | .and => 0x20 | .sub => 0x28 | .xor => 0x30 | .cmp => 0x38
  | .test => 0x84

/-- The E-G opcode (`op r/m, reg`). -/
def egOpc (o : BOp) (w : Width) : UInt8 := UInt8.ofNat (if w = .W8 then o.base else o.base + 1)

/-- The G-E opcode (`op reg, r/m`). -/
def geOpc (o : BOp) (w : Width) : UInt8 :=
  UInt8.ofNat (if w = .W8 then o.base + 2 else o.base + 3)

theorem enc_bop_rr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : BOp) {w : Width}
    (hw : Narrow w) {aw : Width} {d s : Reg w} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (o.mk (.reg d) (.regOrMem (.reg s)))) = some bs) :
    (∃ rx, Enc.rex false (decide (8 ≤ (Enc.regCode s).num)) false
        (decide (8 ≤ (Enc.regCode d).num)) ((Enc.regCode s).needRex || (Enc.regCode d).needRex)
        ((Enc.regCode s).noRex || (Enc.regCode d).noRex) = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [egOpc o w] ++
        [Enc.modrm 3 (Enc.regCode s).num (Enc.regCode d).num]) ∨
    (∃ rx, Enc.rex false (decide (8 ≤ (Enc.regCode d).num)) false
        (decide (8 ≤ (Enc.regCode s).num)) ((Enc.regCode d).needRex || (Enc.regCode s).needRex)
        ((Enc.regCode d).noRex || (Enc.regCode s).noRex) = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [if o = .test then egOpc o w else geOpc o w] ++
        [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode s).num]) := by
  cases hsw : h.swap
  · left
    refine enc_rr ?_ he
    rcases hw with rfl | rfl <;> cases o <;>
      simp [Enc.encodeAt, Enc.operationForms, BOp.mk, Enc.aluOp, Enc.testOp, hsw, Enc.opsz,
        Enc.byteOr, egOpc, BOp.base]
  · right
    refine enc_rr ?_ he
    rcases hw with rfl | rfl <;> cases o <;>
      simp [Enc.encodeAt, Enc.operationForms, BOp.mk, Enc.aluOp, Enc.testOp, hsw, Enc.opsz,
        Enc.byteOr, egOpc, geOpc, BOp.base]

/-- The decode facts of an opcode of the batch. -/
structure OpFacts (op : UInt8) : Prop where
  code : get_one_byte_prefix_array_code op.toBitVec = 0
  nrex : (bits_of_int (ash_int (BitVec.toNatInt op.toBitVec) (-4)) 4 == 4#4) = false
  vex : (op.toBitVec == 0xC5#8 || op.toBitVec == 0xC4#8) = false
  evex : (op.toBitVec == 0x62#8) = false
  mp : one_byte_opcode_modr_m_p .Mode_64bit op.toBitVec = true

/-- The byte-operand flag of the handlers is the width. -/
def ByteFlag (op : UInt8) (w : Width) : Prop :=
  (0#1 == Sail.BitVec.truncate (0x01#8 &&& op.toBitVec) 1) = decide (w = .W8)

theorem egOpc_facts (o : BOp) {w : Width} (hw : Narrow w) :
    OpFacts (egOpc o w) ∧ IsEG (egOpc o w).toBitVec ∧ egNum (egOpc o w).toBitVec = o.n ∧
      ByteFlag (egOpc o w) w := by
  rcases hw with rfl | rfl <;> cases o <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsEG; decide,
      by decide, by unfold ByteFlag; decide⟩

theorem geOpc_facts (o : BOp) (ho : o ≠ .test) {w : Width} (hw : Narrow w) :
    OpFacts (geOpc o w) ∧ IsGE (geOpc o w).toBitVec ∧ geNum (geOpc o w).toBitVec = o.n ∧
      ByteFlag (geOpc o w) w := by
  rcases hw with rfl | rfl <;> cases o <;> first | exact absurd rfl ho |
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsGE; decide,
      by decide, by unfold ByteFlag; decide⟩

end KrakenRefinement.Sim.Narrow
