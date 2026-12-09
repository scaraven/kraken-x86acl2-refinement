import KrakenRefinement.Sim.Forms.Addr32.Store
import KrakenRefinement.Model.Forms.Rep.Movs
import KrakenRefinement.Model.Forms.Rep.Decode

/-!
# String instructions: encoder bytes and their prefix vector (EXTEND-ABC §3.1, B-1)

`Enc.stringOp` emits `[67] legacy [48] op`: `67` at address size 32; `legacy` is `F3` (`rep`)
and `66` (16-bit operands), `F3` first under `Hint.repFirst`; `48` at 64-bit operands; `op` is the
byte opcode (`A4`/`AA`) at 8-bit operands and the next one otherwise.

* `psB`, `rxB`, `opB`: those bytes as model bytes;
* `enc_string`: the encoder's output is `psB ++ rxB ++ [opB]`;
* `psB_*`: the prefix vector after `psB` (`lck`, `seg`, `adr`, `rep`, `opr`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Rep

namespace KrakenRefinement.Sim.Rep

/-- The legacy prefixes of a string instruction. -/
def psB (aw w : Width) (rep rf : Bool) : List (BitVec 8) :=
  (if aw = .W32 then [0x67#8] else []) ++
    (let f3 : List (BitVec 8) := if rep then [0xF3#8] else []
     let pre : List (BitVec 8) := if w = .W16 then [0x66#8] else []
     if rf then f3 ++ pre else pre ++ f3)

/-- The REX byte of a string instruction. -/
def rxB (w : Width) : List (BitVec 8) := if w = .W64 then [0x48#8] else []

/-- The opcode byte of a string instruction with byte opcode `op8`. -/
def opB (op8 : BitVec 8) (w : Width) : BitVec 8 := if w = .W8 then op8 else op8 + 1

theorem enc_string {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw w : Width}
    (haw : aw = .W64 ∨ aw = .W32) {i : Instr} (rep : Bool) (op8 : Nat)
    (hi : ∀ L a h, Enc.encodeAt L a h i = Enc.stringOp op8 w aw h rep >>= Enc.firstFit L a)
    {bs : List UInt8} (he : Enc.encode L a n h i = some bs) :
    bs.map UInt8.toBitVec = psB aw w rep h.repFirst ++ rxB w ++ [opB (BitVec.ofNat 8 op8) w] := by
  simp only [Enc.encode, hi] at he
  rcases haw with rfl | rfl <;> cases w <;> cases rep <;> cases hrf : h.repFirst <;>
  · simp [Enc.stringOp, Enc.opsz, Enc.rex, Enc.byteOr, Enc.lits, Enc.firstFit, Enc.resolve,
      Enc.Piece.len, hrf] at he
    obtain ⟨-, rfl⟩ := he
    simp [psB, rxB, opB]
    all_goals rfl

theorem psB_mem (aw w : Width) (rep rf : Bool) :
    ∀ b ∈ psB aw w rep rf, b = 0x66#8 ∨ b = 0x67#8 ∨ b = 0xF3#8 := by
  cases aw <;> cases w <;> cases rep <;> cases rf <;> decide

theorem psB_len (aw w : Width) (rep rf : Bool) : (psB aw w rep rf).length ≤ 3 := by
  cases aw <;> cases w <;> cases rep <;> cases rf <;> decide

theorem rxB_cases (w : Width) : rxB w = [] ∨ rxB w = [0x48#8] := by
  cases w <;> simp [rxB]

/-- The prefix vector after the legacy prefixes of a string instruction. -/
theorem psB_fold (aw w : Width) (rep rf : Bool) :
    let pf := (psB aw w rep rf).foldl legUpd 0#52
    _get_prefixes_lck pf = 0#8 ∧ _get_prefixes_seg pf = 0#8 ∧
      _get_prefixes_adr pf = (if aw = .W32 then 0x67#8 else 0#8) ∧
      _get_prefixes_rep pf = (if rep then 0xF3#8 else 0#8) ∧
      _get_prefixes_opr pf = (if w = .W16 then 0x66#8 else 0#8) := by
  cases aw <;> cases w <;> cases rep <;> cases rf <;> decide

end KrakenRefinement.Sim.Rep
