import KrakenRefinement.Model.Lib.Vex
import KrakenRefinement.Encoder.Vex

/-!
# The encoder's VEX prefix bytes, decoded by the model

`Enc.vexPrefix` (`Encoder/Vex.lean`) emits `C5 b1` or `C4 b1 b2`. These lemmas give the fields
the model's getters read from those bytes (`dec2`, `dec3`, `Model/Lib/Vex.lean`) in terms of the
encoder's parameters, and the bits of the REX value the handlers rebuild (`rex_bits`). All are
checked by `decide` over the finitely many parameter values.
-/

open Sail Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Vex

namespace KrakenRefinement.Sim.Vex

/-- The second byte of `C5`. -/
def vex2b (r : Bool) (vvvv : Nat) (l : Bool) (pp : Nat) : UInt8 :=
  UInt8.ofNat ((if r then 0 else 0x80) + (15 - vvvv % 16) * 8 + ((if l then 4 else 0) + pp))

/-- The second byte of `C4`. -/
def vex3b1 (r x b : Bool) (map : Nat) : UInt8 :=
  UInt8.ofNat ((if r then 0 else 0x80) + (if x then 0 else 0x40) + (if b then 0 else 0x20) + map)

/-- The third byte of `C4`. -/
def vex3b2 (w : Bool) (vvvv : Nat) (l : Bool) (pp : Nat) : UInt8 :=
  UInt8.ofNat ((if w then 0x80 else 0) + (15 - vvvv % 16) * 8 + ((if l then 4 else 0) + pp))

theorem vexPrefix_eq (vex3 r x b : Bool) (map : Nat) (w : Bool) (vvvv : Nat) (l : Bool)
    (pp : Nat) :
    Enc.vexPrefix vex3 r x b map w vvvv l pp =
      if (!vex3 && map == 1 && !x && !b && !w) = true then [0xc5, vex2b r vvvv l pp]
      else [0xc4, vex3b1 r x b map, vex3b2 w vvvv l pp] := rfl

/-- A Boolean as a one-bit vector. -/
def vbit (c : Bool) : BitVec 1 := if c then 1#1 else 0#1

theorem vex2b_fields (r l : Bool) (vvvv pp : Nat) (hv : vvvv < 16) (hp : pp < 4) :
    let d := dec2 (vex2b r vvvv l pp).toBitVec
    d.r = vbit (!r) ∧ d.x = 1#1 ∧ d.b = 1#1 ∧ d.w = 0#1 ∧ d.vvvv = BitVec.ofNat 4 (15 - vvvv) ∧
      d.l = vbit l ∧ d.pp = BitVec.ofNat 2 pp := by
  obtain ⟨v, rfl⟩ : ∃ v : Fin 16, v.val = vvvv := ⟨⟨vvvv, hv⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 4, q.val = pp := ⟨⟨pp, hp⟩, rfl⟩
  revert r l v q; decide

theorem vex3b_fields (r x b w l : Bool) (map vvvv pp : Nat) (hm : map = 1 ∨ map = 2)
    (hv : vvvv < 16) (hp : pp < 4) :
    let d := dec3 (vex3b1 r x b map).toBitVec (vex3b2 w vvvv l pp).toBitVec
    _get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = BitVec.ofNat 5 map ∧
    d.r = vbit (!r) ∧ d.x = vbit (!x) ∧ d.b = vbit (!b) ∧ d.w = vbit w ∧
      d.vvvv = BitVec.ofNat 4 (15 - vvvv) ∧ d.l = vbit l ∧ d.pp = BitVec.ofNat 2 pp := by
  obtain ⟨v, rfl⟩ : ∃ v : Fin 16, v.val = vvvv := ⟨⟨vvvv, hv⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 4, q.val = pp := ⟨⟨pp, hp⟩, rfl⟩
  have h1 : ∀ r x b : Bool, ∀ m : Fin 3, m.val = 1 ∨ m.val = 2 →
      _get_vex3_byte1_m_mmmm (vex3b1 r x b m.val).toBitVec = BitVec.ofNat 5 m.val ∧
      _get_vex3_byte1_r (vex3b1 r x b m.val).toBitVec = vbit (!r) ∧
      _get_vex3_byte1_x (vex3b1 r x b m.val).toBitVec = vbit (!x) ∧
      _get_vex3_byte1_b (vex3b1 r x b m.val).toBitVec = vbit (!b) := by decide
  have h2 : ∀ w l : Bool, ∀ v : Fin 16, ∀ q : Fin 4,
      _get_vex3_byte2_w (vex3b2 w v.val l q.val).toBitVec = vbit w ∧
      _get_vex3_byte2_vvvv (vex3b2 w v.val l q.val).toBitVec = BitVec.ofNat 4 (15 - v.val) ∧
      _get_vex3_byte2_l (vex3b2 w v.val l q.val).toBitVec = vbit l ∧
      _get_vex3_byte2_pp (vex3b2 w v.val l q.val).toBitVec = BitVec.ofNat 2 q.val := by decide
  obtain ⟨m, rfl⟩ : ∃ m : Fin 3, m.val = map := ⟨⟨map, by omega⟩, rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := h1 r x b m hm
  obtain ⟨c1, c2, c3, c4⟩ := h2 w l v q
  exact ⟨a1, a2, a3, a4, c1, c2, c3, c4⟩

/-- The bits of the REX value the handlers rebuild from the decoded fields. -/
theorem rex_bits (d : VexDec) :
    logbitp_bits 3 (bits_of_int d.rex 8) = (d.w == 1#1) ∧
    logbitp_bits 2 (bits_of_int d.rex 8) = (d.r == 0#1) ∧
    logbitp_bits 1 (bits_of_int d.rex 8) = (d.x == 0#1) ∧
    logbitp_bits 0 (bits_of_int d.rex 8) = (d.b == 0#1) := by
  obtain ⟨r, x, b, w, -, -, -⟩ := d
  simp only [VexDec.rex]
  rcases l_cases r with rfl | rfl <;> rcases l_cases x with rfl | rfl <;>
    rcases l_cases b with rfl | rfl <;> rcases l_cases w with rfl | rfl <;> decide +revert

end KrakenRefinement.Sim.Vex
