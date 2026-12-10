import KrakenRefinement.Manual.Sim.Common
import KrakenRefinement.Sim.Forms.Vex.Fields

/-!
# Stage U2: `decodeM` on the encoder's VEX bytes

`decodeM_vex`: on the bytes `Enc.vexPrefix … ++ [opc, ModRM] ++ tail` of a map-`0F` VEX form
with VEX.X̄ = 1 (no index register: every form here has register operands), `decodeM` reaches
`decodeVexBody` with the prefix's fields. The field lemmas are checked by `decide` over the
finitely many parameter values, as `Sim/Forms/Vex/Fields.lean` checks the model's getters.
-/

open KrakenRefinement.Sim.Vex

namespace KrakenRefinement.Manual

theorem vex2b_dec (r l : Bool) (v pp : Nat) (hv : v < 16) (hp : pp < 4) :
    (!(vex2b r v l pp).toBitVec.getLsbD 7) = r ∧ (vex2b r v l pp).toBitVec.getLsbD 2 = l ∧
    (vex2b r v l pp).toBitVec.extractLsb' 3 4 = BitVec.ofNat 4 (15 - v) ∧
    (vex2b r v l pp).toBitVec.extractLsb' 0 2 = BitVec.ofNat 2 pp := by
  obtain ⟨v, rfl⟩ : ∃ v' : Fin 16, v'.val = v := ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 4, q.val = pp := ⟨⟨pp, hp⟩, rfl⟩
  revert r l v q; decide

theorem vex3b1_dec (r x b : Bool) :
    (vex3b1 r x b 1).toBitVec.extractLsb' 0 5 = 1 ∧ (vex3b1 r x b 1).toBitVec.getLsbD 6 = !x ∧
    (!(vex3b1 r x b 1).toBitVec.getLsbD 7) = r ∧ (!(vex3b1 r x b 1).toBitVec.getLsbD 5) = b := by
  revert r x b; decide

theorem vex3b2_dec (w l : Bool) (v pp : Nat) (hv : v < 16) (hp : pp < 4) :
    (vex3b2 w v l pp).toBitVec.getLsbD 7 = w ∧ (vex3b2 w v l pp).toBitVec.getLsbD 2 = l ∧
    (vex3b2 w v l pp).toBitVec.extractLsb' 3 4 = BitVec.ofNat 4 (15 - v) ∧
    (vex3b2 w v l pp).toBitVec.extractLsb' 0 2 = BitVec.ofNat 2 pp := by
  obtain ⟨v, rfl⟩ : ∃ v' : Fin 16, v'.val = v := ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 4, q.val = pp := ⟨⟨pp, hp⟩, rfl⟩
  revert w l v q; decide

/-- ModRM with mod = 11: the fields, and the register numbers with their extension bit. -/
theorem modrm_dec (reg rm : Nat) (hr : reg < 16) (hm : rm < 16) :
    modOf (Enc.modrm 3 reg rm).toBitVec = 3 ∧
    regOf (Enc.modrm 3 reg rm).toBitVec = BitVec.ofNat 3 reg ∧
    regNum false (decide (8 ≤ reg)) (regOf (Enc.modrm 3 reg rm).toBitVec) = BitVec.ofNat 5 reg ∧
    regNum false (decide (8 ≤ rm)) (rmOf (Enc.modrm 3 reg rm).toBitVec) = BitVec.ofNat 5 rm := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 16, a.val = reg := ⟨⟨reg, hr⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin 16, b.val = rm := ⟨⟨rm, hm⟩, rfl⟩
  revert a b; decide

/-- VEX.vvvv, un-inverted. -/
theorem vvvv_dec (v : Nat) (hv : v < 16) :
    (0#1 ++ ~~~(BitVec.ofNat 4 (15 - v)) : BitVec 5) = BitVec.ofNat 5 v := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 16, a.val = v := ⟨⟨v, hv⟩, rfl⟩
  revert a; decide

/-- `decodeM` on a map-`0F` VEX prefix with X̄ = 1 reaches `decodeVexBody` with its fields; the
opcode is at `P`, after the two- or three-byte prefix. -/
theorem decodeM_vex {b : Nat → Option (BitVec 8)} {vex3 r bb w l : Bool} {v pp : Nat}
    (hv : v < 16) (hp : pp < 4) {opc mb : UInt8} {tail bs : List UInt8}
    (hbs : bs = Enc.vexPrefix vex3 r false bb 1 w v l pp ++ [opc, mb] ++ tail)
    (hb : ∀ j (hj : j < bs.length), b j = some (bs[j]).toBitVec) :
    ∃ P, (P = 2 ∨ P = 3) ∧ bs.length = P + 2 + tail.length ∧
      decodeM b = decodeVexBody b r bb w l (BitVec.ofNat 4 (15 - v)) (BitVec.ofNat 2 pp) P := by
  rw [vexPrefix_eq] at hbs
  split at hbs
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨-, -⟩, -⟩, rfl⟩, rfl⟩ := hcond
    subst hbs
    obtain ⟨f1, f2, f3, f4⟩ := vex2b_dec r l v pp hv hp
    refine ⟨2, .inl rfl, by simp; omega, ?_⟩
    have h0 := hb 0 (by simp)
    have h1 := hb 1 (by simp)
    simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    simp only [decodeM, decodeVex, h0, h1, Option.bind_eq_bind, Option.bind_some, f1, f2, f3, f4]
    simp +decide
  · subst hbs
    obtain ⟨g1, g2, g3, g4⟩ := vex3b1_dec r false bb
    obtain ⟨c1, c2, c3, c4⟩ := vex3b2_dec w l v pp hv hp
    refine ⟨3, .inr rfl, by simp; omega, ?_⟩
    have h0 := hb 0 (by simp)
    have h1 := hb 1 (by simp)
    have h2 := hb 2 (by simp)
    simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    simp only [decodeM, decodeVex, h0, h1, h2, Option.bind_eq_bind, Option.bind_some, g1, g2, g3,
      g4, c1, c2, c3, c4]
    simp +decide [guard]

end KrakenRefinement.Manual
