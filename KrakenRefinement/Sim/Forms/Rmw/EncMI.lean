import KrakenRefinement.Sim.Forms.Rmw.Enc
import KrakenRefinement.Sim.Forms.NarrowRI.Enc

/-!
# Stage S4: encoder shape of `op [m], imm`

`enc_bop_mi`: the bytes the encoder emits for `op [b + ix + e], imm` (`op` in `BOp`, any width,
any hint) are `pre REX opc ModRM(/digit) [SIB] [disp] imm` (`AShape`), where either
* `opc` is `giOpc o w` (`80`/`81`, `test`: `F6`/`F7`) and the immediate has `fsz w` bytes
  (1, 2, 4, 4), or
* `op` is not `test`, the width is not 8, `opc` is `83` and the immediate is one byte;
and the immediate's value `v`, read at `8 * isz` bits and sign-extended to the width, is `v` at
the width (`MiOk`): the encoder admits only such values (`immFull`, `immS8`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- The byte count of the full-width immediate (`immFull`). -/
def fsz : Width → Nat
  | .W8 => 1 | .W16 => 2 | .W32 => 4 | .W64 => 4

/-- The immediate forms of `op [m], imm` and what the encoder guarantees about the value. -/
def MiOk (o : BOp) (w : Width) (opc : UInt8) (isz : Nat) (v : Int) : Prop :=
  (opc = giOpc o w ∧ isz = fsz w ∧
    BitVec.ofInt w.bits (BitVec.ofInt (8 * isz) v).toInt = BitVec.ofInt w.bits v) ∨
  (o ≠ .test ∧ w ≠ .W8 ∧ opc = 0x83 ∧ isz = 1 ∧
    BitVec.ofInt w.bits (BitVec.ofInt 8 v).toInt = BitVec.ofInt w.bits v)

theorem firstFit_append (L : Labels) (a : Int64) :
    ∀ xs ys : List (List Enc.Piece),
      Enc.firstFit L a (xs ++ ys) = (Enc.firstFit L a xs).or (Enc.firstFit L a ys)
  | [], ys => by simp [Enc.firstFit]
  | x :: xs, ys => by simp [Enc.firstFit, firstFit_append L a xs ys, Option.or_assoc]

/-- `enc_ashape_ix` from the candidate list instead of the encoder. -/
theorem ff_ashape_ix {L : Labels} {a : Int64} {ch : Enc.Choice} {bs : List UInt8}
    {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr}
    (hff : (Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a = some bs) :
    IxOk ix ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX ix) (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex =
        some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L a (pre ++ rx ++ opc) rc.num b ix e T bs := by
  have key : ∀ {X : Bool}, (Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ =
      some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun reg =>
        (Enc.dispCands .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 reg (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2))) →
      ∃ rx T, Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex
          rc.noRex = some rx ∧
        (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
        AShape L a (pre ++ rx ++ opc) rc.num b ix e T bs := by
    intro X hm
    rw [hm] at hff
    cases hr : Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex
      with
    | none => simp [Enc.withModRM, hr] at hff
    | some rx =>
      simp only [Enc.withModRM, hr, Bool.or_false, Option.bind_eq_bind, Option.bind_some,
        List.nil_append] at hff
      refine ⟨rx, ?_⟩
      obtain ⟨T, hT, hc⟩ := ff_shape (H := pre ++ rx ++ opc) hff
      refine ⟨T, rfl, hT, ?_⟩
      unfold AShape CShape
      rcases hc with ⟨h1, h2, h3⟩ | hc | hc
      · exact Or.inl ⟨h1, h2, by simpa using h3⟩
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
  cases ix with
  | none => exact ⟨trivial, key (memMod_bd _ _ _)⟩
  | some ai =>
    obtain ⟨x, s⟩ := ai
    by_cases hx : x = .rsp
    · subst hx; simp [Enc.memMod] at hff
    · exact ⟨hx, key (memMod_bi _ _ _ _ _ hx)⟩

/-- The candidate lists of `op [m], imm` after the operand's `Mod`. -/
def miG (o : BOp) (w : Width) (ch : Enc.Choice) (m : Enc.Mod) (c : ConstExpr) :
    Option (List (List Enc.Piece)) :=
  if o = .test ∨ w = .W8 then
    Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [giOpc o w]
      [[Enc.immFull w c]]
  else do
    let s ← Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x83]
      [[Enc.immS8 w c]]
    let l ← Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x81]
      [[Enc.immFull w c]]
    Enc.immChoice ch (some s) (some l)

theorem forms_mi {L : Labels} {a : Int64} {h : Enc.Hint} (o : BOp) (w : Width) (b : Reg64)
    (ix : Option AddrIndex) (e c : ConstExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m => miG o w h.imm m c) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, BOp.mk, Enc.aluOp, Enc.testOp, Enc.opsz, Enc.byteOr,
      Enc.rmMod, miG, giOpc, BOp.digit]

theorem withModRM_some_iff {pre : List UInt8} {W : Bool} {rc : Enc.RegCode} {m : Enc.Mod}
    {o1 o2 : List UInt8} {t1 t2 : List (List Enc.Piece)} :
    (Enc.withModRM pre W rc m o1 t1).isSome = (Enc.withModRM pre W rc m o2 t2).isSome := by
  simp only [Enc.withModRM, Option.bind_eq_bind]
  cases Enc.rex W (decide (8 ≤ rc.num)) m.x m.b (rc.needRex || m.needRex) (rc.noRex || m.noRex) <;>
    rfl

/-- The two immediate forms, as candidate lists. -/
theorem enc_bop_mi_ff {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : BOp) (w : Width)
    (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) =
      some bs) :
    n = bs.length ∧ ∃ opc tl,
      ((opc = giOpc o w ∧ tl = Enc.immFull w c) ∨
        (o ≠ .test ∧ w ≠ .W8 ∧ opc = 0x83 ∧ tl = Enc.immS8 w c)) ∧
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [opc] [[tl]]) >>=
          Enc.firstFit L a = some bs := by
  simp only [Enc.encode, forms_mi] at he
  split at he
  · rename_i bs' hE
    split at he
    · rename_i hl
      cases he
      refine ⟨hl.symm, ?_⟩
      cases hm : Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ with
      | none => simp [hm] at hE
      | some m =>
        simp only [hm, Option.bind_eq_bind, Option.bind_some] at hE ⊢
        unfold miG at hE
        split at hE
        · exact ⟨_, _, .inl ⟨rfl, rfl⟩, hE⟩
        · rename_i hto
          have ht : o ≠ .test := fun h => hto (.inl h)
          have hw : w ≠ .W8 := fun h => hto (.inr h)
          cases hs : Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x83]
            [[Enc.immS8 w c]] with
          | none => simp [hs] at hE
          | some sl =>
            cases hl : Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x81]
              [[Enc.immFull w c]] with
            | none => simp [hs, hl] at hE
            | some ll =>
              simp only [hs, hl, Option.bind_eq_bind, Option.bind_some] at hE
              have hg : giOpc o w = 0x81 := by simp [giOpc, ht, hw]
              cases hch : h.imm <;> rw [hch] at hE <;>
                simp only [Enc.immChoice, Option.bind_some] at hE
              · rw [firstFit_append] at hE
                simp only [Option.getD_some] at hE
                cases hfs : Enc.firstFit L a sl with
                | some x =>
                  rw [hfs] at hE
                  exact ⟨_, _, .inr ⟨ht, hw, rfl, rfl⟩, by simpa [hs] using hfs.trans hE⟩
                | none =>
                  rw [hfs, Option.none_or] at hE
                  exact ⟨0x81, _, .inl ⟨hg.symm, rfl⟩, by simpa [hl] using hE⟩
              · exact ⟨_, _, .inr ⟨ht, hw, rfl, rfl⟩, by simpa [hs] using hE⟩
              · exact ⟨0x81, _, .inl ⟨hg.symm, rfl⟩, by simpa [hl] using hE⟩
    · cases he
  · cases he

end KrakenRefinement.Sim.Rmw
