import KrakenRefinement.Sim.Forms.AddrAny.EncX

/-!
# Stage T2: the VEX memory encoding with a tail (the immediate of `rorx`)

`enc_vexMemAnyT` is S7's `enc_vexMemAny` (and S5's `MemSrc.enc_vexMemG` for a base register) with
the candidate tail `tl` after the operand bytes, as `enc_sseMemAny` has for the legacy SSE forms:
`VEX(R̄ X̄ B̄ map W v̄vvv L pp) opc` + the operand + the resolved tail `T`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.VexA

/-- The bytes of `VEX.map.W.vvvv.L.pp opc /r tl` with `reg` in ModRM.reg and any memory
operand. -/
theorem enc_vexMemAnyT {L : Labels} {ad : Int64} {vh : Enc.VexHint} {map : Nat} {W : Bool}
    {vvvv : Nat} {l : Bool} {pp : Nat} {opc : UInt8} {reg : Nat} {ch : Enc.Choice}
    {A : AddrExpr} {tl : List Enc.Piece} {bs : List UInt8}
    (he : (Enc.memMod .W64 ch A >>= fun m =>
      some (Enc.vexForms vh map W vvvv l pp opc reg m [tl])) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ ∃ T, (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten =
      some T ∧ GShape L ad (Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) map W
        vvvv l pp ++ [opc]) reg A T bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    have key : ∀ X, Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ =
        some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
          (Enc.dispCands .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
            Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
        X = ixX ix → ∃ T, (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map
          List.flatten = some T ∧ AShape L ad (Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX ix)
          (decide (8 ≤ Enc.regNum b)) map W vvvv l pp ++ [opc]) reg b ix e T bs := by
      intro X hm hX
      subst hX
      rw [hm] at he
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.vexForms, List.nil_append] at he
      obtain ⟨T, hT, hc⟩ := ff_shape he
      refine ⟨T, hT, ?_⟩
      unfold AShape CShape
      rcases hc with ⟨h1, h2, h3⟩ | hc | hc
      · exact Or.inl ⟨h1, h2, by simpa using h3⟩
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
    cases ix with
    | none =>
      obtain ⟨T, hT, hs⟩ := key _ (memMod_bd _ _ _) rfl
      exact ⟨⟨trivial, fun h => by cases h⟩, T, hT, hs⟩
    | some ai =>
      obtain ⟨x, s⟩ := ai
      by_cases hx : x = .rsp
      · subst hx; simp [Enc.memMod] at he
      · obtain ⟨T, hT, hs⟩ := key _ (memMod_bi _ _ _ _ _ hx) rfl
        exact ⟨⟨hx, fun h => by cases h⟩, T, hT, hs⟩
  | some .rip =>
    cases ix with
    | some ai => simp [Enc.memMod] at he
    | none =>
      rw [memMod_rip] at he
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.vexForms] at he
      obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) false false
        map W vvvv l pp ++ [opc]) (S := []) (tl := tl) (by simpa [Enc.lits] using he)
      exact ⟨⟨trivial, fun _ => rfl⟩, T, hT, hs, hv⟩
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.memMod] at he
        · exact hx
    rw [memMod_nobase _ _ _ hok] at he
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.vexForms] at he
    obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX ix) false
      map W vvvv l pp ++ [opc]) (S := [sibN ix]) (tl := tl) (by simpa [Enc.lits] using he)
    refine ⟨⟨hok, fun h => by cases h⟩, T, hT, hs, ?_⟩
    simpa [Enc.dispFits, Enc.dispVal] using hv

end KrakenRefinement.Sim.VexA
