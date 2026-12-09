import KrakenRefinement.Sim.Lib.AddrAny
import KrakenRefinement.Sim.Forms.Sse.MoveMem
import KrakenRefinement.Sim.Forms.MemSrc.Mulx

/-!
# Stage S7: the encoder side of the bridge under `Enc.encX` (legacy SSE and VEX)

`enc_gshape` (`Sim/Lib/AddrAny.lean`) reads the bytes of a scalar form through `Enc.encodeAt`.
The legacy SSE and VEX forms go through `Enc.sseForms` and `Enc.vexForms` instead; these are
the same operand bytes after a different head:

* `enc_sseMemAny`: `pre [REX] 0F opc` + the operand (`GShape`), for every `AddrExpr` (the
  register-base case is `Sse.enc_sseMem`);
* `enc_vexMemAny`: `VEX(R̄ X̄ B̄ map W v̄vvv L pp) opc` + the operand, with VEX.X the index's high
  bit and VEX.B the base register's (0 for `rip` and for no base), so a base-less operand with
  an r8-r15 index takes the three-byte prefix (the register-base case is
  `MemSrc.enc_vexMemG`);
* `ff_one1`: `firstFit` on the one candidate the `rip` and base-less operands have (a 4-byte
  displacement, no choice).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny

/-- `firstFit` on one candidate `H ++ mb :: S ++ disp32 ++ tl`. -/
theorem ff_one1 {L : Labels} {a : Int64} {H : List UInt8} {mb : UInt8} {S : List UInt8}
    {e : ConstExpr} {ok : Int → Bool} {tl : List Enc.Piece} {bs : List UInt8}
    (hf : Enc.firstFit L a
      [Enc.lits H ++ (Enc.Piece.lit mb :: (Enc.lits S ++ [.num e 4 ok])) ++ tl] = some bs) :
    ∃ T, (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      bs = H ++ mb :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ ok v = true := by
  obtain ⟨c, hc, hres⟩ := firstFit_mem hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  obtain ⟨D, T, hD, hT, hbs⟩ := resolve_form hres
  refine ⟨T, hT, ?_⟩
  intro v
  simp only [List.mapM_cons, List.mapM_nil, pieceRes] at hD
  split at hD
  · simp at hD; subst hD; exact ⟨hbs, by assumption⟩
  · simp at hD

/-- The bytes of a legacy SSE form `pre [REX] 0F opc /r tl` with any memory operand. -/
theorem enc_sseMemAny {L : Labels} {ad : Int64} {pre : List UInt8} {opc : UInt8} {reg : Nat}
    {ch : Enc.Choice} {A : AddrExpr} {tl : List Enc.Piece} {bs : List UInt8}
    (he : (Enc.memMod .W64 ch A >>= fun m =>
      Enc.sseForms pre opc reg m [tl]) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ ∃ rx T,
      Enc.rex false (decide (8 ≤ reg)) (ixX A.idx) (baseB A) false false = some rx ∧
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L ad (pre ++ rx ++ [0x0f, opc]) reg A T bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    obtain ⟨hok, rx, T, hr, hT, hs⟩ := Sse.enc_sseMem he
    exact ⟨⟨hok, fun h => by cases h⟩, rx, T, hr, hT, hs⟩
  | some .rip =>
    cases ix with
    | some ai => simp [Enc.memMod] at he
    | none =>
      rw [memMod_rip] at he
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.sseForms, Enc.withModRM,
        Bool.or_false] at he
      cases hr : Enc.rex false (decide (8 ≤ reg)) false false false false with
      | none => simp [hr] at he
      | some rx =>
        simp only [hr, Option.bind_some, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.map_cons, List.map_nil, List.append_nil] at he
        obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := pre ++ rx ++ [0x0f, opc]) (S := []) he
        exact ⟨⟨trivial, fun _ => rfl⟩, rx, T, hr, hT, by simpa [GShape] using hs, hv⟩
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
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.sseForms, Enc.withModRM,
      Bool.or_false] at he
    cases hr : Enc.rex false (decide (8 ≤ reg)) (ixX ix) false false false with
    | none => simp [hr] at he
    | some rx =>
      simp only [hr, Option.bind_some, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.map_cons, List.map_nil, List.append_nil] at he
      obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := pre ++ rx ++ [0x0f, opc]) (S := [sibN ix]) he
      refine ⟨⟨hok, fun h => by cases h⟩, rx, T, hr, hT, by simpa [GShape] using hs, ?_⟩
      simpa [Enc.dispFits, Enc.dispVal] using hv

/-- The bytes of `VEX.map.W.vvvv.L.pp opc /r` with `reg` in ModRM.reg and any memory operand. -/
theorem enc_vexMemAny {L : Labels} {ad : Int64} {vh : Enc.VexHint} {map : Nat} {W : Bool}
    {vvvv : Nat} {l : Bool} {pp : Nat} {opc : UInt8} {reg : Nat} {ch : Enc.Choice}
    {A : AddrExpr} {bs : List UInt8}
    (he : (Enc.memMod .W64 ch A >>= fun m =>
      some (Enc.vexForms vh map W vvvv l pp opc reg m)) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ GShape L ad (Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) map W
      vvvv l pp ++ [opc]) reg A [] bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    obtain ⟨hok, hs⟩ := MemSrc.enc_vexMemG he
    exact ⟨⟨hok, fun h => by cases h⟩, hs⟩
  | some .rip =>
    cases ix with
    | some ai => simp [Enc.memMod] at he
    | none =>
      rw [memMod_rip] at he
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.vexForms] at he
      obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) false false
        map W vvvv l pp ++ [opc]) (S := []) (tl := []) he
      obtain rfl := tail_nil hT
      exact ⟨⟨trivial, fun _ => rfl⟩, hs, hv⟩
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
      map W vvvv l pp ++ [opc]) (S := [sibN ix]) (tl := []) he
    obtain rfl := tail_nil hT
    refine ⟨⟨hok, fun h => by cases h⟩, hs, ?_⟩
    simpa [Enc.dispFits, Enc.dispVal] using hv

end KrakenRefinement.Sim.AddrAny
