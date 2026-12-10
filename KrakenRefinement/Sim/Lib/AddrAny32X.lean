import KrakenRefinement.Sim.Lib.AddrAny32
import KrakenRefinement.Sim.Forms.AddrAny.EncX

/-!
# Stage T2 (item 3): the encoder side under `Enc.encX` at address size 32

`enc_sseMemAny`/`enc_vexMemAny` (`Sim/Forms/AddrAny/EncX.lean`) at address size 32: the legacy
SSE and VEX forms put the `67` of `Enc.memMod .W32` first (`m.addrPre`), then their head, then the
operand bytes of S7's `enc_gshape32` (the address-64 `GShape` of the operand with its
address-size-32 displacement literal, `dispA32`):

* `memMod32_ff`: `firstFit` over any head `H` and the body of `Enc.memMod .W32 ch A`: the fields
  of the `Mod` (`67`, X̄ from the index, B̄ from the base register, no REX constraint) and the
  `GShape` of `dispA32 A`; `rip` is refused (eip-relative has no encoding);
* `enc_sseMemAny32`: `67 pre [REX] 0F opc` + the operand;
* `enc_vexMemAny32`: `67 VEX(…) opc` + the operand.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Sim.AddrAny

/-- The fields and the operand bytes of any `Enc.memMod .W32` form with head `H` and tail `tl`. -/
theorem memMod32_ff {L : Labels} {ad : Int64} {ch : Enc.Choice} {A : AddrExpr} {m : Enc.Mod}
    (hm : Enc.memMod .W32 ch A = some m) {H : List UInt8} {reg : Nat} {tl : List Enc.Piece}
    {bs : List UInt8}
    (hf : Enc.firstFit L ad ((m.body reg).flatMap fun body =>
      [tl].map fun t => Enc.lits H ++ body ++ t) = some bs) :
    AOk A ∧ A.base ≠ some .rip ∧ m.x = ixX A.idx ∧ m.b = baseB A ∧ m.addrPre = [0x67] ∧
      m.needRex = false ∧ m.noRex = false ∧ ∃ T,
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L ad H reg
        (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) T bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    have key : ∀ X, Enc.memMod .W32 ch ⟨some (.reg b), ix, e⟩ =
        some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [0x67] fun r =>
          (Enc.dispCands .W32 ch (Enc.regNum b % 8 != 5) e).map fun y =>
            Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
        X = ixX ix → IxOk ix → AOk ⟨some (.reg b), ix, e⟩ ∧
          (⟨some (.reg b), ix, e⟩ : AddrExpr).base ≠ some .rip ∧ m.x = ixX ix ∧
          m.b = baseB ⟨some (.reg b), ix, e⟩ ∧ m.addrPre = [0x67] ∧ m.needRex = false ∧
          m.noRex = false ∧ ∃ T,
          (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
          GShape L ad H reg (dispA32 ⟨some (.reg b), ix, e⟩
            (@ConstExpr.interp! L e ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) T bs := by
      intro X hmm hX hok
      subst hX
      rw [hm] at hmm
      cases hmm
      obtain ⟨T, hT, hc⟩ := ff_shape32 (tl := tl) hf
      refine ⟨⟨hok, fun h => by cases h⟩, by simp, rfl, rfl, rfl, rfl, rfl, T, hT, ?_⟩
      show AShape L ad H reg b ix _ T bs
      unfold AShape CShape
      simp only [dispA32, dispE_toInt]
      rcases hc with ⟨h1, h2, h3⟩ | hc | hc
      · exact Or.inl ⟨h1, h2, by simpa using h3⟩
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
    cases ix with
    | none => exact key _ (memMod32_bd _ _ _) rfl trivial
    | some ai =>
      obtain ⟨x, s⟩ := ai
      by_cases hx : x = .rsp
      · subst hx; simp [Enc.memMod] at hm
      · exact key _ (memMod32_bi _ _ _ _ _ hx) rfl hx
  | some .rip =>
    cases ix <;> simp [Enc.memMod, show (Width.W32 != Width.W64) = true from rfl] at hm
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.memMod] at hm
        · exact hx
    rw [memMod32_nobase _ _ _ hok] at hm
    cases hm
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil] at hf
    obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := H) (S := [sibN ix]) hf
    refine ⟨⟨hok, fun h => by cases h⟩, by simp, rfl, rfl, rfl, rfl, rfl, T, hT, ?_⟩
    have hv' := dispVal32_range (@ConstExpr.interp! L e ⟨ad, ad + Int64.ofNat bs.length⟩).toInt
    refine ⟨?_, ?_⟩
    · simp only [dispA32, dispE_toInt, leBytes_dispVal32 _ (show 4 ≤ 4 by omega)]
      simpa using hs
    · simp only [dispA32, dispE_toInt]
      simpa [Enc.dispFits] using hv

/-- The bytes of a legacy SSE form `67 pre [REX] 0F opc /r tl` with any memory operand at address
size 32. -/
theorem enc_sseMemAny32 {L : Labels} {ad : Int64} {pre : List UInt8} {opc : UInt8} {reg : Nat}
    {ch : Enc.Choice} {A : AddrExpr} {tl : List Enc.Piece} {bs : List UInt8}
    (he : (Enc.memMod .W32 ch A >>= fun m =>
      Enc.sseForms pre opc reg m [tl]) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ A.base ≠ some .rip ∧ ∃ rx T,
      Enc.rex false (decide (8 ≤ reg)) (ixX A.idx) (baseB A) false false = some rx ∧
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L ad ([0x67] ++ pre ++ rx ++ [0x0f, opc]) reg
        (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) T bs := by
  cases hm : Enc.memMod .W32 ch A with
  | none => simp [hm] at he
  | some m =>
    simp only [hm, Option.bind_eq_bind, Option.bind_some, Enc.sseForms, Enc.withModRM,
      Bool.false_or] at he
    cases hr : Enc.rex false (decide (8 ≤ reg)) m.x m.b m.needRex m.noRex with
    | none => simp [hr] at he
    | some rx =>
      simp only [hr, Option.bind_some] at he
      obtain ⟨hok, hnr, hx, hb, hpre, hn1, hn2, T, hT, hs⟩ := memMod32_ff hm he
      rw [hx, hb, hn1, hn2] at hr
      rw [hpre] at hs
      exact ⟨hok, hnr, rx, T, hr, hT, hs⟩

/-- The bytes of `67 VEX.map.W.vvvv.L.pp opc /r` with `reg` in ModRM.reg and any memory operand at
address size 32. -/
theorem enc_vexMemAny32 {L : Labels} {ad : Int64} {vh : Enc.VexHint} {map : Nat} {W : Bool}
    {vvvv : Nat} {l : Bool} {pp : Nat} {opc : UInt8} {reg : Nat} {ch : Enc.Choice}
    {A : AddrExpr} {tl : List Enc.Piece} {bs : List UInt8}
    (he : (Enc.memMod .W32 ch A >>= fun m =>
      some (Enc.vexForms vh map W vvvv l pp opc reg m [tl])) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ A.base ≠ some .rip ∧ ∃ T,
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L ad ([0x67] ++ Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) map W
        vvvv l pp ++ [opc]) reg
        (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) T bs := by
  cases hm : Enc.memMod .W32 ch A with
  | none => simp [hm] at he
  | some m =>
    simp only [hm, Option.bind_eq_bind, Option.bind_some, Enc.vexForms] at he
    obtain ⟨hok, hnr, hx, hb, hpre, -, -, T, hT, hs⟩ := memMod32_ff hm he
    rw [hx, hb, hpre] at hs
    exact ⟨hok, hnr, T, hT, by simpa using hs⟩

end KrakenRefinement.Sim.AddrAny
