import KrakenRefinement.Sim.Lib.AddrAny
import KrakenRefinement.Sim.Forms.MemSrc.ImulRmi

/-!
# Stage S7 library: memory forms with a short and a long immediate, for every operand

`enc_gshape_imm` is `enc_ashape_imm` (`Sim/Forms/MemSrc/ImulRmi.lean`) for every address-size-64
operand: the encoder's bytes are a `GShape` with one of the two opcodes and tails.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.MemSrc

namespace KrakenRefinement.Sim.AddrAny

/-- A one-candidate ModRM form resolved by `firstFit`. -/
theorem ff_one {L : Labels} {a : Int64} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode}
    {tl : List Enc.Piece} {m : Enc.Mod} {mb : UInt8} {S : List UInt8} {e : ConstExpr}
    {ok : Int → Bool} {cs : List (List Enc.Piece)} {bs : List UInt8}
    (hm : m.addrPre = [] ∧ m.needRex = false ∧ m.noRex = false)
    (hbody : m.body rc.num = [Enc.Piece.lit mb :: (Enc.lits S ++ [.num e 4 ok])])
    (hw : Enc.withModRM pre W rc m opc [tl] = some cs) (hf : Enc.firstFit L a cs = some bs) :
    ∃ rx T, Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex = some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      bs = (pre ++ rx ++ opc) ++ mb :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ ok v = true := by
  obtain ⟨h1, h2, h3⟩ := hm
  cases hr : Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex with
  | none => simp [Enc.withModRM, hr, h2, h3] at hw
  | some rx =>
    simp only [Enc.withModRM, h2, h3, Bool.or_false, hr, h1, List.nil_append, hbody,
      Option.bind_eq_bind, Option.bind_some, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, Option.some.injEq] at hw
    subst hw
    obtain ⟨c, hc, hres⟩ := firstFit_mem hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    obtain ⟨D, T, hD, hT, hbs⟩ := resolve_form hres
    refine ⟨rx, T, rfl, hT, ?_⟩
    intro v
    simp only [List.mapM_cons, List.mapM_nil, pieceRes] at hD
    split at hD
    · simp at hD; subst hD; exact ⟨hbs, by assumption⟩
    · simp at hD

/-- The short/long immediate choice over a one-candidate ModRM form. -/
theorem enc_imm_one {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre : List UInt8} {W : Bool} {rc : Enc.RegCode} {o1 o2 : UInt8}
    {t1 t2 : Enc.Piece} {m : Enc.Mod} {mb : UInt8} {S : List UInt8} {e : ConstExpr}
    {ok : Int → Bool}
    (hm : m.addrPre = [] ∧ m.needRex = false ∧ m.noRex = false)
    (hbody : m.body rc.num = [Enc.Piece.lit mb :: (Enc.lits S ++ [.num e 4 ok])])
    (hop : Enc.encodeAt L a h i = (some m >>= fun m => do
      let s ← Enc.withModRM pre W rc m [o1] [[t1]]
      let l ← Enc.withModRM pre W rc m [o2] [[t2]]
      Enc.immChoice h.imm (some s) (some l)) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex = some rx ∧
      let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      ((([t1].mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
          bs = (pre ++ rx ++ [o1]) ++ mb :: (S ++ (Enc.leBytes v 4 ++ T))) ∨
        (([t2].mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
          bs = (pre ++ rx ++ [o2]) ++ mb :: (S ++ (Enc.leBytes v 4 ++ T)))) ∧ ok v = true := by
  simp only [Enc.encode, hop, Option.bind_eq_bind, Option.bind_some] at he
  cases hs : Enc.withModRM pre W rc m [o1] [[t1]] with
  | none => rw [hs] at he; simp at he
  | some s =>
  cases hl : Enc.withModRM pre W rc m [o2] [[t2]] with
  | none => rw [hs, hl] at he; simp at he
  | some l =>
  rw [hs, hl] at he
  simp only [Option.bind_some] at he
  cases hb : (Enc.immChoice h.imm (some s) (some l)).bind (Enc.firstFit L a) with
  | none => rw [hb] at he; cases he
  | some bs' =>
  rw [hb] at he
  simp only at he
  split at he
  · rename_i hlen
    cases he
    refine ⟨hlen.symm, ?_⟩
    have hpick : Enc.firstFit L a s = some bs ∨ Enc.firstFit L a l = some bs := by
      cases hc : h.imm <;> simp only [hc, Enc.immChoice, Option.getD_some,
        Option.bind_some] at hb
      · exact firstFit_append hb
      · exact .inl hb
      · exact .inr hb
    rcases hpick with hf | hf
    · obtain ⟨rx, T, hrx, hT, hbs, hv⟩ := ff_one hm hbody hs hf
      exact ⟨rx, T, hrx, .inl ⟨hT, hbs⟩, hv⟩
    · obtain ⟨rx, T, hrx, hT, hbs, hv⟩ := ff_one hm hbody hl hf
      exact ⟨rx, T, hrx, .inr ⟨hT, hbs⟩, hv⟩
  · cases he

/-- `enc_ashape_imm` for every address-size-64 operand. -/
theorem enc_gshape_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre : List UInt8} {W : Bool} {rc : Enc.RegCode} {o1 o2 : UInt8}
    {t1 t2 : Enc.Piece} {A : AddrExpr}
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W64 h.disp A >>= fun m => do
      let s ← Enc.withModRM pre W rc m [o1] [[t1]]
      let l ← Enc.withModRM pre W rc m [o2] [[t2]]
      Enc.immChoice h.imm (some s) (some l)) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    AOk A ∧ n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A) rc.needRex rc.noRex = some rx ∧
      ((([t1].mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
          GShape L a (pre ++ rx ++ [o1]) rc.num A T bs) ∨
        (([t2].mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
          GShape L a (pre ++ rx ++ [o2]) rc.num A T bs)) := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    obtain ⟨hok, hn, rx, T, hr, hs⟩ := enc_ashape_imm hop he
    exact ⟨⟨hok, fun h => by cases h⟩, hn, rx, T, hr, hs⟩
  | some .rip =>
    cases ix with
    | some ai => simp [Enc.encode, hop, Enc.memMod] at he
    | none =>
      rw [memMod_rip] at hop
      obtain ⟨hn, rx, T, hr, hs, hv⟩ := enc_imm_one (S := []) ⟨rfl, rfl, rfl⟩ rfl hop he
      refine ⟨⟨trivial, fun _ => rfl⟩, hn, rx, T, hr, ?_⟩
      rcases hs with ⟨hT, hb⟩ | ⟨hT, hb⟩
      · exact .inl ⟨hT, by simpa [GShape] using hb, hv⟩
      · exact .inr ⟨hT, by simpa [GShape] using hb, hv⟩
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.encode, hop, Enc.memMod] at he
        · exact hx
    rw [memMod_nobase _ _ _ hok] at hop
    obtain ⟨hn, rx, T, hr, hs, hv⟩ := enc_imm_one (S := [sibN ix]) ⟨rfl, rfl, rfl⟩ rfl hop he
    have hv' : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt := by
      simpa [Enc.dispFits, Enc.dispVal] using hv
    refine ⟨⟨hok, fun h => by cases h⟩, hn, rx, T, hr, ?_⟩
    rcases hs with ⟨hT, hb⟩ | ⟨hT, hb⟩
    · exact .inl ⟨hT, by simpa [GShape] using hb, hv'⟩
    · exact .inr ⟨hT, by simpa [GShape] using hb, hv'⟩

end KrakenRefinement.Sim.AddrAny
