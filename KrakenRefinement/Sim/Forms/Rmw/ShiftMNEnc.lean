import KrakenRefinement.Sim.Forms.Rmw.ShiftMEnc

/-!
# Stage S4: encoder shape of group 2 on `[m]` at every width

`enc_sop_mw`: `enc_sop_m` (`ShiftMEnc.lean`) without its width restriction. The opcode byte is
the byte form (`D2`, `D0`, `C0`) at width 8 and the full-width form (`D3`, `D1`, `C1`) otherwise
(`Enc.byteOr`); the rest of the shape is the same.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- The opcode byte (byte form at width 8, else full width) and the tail bytes of group 2 on
`[m]`. -/
def SCntW (w : Width) (L : Labels) (p : Std.Rco Int64) : ShiftCountExpr → UInt8 → List UInt8 →
    Prop
  | .cl, opc, T => opc = UInt8.ofNat (if w = .W8 then 0xD2 else 0xD3) ∧ T = []
  | .imm8 e, opc, T =>
      (opc = UInt8.ofNat (if w = .W8 then 0xD0 else 0xD1) ∧ T = [] ∧
        (@ConstExpr.interp! L e p).toInt = 1) ∨
      (opc = UInt8.ofNat (if w = .W8 then 0xC0 else 0xC1) ∧
        T = Enc.leBytes (@ConstExpr.interp! L e p).toInt 1 ∧
        Enc.inSU 8 (@ConstExpr.interp! L e p).toInt)

theorem enc_sop_mw {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : SOp) (w : Width)
    (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (c : ShiftCountExpr)
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c)) =
      some bs) :
    IxOk ix ∧ n = bs.length ∧ ∃ opc T rx,
      Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.digit o.digit).num)) (ixX ix)
        (decide (8 ≤ Enc.regNum b)) (Enc.digit o.digit).needRex (Enc.digit o.digit).noRex =
          some rx ∧
      AShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) (Enc.digit o.digit).num b ix e T bs ∧
      SCntW w L ⟨a, a + Int64.ofNat bs.length⟩ c opc T := by
  obtain ⟨hn, opc, tl, hc, hff⟩ := enc_sop_ff o w b ix e c he
  obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := ff_ashape_ix hff
  refine ⟨hok, hn, ?_⟩
  cases c with
  | cl =>
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, T, rx, hrex, hsh, rfl, tail_nil hT⟩
  | imm8 ce =>
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, hv⟩ := tail_num hT
      exact ⟨_, _, rx, hrex, hsh, .inl ⟨rfl, by simp [Enc.leBytes], by simpa using hv⟩⟩
    · obtain ⟨rfl, hv⟩ := tail_num hT
      exact ⟨_, _, rx, hrex, hsh, .inr ⟨rfl, rfl, hv⟩⟩

end KrakenRefinement.Sim.Rmw
