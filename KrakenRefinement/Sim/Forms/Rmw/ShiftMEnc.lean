import KrakenRefinement.Sim.Forms.Rmw.EncMI
import KrakenRefinement.Sim.Forms.Rmw.ShiftK

/-!
# Stage S4: encoder shape of group 2 on `[m]`

`enc_sop_m`: the bytes the encoder emits for `o [b + ix + e], count` (`o` in `SOp`, width 16, 32
or 64, any hint) are `pre REX opc ModRM(/digit) [SIB] [disp] tail` (`AShape`) with (`SCnt`)
* count `cl`: `opc = D3`, no tail;
* count `imm8 c`: either `opc = D1`, no tail and `c`'s value is 1, or `opc = C1` and the tail is
  `c`'s value as one byte, the value in `[-128, 256)`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- The candidate lists of group 2 on `[m]` after the operand's `Mod` (`Enc.shiftOp`). -/
def sopG (d : Nat) (w : Width) (ch : Enc.Choice) (m : Enc.Mod) :
    ShiftCountExpr → Option (List (List Enc.Piece))
  | .cl => Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit d) m (Enc.byteOr w 0xd2 0xd3)
      [[]]
  | .imm8 e => do
    let one ← Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit d) m
      (Enc.byteOr w 0xd0 0xd1) [[.num e 0 (· == 1)]]
    let ib ← Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit d) m
      (Enc.byteOr w 0xc0 0xc1) [[Enc.imm8 e]]
    Enc.immChoice ch (some one) (some ib)

theorem forms_sop {L : Labels} {a : Int64} {h : Enc.Hint} (o : SOp) (w : Width) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (c : ShiftCountExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c)) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m => sopG o.digit w h.imm m c) >>=
        Enc.firstFit L a := by
  cases o <;> cases c <;>
    simp [Enc.encodeAt, Enc.operationForms, SOp.mk, Enc.shiftOp, Enc.rmMod, sopG, SOp.digit]

/-- The encoder's opcode and tail for the count. -/
def SCnt (w : Width) : ShiftCountExpr → List UInt8 →
    List Enc.Piece → Prop
  | .cl, opc, tl => opc = Enc.byteOr w 0xd2 0xd3 ∧ tl = []
  | .imm8 e, opc, tl => (opc = Enc.byteOr w 0xd0 0xd1 ∧ tl = [.num e 0 (· == 1)]) ∨
      (opc = Enc.byteOr w 0xc0 0xc1 ∧ tl = [Enc.imm8 e])

/-- The forms of group 2 on `[m]`, as candidate lists. -/
theorem enc_sop_ff {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : SOp) (w : Width)
    (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (c : ShiftCountExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c)) =
      some bs) :
    n = bs.length ∧ ∃ opc tl, SCnt w c opc tl ∧
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m opc [tl]) >>=
          Enc.firstFit L a = some bs := by
  simp only [Enc.encode, forms_sop] at he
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
        cases c with
        | cl => exact ⟨_, _, ⟨rfl, rfl⟩, hE⟩
        | imm8 ce =>
          simp only [sopG] at hE
          cases hs : Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m
            (Enc.byteOr w 0xd0 0xd1) [[.num ce 0 (· == 1)]] with
          | none => simp [hs] at hE
          | some sl =>
            cases hl : Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m
              (Enc.byteOr w 0xc0 0xc1) [[Enc.imm8 ce]] with
            | none => simp [hs, hl] at hE
            | some ll =>
              simp only [hs, hl, Option.bind_eq_bind, Option.bind_some] at hE
              cases hch : h.imm <;> rw [hch] at hE <;>
                simp only [Enc.immChoice, Option.bind_some] at hE
              · rw [firstFit_append] at hE
                simp only [Option.getD_some] at hE
                cases hfs : Enc.firstFit L a sl with
                | some x =>
                  rw [hfs] at hE
                  exact ⟨_, _, .inl ⟨rfl, rfl⟩, by simpa [hs] using hfs.trans hE⟩
                | none =>
                  rw [hfs, Option.none_or] at hE
                  exact ⟨_, _, .inr ⟨rfl, rfl⟩, by simpa [hl] using hE⟩
              · exact ⟨_, _, .inl ⟨rfl, rfl⟩, by simpa [hs] using hE⟩
              · exact ⟨_, _, .inr ⟨rfl, rfl⟩, by simpa [hl] using hE⟩
    · cases he
  · cases he

/-- The opcode byte and the tail bytes of group 2 on `[m]` at a width other than 8. -/
def SCntB (L : Labels) (p : Std.Rco Int64) : ShiftCountExpr → UInt8 → List UInt8 → Prop
  | .cl, opc, T => opc = 0xD3 ∧ T = []
  | .imm8 e, opc, T => (opc = 0xD1 ∧ T = [] ∧ (@ConstExpr.interp! L e p).toInt = 1) ∨
      (opc = 0xC1 ∧ T = Enc.leBytes (@ConstExpr.interp! L e p).toInt 1 ∧
        Enc.inSU 8 (@ConstExpr.interp! L e p).toInt)

theorem enc_sop_m {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : SOp) {w : Width}
    (hw : w ≠ .W8) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (c : ShiftCountExpr)
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) c)) =
      some bs) :
    IxOk ix ∧ n = bs.length ∧ ∃ opc T rx,
      Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.digit o.digit).num)) (ixX ix)
        (decide (8 ≤ Enc.regNum b)) (Enc.digit o.digit).needRex (Enc.digit o.digit).noRex =
          some rx ∧
      AShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) (Enc.digit o.digit).num b ix e T bs ∧
      SCntB L ⟨a, a + Int64.ofNat bs.length⟩ c opc T := by
  obtain ⟨hn, opc, tl, hc, hff⟩ := enc_sop_ff o w b ix e c he
  obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := ff_ashape_ix hff
  refine ⟨hok, hn, ?_⟩
  have hb : ∀ x y : Nat, Enc.byteOr w x y = [UInt8.ofNat y] := by
    intro x y; simp [Enc.byteOr, hw]
  cases c with
  | cl =>
    obtain ⟨rfl, rfl⟩ := hc
    rw [hb] at hsh
    exact ⟨_, T, rx, hrex, hsh, rfl, tail_nil hT⟩
  | imm8 ce =>
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hb] at hsh
      obtain ⟨rfl, hv⟩ := tail_num hT
      exact ⟨_, _, rx, hrex, hsh, .inl ⟨rfl, by simp [Enc.leBytes], by simpa using hv⟩⟩
    · rw [hb] at hsh
      obtain ⟨rfl, hv⟩ := tail_num hT
      exact ⟨_, _, rx, hrex, hsh, .inr ⟨rfl, rfl, hv⟩⟩

end KrakenRefinement.Sim.Rmw
