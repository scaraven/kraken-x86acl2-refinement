import KrakenRefinement.Sim.Forms.RmwAny.Decode
import KrakenRefinement.Sim.Forms.Rmw.ImmMI
import KrakenRefinement.Sim.Forms.Rmw.Carry
import KrakenRefinement.Sim.Forms.Rmw.ShiftMNEnc
import KrakenRefinement.Sim.Forms.Rmw.ShxdEnc

/-!
# Stage T5: encoder shapes of the read-modify-write forms at any address-size-64 operand

The encoder lemmas of S4/S4b (`enc_bop_mr`, `enc_bop_rm`, `forms_mi`, `enc_bop_mi_ff`,
`enc_bop_mi`, their `adc`/`sbb` twins, `enc_uop_mem`, `forms_sop`, `enc_sop_ff`, `enc_sop_m`,
`enc_sop_mw`, `forms_shxd`) with the memory operand `⟨some (.reg b), ix, e⟩` replaced by any
`mA : AddrExpr`, `ff_ashape_ix` by `ff_gshape` and `AShape` by S7's `GShape` (`…Any`). The
statements are the S4 statements over `mA`; the proofs are the S4 proofs (the candidate lists
do not depend on the operand beyond `memMod`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Shift2
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Rmw

theorem enc_bop_mrAny {L : Labels} {a : Int64} {h : Enc.Hint} (o : BOp) (w : Width) (mA : AddrExpr)
    (r : Reg w) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem mA) (.regOrMem (.reg r)))) =
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [egOpc o w] [[]]) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, BOp.mk, Enc.aluOp, Enc.testOp, Enc.opsz, Enc.byteOr,
      egOpc, BOp.base]

theorem enc_bop_rmAny {L : Labels} {a : Int64} {h : Enc.Hint} (o : BOp) (w : Width) (r : Reg w)
    (mA : AddrExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.reg r) (.regOrMem (.mem mA)))) =
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m
          [if o = .test then egOpc o w else geOpc o w] [[]]) >>= Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, BOp.mk, Enc.aluOp, Enc.testOp, Enc.opsz, Enc.byteOr,
      egOpc, geOpc, BOp.base]

theorem forms_miAny {L : Labels} {a : Int64} {h : Enc.Hint} (o : BOp) (w : Width) (mA : AddrExpr)
    (c : ConstExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem mA) (.imm c))) =
      (Enc.memMod .W64 h.disp mA >>= fun m => miG o w h.imm m c) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, BOp.mk, Enc.aluOp, Enc.testOp, Enc.opsz, Enc.byteOr,
      Enc.rmMod, miG, giOpc, BOp.digit]

/-- The two immediate forms, as candidate lists. -/
theorem enc_bop_mi_ffAny {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : BOp) (w : Width)
    (mA : AddrExpr) (c : ConstExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem mA) (.imm c))) =
      some bs) :
    n = bs.length ∧ ∃ opc tl,
      ((opc = giOpc o w ∧ tl = Enc.immFull w c) ∨
        (o ≠ .test ∧ w ≠ .W8 ∧ opc = 0x83 ∧ tl = Enc.immS8 w c)) ∧
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [opc] [[tl]]) >>=
          Enc.firstFit L a = some bs := by
  simp only [Enc.encode, forms_miAny] at he
  split at he
  · rename_i bs' hE
    split at he
    · rename_i hl
      cases he
      refine ⟨hl.symm, ?_⟩
      cases hm : Enc.memMod .W64 h.disp mA with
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

/-- The encoder's bytes of `op [mA], imm`: a `GShape` with the immediate as its tail. -/
theorem enc_bop_miAny {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : BOp) (w : Width)
    (mA : AddrExpr) (c : ConstExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem mA) (.imm c))) =
      some bs) :
    AOk mA ∧ n = bs.length ∧ ∃ opc isz rx,
      Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.digit o.digit).num)) (ixX mA.idx) (baseB mA)
          (Enc.digit o.digit).needRex (Enc.digit o.digit).noRex =
          some rx ∧
      GShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) (Enc.digit o.digit).num mA
        (Enc.leBytes (@ConstExpr.interp! L c ⟨a, a + Int64.ofNat bs.length⟩).toInt isz) bs ∧
      MiOk o w opc isz (@ConstExpr.interp! L c ⟨a, a + Int64.ofNat bs.length⟩).toInt := by
  obtain ⟨hn, opc, tl, hform, hff⟩ := enc_bop_mi_ffAny o w mA c he
  obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := ff_gshape hff
  refine ⟨hok, hn, opc, ?_⟩
  rcases hform with ⟨rfl, rfl⟩ | ⟨ht, hw, rfl, rfl⟩
  · cases w <;> obtain ⟨rfl, hv⟩ := tail_num hT
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, sext32_64 _ hv⟩⟩
  · obtain ⟨rfl, hv⟩ := tail_num hT
    refine ⟨1, rx, hrex, hsh, .inr ⟨ht, hw, rfl, rfl, ?_⟩⟩
    cases w
    · exact absurd rfl hw
    · refine sext8_16 _ ?_
      simpa [Width.bits, show (Width.W16 != Width.W64) = true from rfl] using hv
    · refine Sim.AluImm.imm8_32 _ ?_
      simpa [Width.bits, show (Width.W32 != Width.W64) = true from rfl] using hv
    · exact sext8_64 _ (by simpa [show (Width.W64 != Width.W64) = false from rfl] using hv)

theorem enc_cop_mrAny {L : Labels} {a : Int64} {h : Enc.Hint} (o : COp) (w : Width) (mA : AddrExpr)
    (r : Reg w) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem mA) (.regOrMem (.reg r)))) =
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [cegOpc o w] [[]]) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, COp.mk, Enc.aluOp, Enc.opsz, Enc.byteOr, cegOpc,
      COp.digit]

theorem enc_cop_rmAny {L : Labels} {a : Int64} {h : Enc.Hint} (o : COp) (w : Width) (r : Reg w)
    (mA : AddrExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.reg r) (.regOrMem (.mem mA)))) =
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [cgeOpc o w] [[]]) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, COp.mk, Enc.aluOp, Enc.opsz, Enc.byteOr, cgeOpc,
      COp.digit]

theorem forms_miCAny {L : Labels} {a : Int64} {h : Enc.Hint} (o : COp) (w : Width) (mA : AddrExpr)
    (c : ConstExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem mA) (.imm c))) =
      (Enc.memMod .W64 h.disp mA >>= fun m => miGC o w h.imm m c) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, COp.mk, Enc.aluOp, Enc.opsz,
      Enc.rmMod, miGC, giOpc, COp.digit]

/-- The two immediate forms, as candidate lists. -/
theorem enc_cop_mi_ffAny {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : COp) (w : Width)
    (mA : AddrExpr) (c : ConstExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem mA) (.imm c))) =
      some bs) :
    n = bs.length ∧ ∃ opc tl,
      ((opc = giOpc .add w ∧ tl = Enc.immFull w c) ∨
        (w ≠ .W8 ∧ opc = 0x83 ∧ tl = Enc.immS8 w c)) ∧
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [opc] [[tl]]) >>=
          Enc.firstFit L a = some bs := by
  simp only [Enc.encode, forms_miCAny] at he
  split at he
  · rename_i bs' hE
    split at he
    · rename_i hl
      cases he
      refine ⟨hl.symm, ?_⟩
      cases hm : Enc.memMod .W64 h.disp mA with
      | none => simp [hm] at hE
      | some m =>
        simp only [hm, Option.bind_eq_bind, Option.bind_some] at hE ⊢
        unfold miGC at hE
        split at hE
        · exact ⟨_, _, .inl ⟨rfl, rfl⟩, hE⟩
        · rename_i hw
          cases hs : Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x83]
            [[Enc.immS8 w c]] with
          | none => simp [hs] at hE
          | some sl =>
            cases hl : Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x81]
              [[Enc.immFull w c]] with
            | none => simp [hs, hl] at hE
            | some ll =>
              simp only [hs, hl, Option.bind_eq_bind, Option.bind_some] at hE
              have hg : giOpc .add w = 0x81 := by simp [giOpc, hw]
              cases hch : h.imm <;> rw [hch] at hE <;>
                simp only [Enc.immChoice, Option.bind_some] at hE
              · rw [firstFit_append] at hE
                simp only [Option.getD_some] at hE
                cases hfs : Enc.firstFit L a sl with
                | some x =>
                  rw [hfs] at hE
                  exact ⟨_, _, .inr ⟨hw, rfl, rfl⟩, by simpa [hs] using hfs.trans hE⟩
                | none =>
                  rw [hfs, Option.none_or] at hE
                  exact ⟨0x81, _, .inl ⟨hg.symm, rfl⟩, by simpa [hl] using hE⟩
              · exact ⟨_, _, .inr ⟨hw, rfl, rfl⟩, by simpa [hs] using hE⟩
              · exact ⟨0x81, _, .inl ⟨hg.symm, rfl⟩, by simpa [hl] using hE⟩
    · cases he
  · cases he

/-- The encoder's bytes of `op [mA], imm` (`adc`, `sbb`): `enc_bop_miAny` with `/2`, `/3`. -/
theorem enc_cop_miAny {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : COp) (w : Width)
    (mA : AddrExpr) (c : ConstExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem mA) (.imm c))) =
      some bs) :
    AOk mA ∧ n = bs.length ∧ ∃ opc isz rx,
      Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.digit o.digit).num)) (ixX mA.idx) (baseB mA)
          (Enc.digit o.digit).needRex (Enc.digit o.digit).noRex =
          some rx ∧
      GShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) (Enc.digit o.digit).num mA
        (Enc.leBytes (@ConstExpr.interp! L c ⟨a, a + Int64.ofNat bs.length⟩).toInt isz) bs ∧
      MiOk .add w opc isz (@ConstExpr.interp! L c ⟨a, a + Int64.ofNat bs.length⟩).toInt := by
  obtain ⟨hn, opc, tl, hform, hff⟩ := enc_cop_mi_ffAny o w mA c he
  obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := ff_gshape hff
  refine ⟨hok, hn, opc, ?_⟩
  rcases hform with ⟨rfl, rfl⟩ | ⟨hw, rfl, rfl⟩
  · cases w <;> obtain ⟨rfl, hv⟩ := tail_num hT
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, BitVec.ofInt_toInt⟩⟩
    · exact ⟨_, rx, hrex, hsh, .inl ⟨rfl, rfl, sext32_64 _ hv⟩⟩
  · obtain ⟨rfl, hv⟩ := tail_num hT
    refine ⟨1, rx, hrex, hsh, .inr ⟨by decide, hw, rfl, rfl, ?_⟩⟩
    cases w
    · exact absurd rfl hw
    · refine sext8_16 _ ?_
      simpa [Width.bits, show (Width.W16 != Width.W64) = true from rfl] using hv
    · refine Sim.AluImm.imm8_32 _ ?_
      simpa [Width.bits, show (Width.W32 != Width.W64) = true from rfl] using hv
    · exact sext8_64 _ (by simpa [show (Width.W64 != Width.W64) = false from rfl] using hv)

theorem enc_uop_memAny {L : Labels} {a : Int64} {h : Enc.Hint} (u : UOp) (w : Width) (mA :
    AddrExpr) :
    Enc.encodeAt L a h (.regular .W64 w (u.mk (.mem mA))) =
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit u.digit) m [uOpc u w] [[]]) >>=
        Enc.firstFit L a := by
  cases u <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, UOp.mk, Enc.unaryOp, Enc.opsz, Enc.rmMod, uOpc,
      UOp.digit]

theorem forms_sopAny {L : Labels} {a : Int64} {h : Enc.Hint} (o : SOp) (w : Width) (mA : AddrExpr)
    (c : ShiftCountExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem mA) c)) =
      (Enc.memMod .W64 h.disp mA >>= fun m => sopG o.digit w h.imm m c) >>=
        Enc.firstFit L a := by
  cases o <;> cases c <;>
    simp [Enc.encodeAt, Enc.operationForms, SOp.mk, Enc.shiftOp, Enc.rmMod, sopG, SOp.digit]

/-- The forms of group 2 on `[m]`, as candidate lists. -/
theorem enc_sop_ffAny {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : SOp) (w : Width)
    (mA : AddrExpr) (c : ShiftCountExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem mA) c)) =
      some bs) :
    n = bs.length ∧ ∃ opc tl, SCnt w c opc tl ∧
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m opc [tl]) >>=
          Enc.firstFit L a = some bs := by
  simp only [Enc.encode, forms_sopAny] at he
  split at he
  · rename_i bs' hE
    split at he
    · rename_i hl
      cases he
      refine ⟨hl.symm, ?_⟩
      cases hm : Enc.memMod .W64 h.disp mA with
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

theorem enc_sop_mAny {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : SOp) {w : Width}
    (hw : w ≠ .W8) (mA : AddrExpr) (c : ShiftCountExpr)
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem mA) c)) =
      some bs) :
    AOk mA ∧ n = bs.length ∧ ∃ opc T rx,
      Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.digit o.digit).num)) (ixX mA.idx) (baseB mA)
          (Enc.digit o.digit).needRex (Enc.digit o.digit).noRex =
          some rx ∧
      GShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) (Enc.digit o.digit).num mA T bs ∧
      SCntB L ⟨a, a + Int64.ofNat bs.length⟩ c opc T := by
  obtain ⟨hn, opc, tl, hc, hff⟩ := enc_sop_ffAny o w mA c he
  obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := ff_gshape hff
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

theorem enc_sop_mwAny {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : SOp) (w : Width)
    (mA : AddrExpr) (c : ShiftCountExpr)
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem mA) c)) =
      some bs) :
    AOk mA ∧ n = bs.length ∧ ∃ opc T rx,
      Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.digit o.digit).num)) (ixX mA.idx) (baseB mA)
          (Enc.digit o.digit).needRex (Enc.digit o.digit).noRex =
          some rx ∧
      GShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) (Enc.digit o.digit).num mA T bs ∧
      SCntW w L ⟨a, a + Int64.ofNat bs.length⟩ c opc T := by
  obtain ⟨hn, opc, tl, hc, hff⟩ := enc_sop_ffAny o w mA c he
  obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := ff_gshape hff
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

theorem forms_shxdAny {L : Labels} {a : Int64} {h : Enc.Hint} (l : Bool) {w : Width} (hw : w ≠ .W8)
    (mA : AddrExpr) (r : Reg64) (c : ShiftCountExpr) :
    Enc.encodeAt L a h (.regular .W64 w
        (shxdOperation l (.mem mA) (.low r w) c)) =
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode (.low r w)) m
          [0x0f, shxdByte l c] [shxdTl c]) >>= Enc.firstFit L a := by
  cases l <;> cases c <;>
    simp [Enc.encodeAt, Enc.operationForms, shxdOperation, Enc.shxdOp, Enc.rmMod, hw, shxdByte,
      shxdTl, shxdImm]

end KrakenRefinement.Sim.Rmw
