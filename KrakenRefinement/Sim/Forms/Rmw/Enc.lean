import KrakenRefinement.Sim.Forms.Rmw.Kraken
import KrakenRefinement.Model.Forms.Rmw.Exec

/-!
# Stage S4 (read-modify-write): encoder shapes of the ALU memory forms

For `op` one of `add or and sub xor cmp test` (`BOp`), every width and every hint, the encoder
emits, with `pre`/REX.W from `Enc.opsz w`:
* `enc_bop_mr`: `op [m], r` as the E-G opcode `egOpc o w` with `r` in the ModRM `reg` field;
* `enc_bop_rm`: `op r, [m]` as the G-E opcode `geOpc o w` (for `test`: the E-G opcode `85`/`84`,
  `test` having no G-E form);
* (`EncMI.lean`, `enc_bop_mi`) `op [m], imm` as `80 /d ib` at `W8` and, at `W16 W32 W64`, as
  `83 /d ib` (sign-extended imm8) or `81 /d` with the immediate at full width (`immS8`,
  `immFull`), as the hint and the value choose; `test [m], imm` as `F6 /0 ib` / `F7 /0`.
Each is a `withModRM` over `memMod`, the shape `enc_ashape_ix` (`Sim/Forms/NarrowMem/OperandIx`)
turns into bytes.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

theorem enc_bop_mr {L : Labels} {a : Int64} {h : Enc.Hint} (o : BOp) (w : Width) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (r : Reg w) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.regOrMem (.reg r)))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [egOpc o w] [[]]) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, BOp.mk, Enc.aluOp, Enc.testOp, Enc.opsz, Enc.byteOr,
      egOpc, BOp.base]

theorem enc_bop_rm {L : Labels} {a : Int64} {h : Enc.Hint} (o : BOp) (w : Width) (r : Reg w)
    (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.reg r) (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m
          [if o = .test then egOpc o w else geOpc o w] [[]]) >>= Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, BOp.mk, Enc.aluOp, Enc.testOp, Enc.opsz, Enc.byteOr,
      egOpc, geOpc, BOp.base]

end KrakenRefinement.Sim.Rmw
