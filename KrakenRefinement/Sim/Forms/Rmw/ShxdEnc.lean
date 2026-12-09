import KrakenRefinement.Sim.Forms.Rmw.ShxdK
import KrakenRefinement.Sim.Forms.Rmw.Decode
import KrakenRefinement.Sim.Forms.NarrowMem.TwoByte
import KrakenRefinement.Model.Forms.Shift2.Shxd

/-!
# Stage S4b: encoder shape of `shld`/`shrd` on `[m]`

`forms_shxd`: at width 16, 32 or 64 the encoder's candidates for `shld`/`shrd [b + ix + e], r, c`
(`Enc.shxdOp`) are the one ModRM form `pre REX 0F op ModRM(r) [SIB] [disp] tail` with
`op = shxdByte l c` (`A4`/`AC` with an imm8 count and the imm8 piece as tail, `A5`/`AD` with
`cl` and no tail). `shxdByte_bv` is the opcode byte the model's handler compares against
(`shxdOpc`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Shift2

namespace KrakenRefinement.Sim.Rmw

/-- The second opcode byte of `shld` (`l`) / `shrd` with count `c`. -/
def shxdByte (l : Bool) : ShiftCountExpr → UInt8
  | .cl => shxdImm l + 1
  | .imm8 _ => shxdImm l

/-- The encoder's tail pieces for count `c`. -/
def shxdTl : ShiftCountExpr → List Enc.Piece
  | .cl => []
  | .imm8 e => [Enc.imm8 e]

/-- Whether the count is an imm8. -/
def cntImm : ShiftCountExpr → Bool
  | .cl => false
  | .imm8 _ => true

theorem shxdByte_bv (l : Bool) (c : ShiftCountExpr) :
    (shxdByte l c).toBitVec = shxdOpc l (cntImm c) := by
  cases l <;> cases c <;> rfl

theorem shxdByte_cr (l : Bool) (c : ShiftCountExpr) :
    ((shxdByte l c).toBitVec == 32#8 || ((shxdByte l c).toBitVec == 33#8 ||
      ((shxdByte l c).toBitVec == 34#8 || (shxdByte l c).toBitVec == 35#8))) = false := by
  cases l <;> cases c <;> rfl

theorem forms_shxd {L : Labels} {a : Int64} {h : Enc.Hint} (l : Bool) {w : Width} (hw : w ≠ .W8)
    (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (r : Reg64) (c : ShiftCountExpr) :
    Enc.encodeAt L a h (.regular .W64 w
        (shxdOperation l (.mem ⟨some (.reg b), ix, e⟩) (.low r w) c)) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode (.low r w)) m
          [0x0f, shxdByte l c] [shxdTl c]) >>= Enc.firstFit L a := by
  cases l <;> cases c <;>
    simp [Enc.encodeAt, Enc.operationForms, shxdOperation, Enc.shxdOp, Enc.rmMod, hw, shxdByte,
      shxdTl, shxdImm]

end KrakenRefinement.Sim.Rmw
