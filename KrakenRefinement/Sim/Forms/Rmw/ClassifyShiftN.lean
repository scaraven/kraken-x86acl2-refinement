import KrakenRefinement.Sim.Forms.Rot816.Classify

/-!
# Stage S4 (read-modify-write): Boolean classifier of `S_rmwShiftN`

Imports only Kraken and `Sim/Forms/Rot816/Classify.lean` (itself Kraken-only, for `rotCount`).

`rmwShiftNB` mirrors `S_rmwShiftN` (`Sim/Forms/RmwShiftN.lean`): `shl shr sar [m]` at widths 8
and 16 with any count, and `rol ror rcl rcr [m]` at widths 8 and 16 with a literal `imm8` count
whose masked value (`rotCount`) is at most 8/16 (`rol ror`) or 9/17 (`rcl rcr`); address size
64, the memory operand a base register with an optional index and a displacement. Soundness:
`Sim/Forms/Rmw/SoundShiftN.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

open KrakenRefinement.Sim.Rot816 (rotCount)

/-- Group 2 on memory at widths 8 and 16, address size 64, with a base register. -/
def rmwShiftNB : Instr → Bool
  | .regular .W64 .W8 (.shl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W8 (.shr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W8 (.sar (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W16 (.shl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W16 (.shr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W16 (.sar (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W8 (.rol (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 8)
  | .regular .W64 .W8 (.ror (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 8)
  | .regular .W64 .W8 (.rcl (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 9)
  | .regular .W64 .W8 (.rcr (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 9)
  | .regular .W64 .W16 (.rol (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 16)
  | .regular .W64 .W16 (.ror (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 16)
  | .regular .W64 .W16 (.rcl (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 17)
  | .regular .W64 .W16 (.rcr (.mem ⟨some (.reg _), _, _⟩) (.imm8 (.int64 c))) =>
      decide (rotCount c ≤ 17)
  | _ => false

end KrakenRefinement.Sim.Rmw.Classify
