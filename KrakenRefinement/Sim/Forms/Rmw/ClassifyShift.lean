import Kraken.X64.Semantics

/-!
# Stage S4 (read-modify-write): Boolean classifier of `S_rmwShift` (imports only Kraken)

`rmwShiftB` mirrors `S_rmwShift` (`Sim/Forms/RmwShift.lean`): `rol ror rcl rcr shl shr sar [m]`
at widths 32 and 64, any count, address size 64, the memory operand a base register with an
optional index and a displacement. Soundness: `Sim/Forms/Rmw/SoundShift.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

/-- Group 2 on memory at widths 32 and 64, address size 64, with a base register. -/
def rmwShiftB : Instr → Bool
  | .regular .W64 .W32 (.rol (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W32 (.ror (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W32 (.rcl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W32 (.rcr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W32 (.shl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W32 (.shr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W32 (.sar (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W64 (.rol (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W64 (.ror (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W64 (.rcl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W64 (.rcr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W64 (.shl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W64 (.shr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W64 .W64 (.sar (.mem ⟨some (.reg _), _, _⟩) _) => true
  | _ => false

end KrakenRefinement.Sim.Rmw.Classify
