import Kraken.X64.Semantics

/-!
# Stage P1 (`S_p1a32`): Boolean classifier (light: imports only Kraken)

`p1a32B` mirrors `S_p1a32` (`Sim/Forms/PushPop/Batch32.lean`), each cell with its memory pattern
split into a base-less operand and a base register, so a `rip` base is rejected. Soundness:
`Sim/Forms/PushPop/Sound32.lean`.
-/

namespace KrakenRefinement.Sim.PushPop.Classify

/-- The memory forms of batch P1 at address size 32 (a base register or none; never `rip`). -/
def p1a32B : Instr → Bool
  | .regular .W32 .W64 (.push (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W64 (.push (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 .W16 (.push (.regOrMem (.mem ⟨none, _, _⟩))) => true
  | .regular .W32 .W16 (.push (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W32 .W64 (.pop (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.pop (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W16 (.pop (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W16 (.pop (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

end KrakenRefinement.Sim.PushPop.Classify
