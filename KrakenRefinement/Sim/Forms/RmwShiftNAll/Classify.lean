import Kraken.X64.Semantics

/-!
# Stage P4 (round 4): Boolean classifier of `S_rmwShiftNAll` (light: imports only Kraken)

`rmwShiftNAllB` accepts the narrow rotates on memory at every count: any operand at address size
64; at address size 32 a base-less operand (`⟨none, _, _⟩`) or a base register
(`⟨some (.reg _), _, _⟩`), so a `rip` base is rejected. The narrow shifts, which `S_rmwShiftNAll`
also contains, are accepted by the classifiers of `S_rmwShiftN*` and not here.
Soundness: `Sim/Forms/RmwShiftNAll/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

/-- The narrow rotates on memory at every count. -/
def rmwShiftNAllB : Instr → Bool
  | .regular .W64 .W8 (.rol (.mem _) _) => true
  | .regular .W64 .W8 (.ror (.mem _) _) => true
  | .regular .W64 .W8 (.rcl (.mem _) _) => true
  | .regular .W64 .W8 (.rcr (.mem _) _) => true
  | .regular .W64 .W16 (.rol (.mem _) _) => true
  | .regular .W64 .W16 (.ror (.mem _) _) => true
  | .regular .W64 .W16 (.rcl (.mem _) _) => true
  | .regular .W64 .W16 (.rcr (.mem _) _) => true
  | .regular .W32 .W8 (.rol (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W8 (.rol (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W8 (.ror (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W8 (.ror (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W8 (.rcl (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W8 (.rcl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W8 (.rcr (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W8 (.rcr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W16 (.rol (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W16 (.rol (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W16 (.ror (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W16 (.ror (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W16 (.rcl (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W16 (.rcl (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W16 (.rcr (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W16 (.rcr (.mem ⟨some (.reg _), _, _⟩) _) => true
  | _ => false

end KrakenRefinement.Sim.Rmw.Classify
