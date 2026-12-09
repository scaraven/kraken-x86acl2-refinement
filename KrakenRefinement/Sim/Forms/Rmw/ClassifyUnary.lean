import Kraken.X64.Semantics

/-!
# Stage S4 (read-modify-write): Boolean classifier of `S_rmwUnary` (imports only Kraken)

`rmwUnaryB` mirrors `S_rmwUnary` (`Sim/Forms/RmwUnary.lean`): `inc dec neg not [m]`, any width,
address size 64, the memory operand a base register with an optional index and a displacement.
Soundness: `Sim/Forms/Rmw/SoundUnary.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

/-- `inc dec neg not` on memory at address size 64 with a base register. -/
def rmwUnaryB : Instr → Bool
  | .regular .W64 _ (.inc (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W64 _ (.dec (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W64 _ (.not (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W64 _ (.neg (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

end KrakenRefinement.Sim.Rmw.Classify
