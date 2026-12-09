import Kraken.X64.Semantics

/-!
# Stage S4 (read-modify-write): Boolean classifier of `S_rmwCarry` (imports only Kraken)

`rmwCarryB` mirrors `S_rmwCarry` (`Sim/Forms/RmwCarry.lean`): `op [m], r`, `op r, [m]` and
`op [m], imm` for `op` in `adc sbb`, any width, address size 64, the memory operand a base
register with an optional index and a displacement. Soundness: `Sim/Forms/Rmw/SoundCarry.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

/-- The memory forms of `adc`/`sbb` at address size 64 with a base register. -/
def rmwCarryB : Instr → Bool
  | .regular .W64 _ (.adc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.sbb (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => true
  | .regular .W64 _ (.adc (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.sbb (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 _ (.adc (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | .regular .W64 _ (.sbb (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

end KrakenRefinement.Sim.Rmw.Classify
