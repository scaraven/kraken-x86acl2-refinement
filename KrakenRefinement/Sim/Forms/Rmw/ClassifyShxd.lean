import Kraken.X64.Semantics

/-!
# Stage S4b (read-modify-write): Boolean classifier of `S_rmwShxd` (imports only Kraken)

`rmwShxdB` mirrors `S_rmwShxd` (`Sim/Forms/RmwShxd.lean`): `shld`/`shrd [m], r, c` at widths 32
and 64, any count (`imm8` or `cl`), address size 64, the memory operand a base register with an
optional index and a displacement. Soundness: `Sim/Forms/Rmw/SoundShxd.lean`.
-/

namespace KrakenRefinement.Sim.Rmw.Classify

/-- `shld`/`shrd` on memory at widths 32 and 64, address size 64, with a base register. -/
def rmwShxdB : Instr → Bool
  | .regular .W64 .W32 (.shld (.mem ⟨some (.reg _), _, _⟩) (.low _ _) _) => true
  | .regular .W64 .W32 (.shrd (.mem ⟨some (.reg _), _, _⟩) (.low _ _) _) => true
  | .regular .W64 .W64 (.shld (.mem ⟨some (.reg _), _, _⟩) (.low _ _) _) => true
  | .regular .W64 .W64 (.shrd (.mem ⟨some (.reg _), _, _⟩) (.low _ _) _) => true
  | _ => false

end KrakenRefinement.Sim.Rmw.Classify
