import Kraken.X64.Semantics

/-!
# Stage E6 (`String`): Boolean classifier (light: imports only Kraken)

`stringB` mirrors `S_string` (`Sim/Forms/Rep.lean`), so that membership of a concrete program's
instructions is decided by kernel evaluation. Soundness: `Sim/Forms/Rep/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Rep.Classify

/-- `movs` at address size 64 or 32 (`Movs`). -/
def movsB : Instr → Bool
  | .regular .W64 _ (.movs _) => true
  | .regular .W32 _ (.movs _) => true
  | _ => false

/-- `stos` at address size 64 or 32 (`Stos`). -/
def stosB : Instr → Bool
  | .regular .W64 _ (.stos _) => true
  | .regular .W32 _ (.stos _) => true
  | _ => false

/-- The Boolean mirror of `S_string`. -/
def stringB (i : Instr) : Bool := movsB i || stosB i

end KrakenRefinement.Sim.Rep.Classify
