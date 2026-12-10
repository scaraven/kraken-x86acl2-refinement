import Kraken.X64.Semantics

/-!
# Stage P1 (`S_p1`): Boolean classifier (light: imports only Kraken)

`p1B` mirrors `S_p1` (`Sim/Forms/PushPop/Batch.lean`). Soundness: `Sim/Forms/PushPop/Sound.lean`.
-/

namespace KrakenRefinement.Sim.PushPop.Classify

/-- The forms of batch P1. -/
def p1B : Instr → Bool
  | .regular _ .W64 (.push (.imm _)) => true
  | .regular _ .W16 (.push (.imm _)) => true
  | .regular .W64 .W64 (.push (.regOrMem (.mem _))) => true
  | .regular .W64 .W16 (.push (.regOrMem (.mem _))) => true
  | .regular .W64 .W64 (.pop (.mem _)) => true
  | .regular .W64 .W16 (.pop (.mem _)) => true
  | _ => false

end KrakenRefinement.Sim.PushPop.Classify
