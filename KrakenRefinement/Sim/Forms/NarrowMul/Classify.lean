import Kraken.X64.Semantics

/-!
# Stage S6 (`S_narrowMul`): Boolean classifier (light: imports only Kraken)

`narrowMulB` mirrors `S_narrowMul` (`Sim/Forms/NarrowMul.lean`): one-operand `mul`/`imul` at widths
8 and 16 on a register source (any register of the width, `ah`..`bh` included). Soundness:
`Sim/Forms/NarrowMul/Sound.lean`.
-/

namespace KrakenRefinement.Sim.NarrowMul.Classify

/-- `mul r` and one-operand `imul r` at width 8 or 16. -/
def narrowMulB : Instr → Bool
  | .regular _ .W8 (.mul (.reg _)) => true
  | .regular _ .W8 (.imul1 (.reg _)) => true
  | .regular _ .W16 (.mul (.reg _)) => true
  | .regular _ .W16 (.imul1 (.reg _)) => true
  | _ => false

end KrakenRefinement.Sim.NarrowMul.Classify
