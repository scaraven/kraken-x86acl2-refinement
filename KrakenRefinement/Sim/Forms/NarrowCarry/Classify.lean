import Kraken.X64.Semantics

/-!
# Stage S6 (`S_narrowCarry`): Boolean classifier (light: imports only Kraken)

`narrowCarryB` mirrors `S_narrowCarry` (`Sim/Forms/NarrowCarry.lean`): `adc`/`sbb` at widths 8 and
16 on a register destination, with a register or an immediate source (any register of the width,
`ah`..`bh` included). Soundness: `Sim/Forms/NarrowCarry/Sound.lean`.
-/

namespace KrakenRefinement.Sim.NarrowCarry.Classify

/-- `adc`/`sbb r, r` and `r, imm` at width 8 or 16. -/
def narrowCarryB : Instr → Bool
  | .regular _ .W8 (.adc (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W8 (.sbb (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.adc (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.sbb (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W8 (.adc (.reg _) (.imm _)) => true
  | .regular _ .W8 (.sbb (.reg _) (.imm _)) => true
  | .regular _ .W16 (.adc (.reg _) (.imm _)) => true
  | .regular _ .W16 (.sbb (.reg _) (.imm _)) => true
  | _ => false

end KrakenRefinement.Sim.NarrowCarry.Classify
