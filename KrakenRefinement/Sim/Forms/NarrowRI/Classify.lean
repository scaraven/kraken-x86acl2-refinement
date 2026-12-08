import Kraken.X64.Semantics

/-!
# Stage E11 (`NarrowRI`): Boolean classifier (light: imports only Kraken)

`narrowRIB` mirrors `S_narrowRI` (`Sim/Forms/NarrowRI.lean`): the register-immediate forms of
`add or and sub xor cmp test` at widths 8 and 16 (any register of the width, `ah`..`bh` included,
any immediate). Soundness: `Sim/Forms/NarrowRI/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Narrow.Classify

/-- `op r, imm` at width 8 or 16. -/
def narrowRIB : Instr → Bool
  | .regular _ .W8 (.add (.reg _) (.imm _)) => true
  | .regular _ .W8 (.or (.reg _) (.imm _)) => true
  | .regular _ .W8 (.and (.reg _) (.imm _)) => true
  | .regular _ .W8 (.sub (.reg _) (.imm _)) => true
  | .regular _ .W8 (.xor (.reg _) (.imm _)) => true
  | .regular _ .W8 (.cmp (.reg _) (.imm _)) => true
  | .regular _ .W8 (.test (.reg _) (.imm _)) => true
  | .regular _ .W16 (.add (.reg _) (.imm _)) => true
  | .regular _ .W16 (.or (.reg _) (.imm _)) => true
  | .regular _ .W16 (.and (.reg _) (.imm _)) => true
  | .regular _ .W16 (.sub (.reg _) (.imm _)) => true
  | .regular _ .W16 (.xor (.reg _) (.imm _)) => true
  | .regular _ .W16 (.cmp (.reg _) (.imm _)) => true
  | .regular _ .W16 (.test (.reg _) (.imm _)) => true
  | _ => false

end KrakenRefinement.Sim.Narrow.Classify
