import Kraken.X64.Semantics

/-!
# Stage E8 (`Narrow`): Boolean classifier (light: imports only Kraken)

`narrowB` mirrors `S_narrow` (`Sim/Forms/Narrow.lean`): `rrB` the register-register forms of
`add or and sub xor cmp test` and `unB` the forms of `inc dec not neg`, each at widths 8 and 16
(any register of the width, `ah`..`bh` included). Soundness: `Sim/Forms/Narrow/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Narrow.Classify

/-- `op r, r` at width 8 or 16. -/
def rrB : Instr → Bool
  | .regular _ .W8 (.add (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W8 (.or (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W8 (.and (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W8 (.sub (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W8 (.xor (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W8 (.cmp (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W8 (.test (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.add (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.or (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.and (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.sub (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.xor (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.cmp (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.test (.reg _) (.regOrMem (.reg _))) => true
  | _ => false

/-- `inc dec not neg r` at width 8 or 16. -/
def unB : Instr → Bool
  | .regular _ .W8 (.inc (.reg _)) => true
  | .regular _ .W8 (.dec (.reg _)) => true
  | .regular _ .W8 (.not (.reg _)) => true
  | .regular _ .W8 (.neg (.reg _)) => true
  | .regular _ .W16 (.inc (.reg _)) => true
  | .regular _ .W16 (.dec (.reg _)) => true
  | .regular _ .W16 (.not (.reg _)) => true
  | .regular _ .W16 (.neg (.reg _)) => true
  | _ => false

/-- The Boolean mirror of `S_narrow`. -/
def narrowB (i : Instr) : Bool := rrB i || unB i

end KrakenRefinement.Sim.Narrow.Classify
