import Kraken.X64.Semantics

/-!
# Stage T3 (`S_t3`): Boolean classifier (light: imports only Kraken)

`t3B` mirrors `S_t3` (`Sim/Forms/T3.lean`). Soundness: `Sim/Forms/T3/Sound.lean`.
-/

namespace KrakenRefinement.Sim.T3.Classify

/-- The forms of batch T3. -/
def t3B : Instr → Bool
  | .regular _ .W64 (.movzx (.reg (.low _ .W64)) (.reg (.low _ .W8) : RegOrMem .W8)) => true
  | .regular _ .W64 (.movzx (.reg (.low _ .W64)) (.reg (.low _ .W16) : RegOrMem .W16)) => true
  | .regular _ .W16 (.movzx (.reg _) (.reg _ : RegOrMem .W8)) => true
  | .regular _ .W16 (.movsx (.reg _) (.reg _ : RegOrMem .W8)) => true
  | .regular _ .W8 (.mov (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.mov (.reg _) (.regOrMem (.reg _))) => true
  | .regular .W64 .W8 (.mov (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular .W64 .W16 (.mov (.reg _) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | .regular _ .W16 (.cmovcc _ _ (.reg _)) => true
  | .regular _ .W8 (.mov (.reg _) (.imm _)) => true
  | .regular _ .W16 (.mov (.reg _) (.imm _)) => true
  | .regular .W64 .W16 (.movzx (.reg _) (.mem _ : RegOrMem .W8)) => true
  | .regular .W64 .W16 (.movsx (.reg _) (.mem _ : RegOrMem .W8)) => true
  | .regular .W64 .W16 (.cmovcc _ _ (.mem _)) => true
  | .regular _ .W16 (.bt (.low _ .W16) (.reg (.low _ .W16))) => true
  | .regular _ .W16 (.bt (.low _ .W16) (.imm _)) => true
  | .regular .W64 .W16 (.lea _ _) => true
  | .regular .W64 .W8 (.setcc _ (.mem _)) => true
  | .regular _ .W16 (.push (.regOrMem (.reg (.low _ .W16)))) => true
  | .regular _ .W16 (.pop (.reg (.low _ .W16))) => true
  | .regular .W64 .W8 (.mov (.mem _) (.regOrMem (.reg _))) => true
  | _ => false

end KrakenRefinement.Sim.T3.Classify
