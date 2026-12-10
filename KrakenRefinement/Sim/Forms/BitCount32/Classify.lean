import Kraken.X64.Semantics

/-!
# Stage T5 (pass 3): Boolean classifier of `S_bitCountAny32` (light: imports only Kraken)

`bitCountAny32B` mirrors `S_bitCountAny32` (`Sim/Forms/BitCount32.lean`): each of the twelve cells
with its memory pattern split into a base-less operand (`⟨none, _, _⟩`) and a base register
(`⟨some (.reg _), _, _⟩`), so a `rip` base is rejected. Soundness:
`Sim/Forms/BitCount32/Sound.lean`.
-/

namespace KrakenRefinement.Sim.BitCount32.Classify

/-- The bit counts at 64, 32 and 16 bits with a memory source at address size 32 (a base register
or none; never `rip`). -/
def bitCountAny32B : Instr → Bool
  | .regular .W32 .W64 (.tzcnt (.low _ .W64) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.tzcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W64 (.lzcnt (.low _ .W64) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.lzcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W64 (.popcnt (.low _ .W64) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.popcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W64 (.bsr (.low _ .W64) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.bsr (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W32 (.tzcnt (.low _ .W32) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W32 (.tzcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W32 (.lzcnt (.low _ .W32) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W32 (.lzcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W32 (.popcnt (.low _ .W32) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W32 (.popcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W32 (.bsr (.low _ .W32) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W32 (.bsr (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W16 (.tzcnt (.low _ .W16) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W16 (.tzcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W16 (.lzcnt (.low _ .W16) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W16 (.lzcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W16 (.popcnt (.low _ .W16) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W16 (.popcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .regular .W32 .W16 (.bsr (.low _ .W16) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W16 (.bsr (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

end KrakenRefinement.Sim.BitCount32.Classify
