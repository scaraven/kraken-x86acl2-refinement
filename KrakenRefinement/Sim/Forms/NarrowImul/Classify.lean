import Kraken.X64.Semantics

/-!
# Stage S6 (`S_narrowImul`): Boolean classifier (light: imports only Kraken)

`narrowImulB` mirrors `S_narrowImul` (`Sim/Forms/NarrowImul.lean`): `imul r16, r16`,
`imul r16, r16, imm` and `imul r16, imm`, registers only. Soundness:
`Sim/Forms/NarrowImul/Sound.lean`.
-/

namespace KrakenRefinement.Sim.NarrowImul.Classify

/-- `imul d, r`, `imul d, r, imm` and `imul r, imm` on 16-bit registers. -/
def narrowImulB : Instr → Bool
  | .regular _ .W16 (.imul none (.reg _) (.regOrMem (.reg _))) => true
  | .regular _ .W16 (.imul (some (.reg _)) (.reg _) (.imm _)) => true
  | .regular _ .W16 (.imul none (.reg _) (.imm _)) => true
  | _ => false

end KrakenRefinement.Sim.NarrowImul.Classify
