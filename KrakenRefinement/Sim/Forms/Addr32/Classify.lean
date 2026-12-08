import Kraken.X64.Semantics

/-!
# Stage E5 (`Addr32`): Boolean classifier (light: imports only Kraken)

`addr32B` mirrors `S_addr32` (`Sim/Forms/Addr32.lean`), one `Bool` function per form predicate,
so that membership of a concrete program's instructions is decided by kernel evaluation.
Soundness: `Sim/Forms/Addr32/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Addr32.Classify

/-- `lea r64, [b + ix + e]` at address size 32 (`Lea64A`). -/
def lea64AB : Instr → Bool
  | .regular .W32 .W64 (.lea (.low _ .W64) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- `lea r32, [b + ix + e]` at address size 32 (`Lea32A`). -/
def lea32AB : Instr → Bool
  | .regular .W32 .W32 (.lea (.low _ .W32) ⟨some (.reg _), _, _⟩) => true
  | _ => false

/-- The Boolean mirror of `S_addr32`. -/
def addr32B (i : Instr) : Bool :=
  lea64AB i || lea32AB i

end KrakenRefinement.Sim.Addr32.Classify
