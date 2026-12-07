import Kraken.X64.Semantics

/-!
# B5 `Control`: Boolean classifiers (light: imports only Kraken)

One `Bool` function per form predicate of `S_control`, the same pattern as
`Sim/Lib/Classify.lean`; soundness is in `Control/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Control.Classify

/-- `jmp e` with a relative target (`JmpRel`). -/
def jmpRelB : Instr → Bool
  | .regular _ _ (.jmp (.rel _)) => true
  | _ => false

/-- `call r64` (`CallReg`). -/
def callRegB : Instr → Bool
  | .regular _ .W64 (.call (.reg (.low _ .W64))) => true
  | _ => false

/-- `call [rip + e]` (`CallGot`). -/
def callGotB : Instr → Bool
  | .regular .W64 .W64 (.call (.mem ⟨some .rip, none, _⟩)) => true
  | _ => false

/-- The Boolean mirror of `S_control`. -/
def controlB (i : Instr) : Bool := jmpRelB i || callRegB i || callGotB i

end KrakenRefinement.Sim.Control.Classify
