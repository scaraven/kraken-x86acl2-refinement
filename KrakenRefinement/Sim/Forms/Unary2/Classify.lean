import Kraken.X64.Semantics

/-!
# Stage E2 (`Unary2`): Boolean classifier (light: imports only Kraken)

`unary2B` mirrors `S_unary2` (`Sim/Forms/Unary2.lean`), one `Bool` function per form predicate,
so that membership of a concrete program's instructions is decided by kernel evaluation.
Soundness: `Sim/Forms/Unary2/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Unary2.Classify

/-- `neg r64` (`Neg64`). -/
def neg64B : Instr → Bool
  | .regular _ .W64 (.neg (.reg (.low _ .W64))) => true
  | _ => false

/-- `neg r32` (`Neg32`). -/
def neg32B : Instr → Bool
  | .regular _ .W32 (.neg (.reg (.low _ .W32))) => true
  | _ => false

/-- `dec r64` (`Dec64`). -/
def dec64B : Instr → Bool
  | .regular _ .W64 (.dec (.reg (.low _ .W64))) => true
  | _ => false

/-- `dec r32` (`Dec32`). -/
def dec32B : Instr → Bool
  | .regular _ .W32 (.dec (.reg (.low _ .W32))) => true
  | _ => false

/-- `mul r64` (`Mul64`). -/
def mul64B : Instr → Bool
  | .regular _ .W64 (.mul (.reg (.low _ .W64))) => true
  | _ => false

/-- `mul r32` (`Mul32`). -/
def mul32B : Instr → Bool
  | .regular _ .W32 (.mul (.reg (.low _ .W32))) => true
  | _ => false

/-- One-operand `imul r64` (`Imul1_64`). -/
def imul1_64B : Instr → Bool
  | .regular _ .W64 (.imul1 (.reg (.low _ .W64))) => true
  | _ => false

/-- One-operand `imul r32` (`Imul1_32`). -/
def imul1_32B : Instr → Bool
  | .regular _ .W32 (.imul1 (.reg (.low _ .W32))) => true
  | _ => false

/-- The Boolean mirror of `S_unary2`. -/
def unary2B (i : Instr) : Bool :=
  neg64B i || (neg32B i || (dec64B i || (dec32B i || (mul64B i || (mul32B i ||
    (imul1_64B i || imul1_32B i))))))

end KrakenRefinement.Sim.Unary2.Classify
