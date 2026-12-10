import Kraken.X64.Semantics

/-!
# Stage T4 (round 3, `S_t4Mul`): Boolean classifier (light: imports only Kraken)

`t4MulB` mirrors `S_t4Mul` (`Sim/Forms/T4.lean`): one Boolean per cell, each accepting exactly the
memory operand `[b + ix + e]` with a register base at address size 64. Soundness:
`Sim/Forms/T4/Sound.lean`.
-/

namespace KrakenRefinement.Sim.T4.Classify

/-- `mul byte [m]`. -/
def mulM8B : Instr → Bool
  | .regular .W64 .W8 (.mul (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `imul byte [m]`. -/
def imul1M8B : Instr → Bool
  | .regular .W64 .W8 (.imul1 (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `mul word [m]`. -/
def mulM16B : Instr → Bool
  | .regular .W64 .W16 (.mul (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `imul word [m]`. -/
def imul1M16B : Instr → Bool
  | .regular .W64 .W16 (.imul1 (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `imul r16, word [m]`. -/
def imulRM16B : Instr → Bool
  | .regular .W64 .W16 (.imul none (.reg (.low _ .W16))
      (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `imul r16, word [m], imm`. -/
def imulRMI16B : Instr → Bool
  | .regular .W64 .W16 (.imul (some (.reg (.low _ .W16))) (.mem ⟨some (.reg _), _, _⟩)
      (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_t4Mul`. -/
def t4MulB (i : Instr) : Bool :=
  mulM8B i || imul1M8B i || mulM16B i || imul1M16B i || imulRM16B i || imulRMI16B i

end KrakenRefinement.Sim.T4.Classify
