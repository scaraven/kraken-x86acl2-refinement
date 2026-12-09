import Kraken.X64.Semantics

/-!
# Stage S5 (`MemSrc`): Boolean classifier (light: imports only Kraken)

`memSrcB` mirrors `S_memSrc` (`Sim/Forms/MemSrc.lean`): one Boolean per form, accepting exactly
the memory operand `[b + ix + e]` with a register base at address size 64. Soundness:
`Sim/Forms/MemSrc/Sound.lean`.
-/

namespace KrakenRefinement.Sim.MemSrc.Classify

/-- `Movsx8M32`. -/
def movsx8M32B : Instr → Bool
  | .regular .W64 .W32 (.movsx (.reg (.low _ .W32))
      (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movsx16M32`. -/
def movsx16M32B : Instr → Bool
  | .regular .W64 .W32 (.movsx (.reg (.low _ .W32))
      (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `Movzx8M64`. -/
def movzx8M64B : Instr → Bool
  | .regular .W64 .W64 (.movzx (.reg (.low _ .W64))
      (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W8)) => true
  | _ => false

/-- `Movzx16M64`. -/
def movzx16M64B : Instr → Bool
  | .regular .W64 .W64 (.movzx (.reg (.low _ .W64))
      (.mem ⟨some (.reg _), _, _⟩ : RegOrMem .W16)) => true
  | _ => false

/-- `CmovM64`. -/
def cmovM64B : Instr → Bool
  | .regular .W64 .W64 (.cmovcc _ (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `CmovM32`. -/
def cmovM32B : Instr → Bool
  | .regular .W64 .W32 (.cmovcc _ (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `MulM64`. -/
def mulM64B : Instr → Bool
  | .regular .W64 .W64 (.mul (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `MulM32`. -/
def mulM32B : Instr → Bool
  | .regular .W64 .W32 (.mul (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `Imul1M64`. -/
def imul1M64B : Instr → Bool
  | .regular .W64 .W64 (.imul1 (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `Imul1M32`. -/
def imul1M32B : Instr → Bool
  | .regular .W64 .W32 (.imul1 (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- `ImulRM64`. -/
def imulRM64B : Instr → Bool
  | .regular .W64 .W64 (.imul none (.reg (.low _ .W64))
      (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `ImulRM32`. -/
def imulRM32B : Instr → Bool
  | .regular .W64 .W32 (.imul none (.reg (.low _ .W32))
      (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) => true
  | _ => false

/-- `ImulRMI64`. -/
def imulRMI64B : Instr → Bool
  | .regular .W64 .W64 (.imul (some (.reg (.low _ .W64))) (.mem ⟨some (.reg _), _, _⟩)
      (.imm _)) => true
  | _ => false

/-- `ImulRMI32`. -/
def imulRMI32B : Instr → Bool
  | .regular .W64 .W32 (.imul (some (.reg (.low _ .W32))) (.mem ⟨some (.reg _), _, _⟩)
      (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_memSrc`. -/
def memSrcB (i : Instr) : Bool :=
  movsx8M32B i || movsx16M32B i || movzx8M64B i || movzx16M64B i ||
    cmovM64B i || cmovM32B i || mulM64B i || mulM32B i ||
    imul1M64B i || imul1M32B i || imulRM64B i || imulRM32B i || imulRMI64B i || imulRMI32B i

end KrakenRefinement.Sim.MemSrc.Classify
