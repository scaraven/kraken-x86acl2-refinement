import Kraken.X64.Semantics

/-!
# Batch `AluCarry`: Boolean classifier (light: imports only Kraken)

`aluCarryB` mirrors `S_aluCarry` (`Sim/Forms/AluCarry.lean`), one `Bool` function per form
predicate, so that membership of a concrete program's instructions is decided by kernel
evaluation. Soundness: `aluCarryB_sound` (`Sim/Forms/AluCarry/Sound.lean`).
-/

namespace KrakenRefinement.Sim.AluCarry

/-- `adc r64, r64` (`AdcRR64`). -/
def adcRR64B : Instr → Bool
  | .regular _ .W64 (.adc (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `sbb r64, r64` (`SbbRR64`). -/
def sbbRR64B : Instr → Bool
  | .regular _ .W64 (.sbb (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `adc r32, r32` (`AdcRR32`). -/
def adcRR32B : Instr → Bool
  | .regular _ .W32 (.adc (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `sbb r32, r32` (`SbbRR32`). -/
def sbbRR32B : Instr → Bool
  | .regular _ .W32 (.sbb (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `adc r64, imm` (`AdcRI64`). -/
def adcRI64B : Instr → Bool
  | .regular _ .W64 (.adc (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `sbb r64, imm` (`SbbRI64`). -/
def sbbRI64B : Instr → Bool
  | .regular _ .W64 (.sbb (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `adc r32, imm` (`AdcRI32`). -/
def adcRI32B : Instr → Bool
  | .regular _ .W32 (.adc (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `sbb r32, imm` (`SbbRI32`). -/
def sbbRI32B : Instr → Bool
  | .regular _ .W32 (.sbb (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- `adc r64, [b + e] or [b + x*s + e]` (`AdcRM64`). -/
def adcRM64B : Instr → Bool
  | .regular .W64 .W64 (.adc (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) =>
    true
  | _ => false

/-- `sbb r64, [b + e] or [b + x*s + e]` (`SbbRM64`). -/
def sbbRM64B : Instr → Bool
  | .regular .W64 .W64 (.sbb (.reg (.low _ .W64)) (.regOrMem (.mem ⟨some (.reg _), _, _⟩))) =>
    true
  | _ => false

/-- The Boolean mirror of `S_aluCarry`. -/
def aluCarryB (i : Instr) : Bool :=
  adcRR64B i || sbbRR64B i || adcRR32B i || sbbRR32B i || adcRI64B i ||
    sbbRI64B i || adcRI32B i || sbbRI32B i || adcRM64B i || sbbRM64B i

end KrakenRefinement.Sim.AluCarry
