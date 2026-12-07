import Kraken.X64.Semantics

/-!
# Batch B1 (`AluReg`): Boolean classifier (light: imports only Kraken)

`aluRegB` mirrors `S_aluReg` (`Sim/Forms/AluReg.lean`), one `Bool` function per form predicate,
so that membership of a concrete program's instructions can be decided by kernel evaluation and
the census can count B1 without importing the model. Soundness: `Sim/Forms/AluReg/Sound.lean`.
-/

namespace KrakenRefinement.Sim.AluReg.Classify

/-- `test r64, r64` (`TestRR64`). -/
def testRR64B : Instr → Bool
  | .regular _ .W64 (.test (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `or r32, r32` (`OrRR32`). -/
def orRR32B : Instr → Bool
  | .regular _ .W32 (.or (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `add r32, r32` (`AddRR32`). -/
def addRR32B : Instr → Bool
  | .regular _ .W32 (.add (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `test r32, r32` (`TestRR32`). -/
def testRR32B : Instr → Bool
  | .regular _ .W32 (.test (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `mov r64, r64` (`MovRR64`). -/
def movRR64B : Instr → Bool
  | .regular _ .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `mov r32, r32` (`MovRR32`). -/
def movRR32B : Instr → Bool
  | .regular _ .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `cmovcc r64, r64` (`Cmov64`). -/
def cmov64B : Instr → Bool
  | .regular _ .W64 (.cmovcc _ (.low _ .W64) (.reg (.low _ .W64))) => true
  | _ => false

/-- Two-operand `imul r64, r64` (`Imul64`). -/
def imul64B : Instr → Bool
  | .regular _ .W64 (.imul none (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- The Boolean mirror of `S_aluReg`. -/
def aluRegB (i : Instr) : Bool :=
  testRR64B i || (orRR32B i || addRR32B i || testRR32B i) || movRR64B i || movRR32B i ||
    cmov64B i || imul64B i

end KrakenRefinement.Sim.AluReg.Classify
