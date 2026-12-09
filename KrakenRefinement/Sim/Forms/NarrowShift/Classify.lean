import Kraken.X64.Semantics

/-!
# Stage S6 (`S_narrowShift`): Boolean classifier (light: imports only Kraken)

`narrowShiftB` mirrors `S_narrowShift` (`Sim/Forms/NarrowShift.lean`), one `Bool` function per
form predicate, so that membership of a concrete program's instructions is decided by kernel
evaluation. Soundness: `Sim/Forms/NarrowShift/Sound.lean`.
-/

namespace KrakenRefinement.Sim.NarrowShift.Classify

/-- `SarI8`. -/
def sarI8B : Instr → Bool
  | .regular _ .W8 (.sar (.reg (.low _ .W8)) (.imm8 _)) => true
  | _ => false

/-- `SarCL8`. -/
def sarCL8B : Instr → Bool
  | .regular _ .W8 (.sar (.reg (.low _ .W8)) .cl) => true
  | _ => false

/-- `ShlCL8`. -/
def shlCL8B : Instr → Bool
  | .regular _ .W8 (.shl (.reg (.low _ .W8)) .cl) => true
  | _ => false

/-- `ShrCL8`. -/
def shrCL8B : Instr → Bool
  | .regular _ .W8 (.shr (.reg (.low _ .W8)) .cl) => true
  | _ => false

/-- `SarI16`. -/
def sarI16B : Instr → Bool
  | .regular _ .W16 (.sar (.reg (.low _ .W16)) (.imm8 _)) => true
  | _ => false

/-- `SarCL16`. -/
def sarCL16B : Instr → Bool
  | .regular _ .W16 (.sar (.reg (.low _ .W16)) .cl) => true
  | _ => false

/-- `ShlI16`. -/
def shlI16B : Instr → Bool
  | .regular _ .W16 (.shl (.reg (.low _ .W16)) (.imm8 _)) => true
  | _ => false

/-- `ShlCL16`. -/
def shlCL16B : Instr → Bool
  | .regular _ .W16 (.shl (.reg (.low _ .W16)) .cl) => true
  | _ => false

/-- `ShrI16`. -/
def shrI16B : Instr → Bool
  | .regular _ .W16 (.shr (.reg (.low _ .W16)) (.imm8 _)) => true
  | _ => false

/-- `ShrCL16`. -/
def shrCL16B : Instr → Bool
  | .regular _ .W16 (.shr (.reg (.low _ .W16)) .cl) => true
  | _ => false

/-- `S_narrowShift`. -/
def narrowShiftB (i : Instr) : Bool :=
  sarI8B i || sarCL8B i || shlCL8B i || shrCL8B i ||
    sarI16B i || sarCL16B i || shlI16B i || shlCL16B i ||
    shrI16B i || shrCL16B i

end KrakenRefinement.Sim.NarrowShift.Classify
