import Kraken.X64.Semantics

/-!
# Batch E3 (`S_shift2`): Boolean classifier (light: imports only Kraken)

`shift2B` mirrors `S_shift2` (`Sim/Forms/Shift2.lean`), one `Bool` function per form predicate,
so that membership of a concrete program's instructions can be decided by kernel evaluation.
Soundness: `Sim/Forms/Shift2/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Shift2.Classify

/-- `SarI64`. -/
def sarI64B : Instr → Bool
  | .regular _ .W64 (.sar (.reg (.low _ .W64)) (.imm8 _)) => true
  | _ => false

/-- `SarCL64`. -/
def sarCL64B : Instr → Bool
  | .regular _ .W64 (.sar (.reg (.low _ .W64)) .cl) => true
  | _ => false

/-- `RorI64`. -/
def rorI64B : Instr → Bool
  | .regular _ .W64 (.ror (.reg (.low _ .W64)) (.imm8 _)) => true
  | _ => false

/-- `RorCL64`. -/
def rorCL64B : Instr → Bool
  | .regular _ .W64 (.ror (.reg (.low _ .W64)) .cl) => true
  | _ => false

/-- `RolCL64`. -/
def rolCL64B : Instr → Bool
  | .regular _ .W64 (.rol (.reg (.low _ .W64)) .cl) => true
  | _ => false

/-- `ShldI64`. -/
def shldI64B : Instr → Bool
  | .regular _ .W64 (.shld (.reg (.low _ .W64)) (.low _ .W64) (.imm8 _)) => true
  | _ => false

/-- `ShldCL64`. -/
def shldCL64B : Instr → Bool
  | .regular _ .W64 (.shld (.reg (.low _ .W64)) (.low _ .W64) .cl) => true
  | _ => false

/-- `ShrdI64`. -/
def shrdI64B : Instr → Bool
  | .regular _ .W64 (.shrd (.reg (.low _ .W64)) (.low _ .W64) (.imm8 _)) => true
  | _ => false

/-- `SarI32`. -/
def sarI32B : Instr → Bool
  | .regular _ .W32 (.sar (.reg (.low _ .W32)) (.imm8 _)) => true
  | _ => false

/-- `SarCL32`. -/
def sarCL32B : Instr → Bool
  | .regular _ .W32 (.sar (.reg (.low _ .W32)) .cl) => true
  | _ => false

/-- `RorI32`. -/
def rorI32B : Instr → Bool
  | .regular _ .W32 (.ror (.reg (.low _ .W32)) (.imm8 _)) => true
  | _ => false

/-- `RorCL32`. -/
def rorCL32B : Instr → Bool
  | .regular _ .W32 (.ror (.reg (.low _ .W32)) .cl) => true
  | _ => false

/-- `RolCL32`. -/
def rolCL32B : Instr → Bool
  | .regular _ .W32 (.rol (.reg (.low _ .W32)) .cl) => true
  | _ => false

/-- `ShlCL32`. -/
def shlCL32B : Instr → Bool
  | .regular _ .W32 (.shl (.reg (.low _ .W32)) .cl) => true
  | _ => false

/-- `ShrCL32`. -/
def shrCL32B : Instr → Bool
  | .regular _ .W32 (.shr (.reg (.low _ .W32)) .cl) => true
  | _ => false

/-- `ShldI32`. -/
def shldI32B : Instr → Bool
  | .regular _ .W32 (.shld (.reg (.low _ .W32)) (.low _ .W32) (.imm8 _)) => true
  | _ => false

/-- `ShldCL32`. -/
def shldCL32B : Instr → Bool
  | .regular _ .W32 (.shld (.reg (.low _ .W32)) (.low _ .W32) .cl) => true
  | _ => false

/-- `ShrdI32`. -/
def shrdI32B : Instr → Bool
  | .regular _ .W32 (.shrd (.reg (.low _ .W32)) (.low _ .W32) (.imm8 _)) => true
  | _ => false

/-- `ShrdCL32`. -/
def shrdCL32B : Instr → Bool
  | .regular _ .W32 (.shrd (.reg (.low _ .W32)) (.low _ .W32) .cl) => true
  | _ => false

/-- `RclI64`. -/
def rclI64B : Instr → Bool
  | .regular _ .W64 (.rcl (.reg (.low _ .W64)) (.imm8 _)) => true
  | _ => false

/-- `RclCL64`. -/
def rclCL64B : Instr → Bool
  | .regular _ .W64 (.rcl (.reg (.low _ .W64)) .cl) => true
  | _ => false

/-- `RcrI64`. -/
def rcrI64B : Instr → Bool
  | .regular _ .W64 (.rcr (.reg (.low _ .W64)) (.imm8 _)) => true
  | _ => false

/-- `RcrCL64`. -/
def rcrCL64B : Instr → Bool
  | .regular _ .W64 (.rcr (.reg (.low _ .W64)) .cl) => true
  | _ => false

/-- `RclI32`. -/
def rclI32B : Instr → Bool
  | .regular _ .W32 (.rcl (.reg (.low _ .W32)) (.imm8 _)) => true
  | _ => false

/-- `RclCL32`. -/
def rclCL32B : Instr → Bool
  | .regular _ .W32 (.rcl (.reg (.low _ .W32)) .cl) => true
  | _ => false

/-- `RcrI32`. -/
def rcrI32B : Instr → Bool
  | .regular _ .W32 (.rcr (.reg (.low _ .W32)) (.imm8 _)) => true
  | _ => false

/-- `RcrCL32`. -/
def rcrCL32B : Instr → Bool
  | .regular _ .W32 (.rcr (.reg (.low _ .W32)) .cl) => true
  | _ => false

/-- The Boolean mirror of `S_shift2`. -/
def shift2B (i : Instr) : Bool :=
  sarI64B i || (sarCL64B i || (rorI64B i || (rorCL64B i || (rolCL64B i || (shldI64B i || (shldCL64B
    i || (shrdI64B i || (sarI32B i || (sarCL32B i || (rorI32B i || (rorCL32B i || (rolCL32B i ||
    (shlCL32B i || (shrCL32B i || (shldI32B i || (shldCL32B i || (shrdI32B i || (shrdCL32B i ||
    (rclI64B i || (rclCL64B i || (rcrI64B i || (rcrCL64B i || (rclI32B i || (rclCL32B i || (rcrI32B
    i || rcrCL32B i)))))))))))))))))))))))))

end KrakenRefinement.Sim.Shift2.Classify
