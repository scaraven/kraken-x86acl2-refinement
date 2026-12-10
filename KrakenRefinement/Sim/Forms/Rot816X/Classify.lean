import Kraken.X64.Semantics

/-!
# Stage P4 (round 4, `S_rot816X`): Boolean classifier (light: imports only Kraken)

`rot816XB` mirrors `S_rot816X` (`Sim/Forms/Rot816X.lean`), one `Bool` function per form
predicate, so that membership of a concrete program's instructions is decided by kernel
evaluation. Soundness: `Sim/Forms/Rot816X/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Rot816X.Classify

/-- `RolI8X`. -/
def rolI8XB : Instr → Bool
  | .regular _ .W8 (.rol (.reg (.low _ .W8)) (.imm8 _)) => true
  | _ => false

/-- `RolCL8`. -/
def rolCL8B : Instr → Bool
  | .regular _ .W8 (.rol (.reg (.low _ .W8)) .cl) => true
  | _ => false

/-- `RorI8X`. -/
def rorI8XB : Instr → Bool
  | .regular _ .W8 (.ror (.reg (.low _ .W8)) (.imm8 _)) => true
  | _ => false

/-- `RorCL8`. -/
def rorCL8B : Instr → Bool
  | .regular _ .W8 (.ror (.reg (.low _ .W8)) .cl) => true
  | _ => false

/-- `RclI8X`. -/
def rclI8XB : Instr → Bool
  | .regular _ .W8 (.rcl (.reg (.low _ .W8)) (.imm8 _)) => true
  | _ => false

/-- `RclCL8`. -/
def rclCL8B : Instr → Bool
  | .regular _ .W8 (.rcl (.reg (.low _ .W8)) .cl) => true
  | _ => false

/-- `RcrI8X`. -/
def rcrI8XB : Instr → Bool
  | .regular _ .W8 (.rcr (.reg (.low _ .W8)) (.imm8 _)) => true
  | _ => false

/-- `RcrCL8`. -/
def rcrCL8B : Instr → Bool
  | .regular _ .W8 (.rcr (.reg (.low _ .W8)) .cl) => true
  | _ => false

/-- `RolI16X`. -/
def rolI16XB : Instr → Bool
  | .regular _ .W16 (.rol (.reg (.low _ .W16)) (.imm8 _)) => true
  | _ => false

/-- `RolCL16`. -/
def rolCL16B : Instr → Bool
  | .regular _ .W16 (.rol (.reg (.low _ .W16)) .cl) => true
  | _ => false

/-- `RorI16X`. -/
def rorI16XB : Instr → Bool
  | .regular _ .W16 (.ror (.reg (.low _ .W16)) (.imm8 _)) => true
  | _ => false

/-- `RorCL16`. -/
def rorCL16B : Instr → Bool
  | .regular _ .W16 (.ror (.reg (.low _ .W16)) .cl) => true
  | _ => false

/-- `RclI16X`. -/
def rclI16XB : Instr → Bool
  | .regular _ .W16 (.rcl (.reg (.low _ .W16)) (.imm8 _)) => true
  | _ => false

/-- `RclCL16`. -/
def rclCL16B : Instr → Bool
  | .regular _ .W16 (.rcl (.reg (.low _ .W16)) .cl) => true
  | _ => false

/-- `RcrI16X`. -/
def rcrI16XB : Instr → Bool
  | .regular _ .W16 (.rcr (.reg (.low _ .W16)) (.imm8 _)) => true
  | _ => false

/-- `RcrCL16`. -/
def rcrCL16B : Instr → Bool
  | .regular _ .W16 (.rcr (.reg (.low _ .W16)) .cl) => true
  | _ => false

/-- `S_rot816X`. -/
def rot816XB (i : Instr) : Bool :=
  rolI8XB i || rolCL8B i || rorI8XB i || rorCL8B i ||
    rclI8XB i || rclCL8B i || rcrI8XB i || rcrCL8B i ||
    rolI16XB i || rolCL16B i || rorI16XB i || rorCL16B i ||
    rclI16XB i || rclCL16B i || rcrI16XB i || rcrCL16B i

end KrakenRefinement.Sim.Rot816X.Classify
