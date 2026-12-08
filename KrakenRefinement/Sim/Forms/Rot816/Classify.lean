import Kraken.X64.Semantics

/-!
# Stage E7 (`S_rot816`): Boolean classifier (light: imports only Kraken)

`rotCount` is Kraken's masked count of a literal `imm8` count at 8 or 16 bits (`interpMasked`:
the literal's low byte, masked to 5 bits). `rot816B` mirrors `S_rot816` (`Sim/Forms/Rot816.lean`),
one `Bool` function per form predicate, including the count bound, so that membership of a
concrete program's instructions is decided by kernel evaluation. Soundness:
`Sim/Forms/Rot816/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Rot816

/-- Kraken's masked count of a literal `imm8` count at 8, 16 or 32 bits: the low byte of the
literal, masked to 5 bits. -/
def rotCount (c : Int64) : Nat := (c.toBitVec.take 8).toNat &&& 0x1f

namespace Classify

/-- `RolI8`. -/
def rolI8B : Instr → Bool
  | .regular _ .W8 (.rol (.reg (.low _ .W8)) (.imm8 (.int64 c))) => decide (rotCount c ≤ 8)
  | _ => false

/-- `RorI8`. -/
def rorI8B : Instr → Bool
  | .regular _ .W8 (.ror (.reg (.low _ .W8)) (.imm8 (.int64 c))) => decide (rotCount c ≤ 8)
  | _ => false

/-- `RclI8`. -/
def rclI8B : Instr → Bool
  | .regular _ .W8 (.rcl (.reg (.low _ .W8)) (.imm8 (.int64 c))) => decide (rotCount c ≤ 9)
  | _ => false

/-- `RcrI8`. -/
def rcrI8B : Instr → Bool
  | .regular _ .W8 (.rcr (.reg (.low _ .W8)) (.imm8 (.int64 c))) => decide (rotCount c ≤ 9)
  | _ => false

/-- `RolI16`. -/
def rolI16B : Instr → Bool
  | .regular _ .W16 (.rol (.reg (.low _ .W16)) (.imm8 (.int64 c))) => decide (rotCount c ≤ 16)
  | _ => false

/-- `RorI16`. -/
def rorI16B : Instr → Bool
  | .regular _ .W16 (.ror (.reg (.low _ .W16)) (.imm8 (.int64 c))) => decide (rotCount c ≤ 16)
  | _ => false

/-- `RclI16`. -/
def rclI16B : Instr → Bool
  | .regular _ .W16 (.rcl (.reg (.low _ .W16)) (.imm8 (.int64 c))) => decide (rotCount c ≤ 17)
  | _ => false

/-- `RcrI16`. -/
def rcrI16B : Instr → Bool
  | .regular _ .W16 (.rcr (.reg (.low _ .W16)) (.imm8 (.int64 c))) => decide (rotCount c ≤ 17)
  | _ => false

/-- `S_rot816`. -/
def rot816B (i : Instr) : Bool :=
  rolI8B i || rorI8B i || rclI8B i || rcrI8B i ||
    rolI16B i || rorI16B i || rclI16B i || rcrI16B i

end Classify

end KrakenRefinement.Sim.Rot816
