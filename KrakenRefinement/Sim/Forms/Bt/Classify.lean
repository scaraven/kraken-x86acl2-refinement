import Kraken.X64.Semantics

/-!
# Stage E11 (`Bt`): Boolean classifier (light: imports only Kraken)

`btB` mirrors `S_bt` (`Sim/Forms/Bt.lean`): `bt` with a 64- or 32-bit register base and a
register (same width) or immediate offset. `bts` and the 16-bit forms are not accepted.
Soundness: `Sim/Forms/Bt/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Bt.Classify

/-- `bt r64, r64` (`BtRR64`). -/
def btRR64B : Instr → Bool
  | .regular _ .W64 (.bt (.low _ .W64) (.reg (.low _ .W64))) => true
  | _ => false

/-- `bt r32, r32` (`BtRR32`). -/
def btRR32B : Instr → Bool
  | .regular _ .W32 (.bt (.low _ .W32) (.reg (.low _ .W32))) => true
  | _ => false

/-- `bt r64, imm8` (`BtRI64`). -/
def btRI64B : Instr → Bool
  | .regular _ .W64 (.bt (.low _ .W64) (.imm _)) => true
  | _ => false

/-- `bt r32, imm8` (`BtRI32`). -/
def btRI32B : Instr → Bool
  | .regular _ .W32 (.bt (.low _ .W32) (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_bt`. -/
def btB (i : Instr) : Bool :=
  btRR64B i || (btRR32B i || (btRI64B i || btRI32B i))

end KrakenRefinement.Sim.Bt.Classify
