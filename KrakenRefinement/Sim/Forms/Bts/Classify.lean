import Kraken.X64.Semantics

/-!
# Stage S3 (`Bts`): Boolean classifier (light: imports only Kraken)

`btsB` mirrors `S_bts` (`Sim/Forms/Bts.lean`): `bts` or `btc` with a 64- or 32-bit register
base and a register (same width) or immediate offset. The 16-bit forms, a memory destination and
a memory source are not accepted. Soundness: `Sim/Forms/Bts/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Bts.Classify

/-- `bts r64, r64` (`BtsRR64`). -/
def btsRR64B : Instr → Bool
  | .regular _ .W64 (.bts (.low _ .W64) (.reg (.low _ .W64))) => true
  | _ => false

/-- `bts r32, r32` (`BtsRR32`). -/
def btsRR32B : Instr → Bool
  | .regular _ .W32 (.bts (.low _ .W32) (.reg (.low _ .W32))) => true
  | _ => false

/-- `bts r64, imm8` (`BtsRI64`). -/
def btsRI64B : Instr → Bool
  | .regular _ .W64 (.bts (.low _ .W64) (.imm _)) => true
  | _ => false

/-- `bts r32, imm8` (`BtsRI32`). -/
def btsRI32B : Instr → Bool
  | .regular _ .W32 (.bts (.low _ .W32) (.imm _)) => true
  | _ => false

/-- `btc r64, r64` (`BtcRR64`). -/
def btcRR64B : Instr → Bool
  | .regular _ .W64 (.btc (.reg (.low _ .W64)) (.regOrMem (.reg (.low _ .W64)))) => true
  | _ => false

/-- `btc r32, r32` (`BtcRR32`). -/
def btcRR32B : Instr → Bool
  | .regular _ .W32 (.btc (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32)))) => true
  | _ => false

/-- `btc r64, imm8` (`BtcRI64`). -/
def btcRI64B : Instr → Bool
  | .regular _ .W64 (.btc (.reg (.low _ .W64)) (.imm _)) => true
  | _ => false

/-- `btc r32, imm8` (`BtcRI32`). -/
def btcRI32B : Instr → Bool
  | .regular _ .W32 (.btc (.reg (.low _ .W32)) (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_bts`. -/
def btsB (i : Instr) : Bool :=
  btsRR64B i || (btsRR32B i || (btsRI64B i || (btsRI32B i ||
    (btcRR64B i || (btcRR32B i || (btcRI64B i || btcRI32B i))))))

end KrakenRefinement.Sim.Bts.Classify
