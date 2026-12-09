import Kraken.X64.Semantics

/-!
# Stage S3 (`Bts`): Boolean classifier of the 16-bit forms (light: imports only Kraken)

`bts16B` mirrors `S_bts16` (`Sim/Forms/Bts16.lean`): `bts` or `btc` with a 16-bit register base
and a 16-bit register or an immediate offset. Soundness: `Sim/Forms/Bts/Sound16.lean`.
-/

namespace KrakenRefinement.Sim.Bts.Classify

/-- `bts r16, r16` (`BtsRR16`). -/
def btsRR16B : Instr → Bool
  | .regular _ .W16 (.bts (.low _ .W16) (.reg (.low _ .W16))) => true
  | _ => false

/-- `bts r16, imm8` (`BtsRI16`). -/
def btsRI16B : Instr → Bool
  | .regular _ .W16 (.bts (.low _ .W16) (.imm _)) => true
  | _ => false

/-- `btc r16, r16` (`BtcRR16`). -/
def btcRR16B : Instr → Bool
  | .regular _ .W16 (.btc (.reg (.low _ .W16)) (.regOrMem (.reg (.low _ .W16)))) => true
  | _ => false

/-- `btc r16, imm8` (`BtcRI16`). -/
def btcRI16B : Instr → Bool
  | .regular _ .W16 (.btc (.reg (.low _ .W16)) (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_bts16`. -/
def bts16B (i : Instr) : Bool :=
  btsRR16B i || (btsRI16B i || (btcRR16B i || btcRI16B i))

end KrakenRefinement.Sim.Bts.Classify
