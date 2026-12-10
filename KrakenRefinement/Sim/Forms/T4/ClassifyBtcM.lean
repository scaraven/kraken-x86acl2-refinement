import Kraken.X64.Semantics

/-!
# Stage T4 (round 3, `S_t4BtcM`): Boolean classifier (light: imports only Kraken)

`t4BtcMB` mirrors `S_t4BtcM` (`Sim/Forms/T4/BtcM.lean`): `btc [b + ix + e], imm8` (a register
base, address size 64) at width 16, 32 or 64. Soundness: `Sim/Forms/T4/SoundBtcM.lean`.
-/

namespace KrakenRefinement.Sim.T4.Classify

/-- `btc word [m], imm8`. -/
def btcMI16B : Instr → Bool
  | .regular .W64 .W16 (.btc (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `btc dword [m], imm8`. -/
def btcMI32B : Instr → Bool
  | .regular .W64 .W32 (.btc (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- `btc qword [m], imm8`. -/
def btcMI64B : Instr → Bool
  | .regular .W64 .W64 (.btc (.mem ⟨some (.reg _), _, _⟩) (.imm _)) => true
  | _ => false

/-- The Boolean mirror of `S_t4BtcM`. -/
def t4BtcMB (i : Instr) : Bool :=
  btcMI16B i || btcMI32B i || btcMI64B i

end KrakenRefinement.Sim.T4.Classify
