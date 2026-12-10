import Kraken.X64.Semantics

/-!
# Round 4 stage P2 (`S_p2BtcMR`): Boolean classifier (light: imports only Kraken)

`p2BtcMRB` mirrors `S_p2BtcMR` (`Sim/Forms/P2/BtcMR.lean`): `btc [b + ix + e], r` (a register
base, address size 64, a register bit offset) at width 16, 32 or 64. Soundness:
`Sim/Forms/P2/Sound.lean`.
-/

namespace KrakenRefinement.Sim.P2.Classify

/-- `btc word [m], r16`. -/
def btcMR16B : Instr → Bool
  | .regular .W64 .W16 (.btc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ _)))) => true
  | _ => false

/-- `btc dword [m], r32`. -/
def btcMR32B : Instr → Bool
  | .regular .W64 .W32 (.btc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ _)))) => true
  | _ => false

/-- `btc qword [m], r64`. -/
def btcMR64B : Instr → Bool
  | .regular .W64 .W64 (.btc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg (.low _ _)))) => true
  | _ => false

/-- The Boolean mirror of `S_p2BtcMR`. -/
def p2BtcMRB (i : Instr) : Bool :=
  btcMR16B i || btcMR32B i || btcMR64B i

end KrakenRefinement.Sim.P2.Classify
