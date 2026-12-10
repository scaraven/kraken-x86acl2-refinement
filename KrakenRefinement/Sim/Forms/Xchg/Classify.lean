import Kraken.X64.Semantics

/-!
# Stage T1 (`S_xchg`): Boolean classifier (light: imports only Kraken)

`xchgB` mirrors `S_xchg` (`Sim/Forms/Xchg.lean`): `xchg` with a register destination at any
width and address-size tag, with any memory destination at address size 64, or with a memory
destination with a base register or no base at address size 32 (not `rip`). Soundness: `Sim/Forms/Xchg/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Xchg.Classify

/-- `xchg r, r`, `xchg [m], r` (address size 64, any `m`) and `xchg [m], r` (address size 32, `m`
with a base register or none). -/
def xchgB : Instr → Bool
  | .regular _ _ (.xchg (.reg _) _) => true
  | .regular .W64 _ (.xchg (.mem _) _) => true
  | .regular .W32 _ (.xchg (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 _ (.xchg (.mem ⟨some (.reg _), _, _⟩) _) => true
  | _ => false

end KrakenRefinement.Sim.Xchg.Classify
