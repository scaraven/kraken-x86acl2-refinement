import Kraken.X64.Semantics

/-!
# Stage T1 (`S_xchg`): Boolean classifier (light: imports only Kraken)

`xchgB` mirrors `S_xchg` (`Sim/Forms/Xchg.lean`): `xchg` with a register destination at any
width and address-size tag, or with a memory destination `[b + ix + e]` (a register base) at
address size 64. Soundness: `Sim/Forms/Xchg/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Xchg.Classify

/-- `xchg r, r` and `xchg [b + ix + e], r` (address size 64). -/
def xchgB : Instr → Bool
  | .regular _ _ (.xchg (.reg _) _) => true
  | .regular .W64 _ (.xchg (.mem ⟨some (.reg _), _, _⟩) _) => true
  | _ => false

end KrakenRefinement.Sim.Xchg.Classify
