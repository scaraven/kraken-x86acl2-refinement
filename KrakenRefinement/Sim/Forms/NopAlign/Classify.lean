import Kraken.X64.Semantics

/-!
# B6 `NopAlign`: Boolean classifier (light: imports only Kraken)

`nopAlignB` mirrors `S_nopAlign` (`.nopalign a none`); soundness is in `Sound.lean`.
-/

namespace KrakenRefinement.Sim.NopAlign

/-- `.align a` without a fill byte (`NopAlign`). -/
def nopAlignB : Instr → Bool
  | .regular _ _ (.nopalign _ none) => true
  | _ => false

end KrakenRefinement.Sim.NopAlign
