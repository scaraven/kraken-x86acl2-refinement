import KrakenRefinement.Sim.Forms.P2.BtcMR
import KrakenRefinement.Sim.Forms.P2.Classify

/-!
# Round 4 stage P2 (`S_p2BtcMR`): soundness of the classifier

`p2BtcMRB_sound`: an instruction `p2BtcMRB` accepts is in `S_p2BtcMR`.
-/

namespace KrakenRefinement.Sim.P2.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact ⟨_, _, _, _, rfl⟩
    | exact absurd $h:ident Bool.false_ne_true))

theorem p2BtcMRB_sound {i : Instr} (h : p2BtcMRB i = true) : S_p2BtcMR i := by
  simp only [p2BtcMRB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h
  · exact .inl (by classify_sound btcMR16B h)
  · exact .inr (.inl (by classify_sound btcMR32B h))
  · exact .inr (.inr (by classify_sound btcMR64B h))

end KrakenRefinement.Sim.P2.Classify
