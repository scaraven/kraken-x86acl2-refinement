import KrakenRefinement.Sim.Forms.T4.BtcM
import KrakenRefinement.Sim.Forms.T4.ClassifyBtcM

/-!
# Stage T4 (round 3, `S_t4BtcM`): soundness of the classifier

`t4BtcMB_sound`: an instruction `t4BtcMB` accepts is in `S_t4BtcM`.
-/

namespace KrakenRefinement.Sim.T4.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact ⟨_, _, _, _, rfl⟩
    | exact absurd $h:ident Bool.false_ne_true))

theorem t4BtcMB_sound {i : Instr} (h : t4BtcMB i = true) : S_t4BtcM i := by
  simp only [t4BtcMB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h
  · exact .inl (by classify_sound btcMI16B h)
  · exact .inr (.inl (by classify_sound btcMI32B h))
  · exact .inr (.inr (by classify_sound btcMI64B h))

end KrakenRefinement.Sim.T4.Classify
