import KrakenRefinement.Sim.Forms.Bt
import KrakenRefinement.Sim.Forms.Bt.Classify

/-!
# Stage E11 (`Bt`): soundness of the classifier

`btB_sound`: an instruction `btB` accepts is in `S_bt`.
-/

namespace KrakenRefinement.Sim.Bt.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;> first | exact ⟨_, _, _, rfl⟩ | cases $h:ident))

theorem btB_sound {i : Instr} (h : btB i = true) : S_bt i := by
  simp only [btB, Bool.or_eq_true] at h
  rcases h with h | h | h | h
  · exact .inl (by classify_sound btRR64B h)
  · exact .inr (.inl (by classify_sound btRR32B h))
  · exact .inr (.inr (.inl (by classify_sound btRI64B h)))
  · exact .inr (.inr (.inr (by classify_sound btRI32B h)))

end KrakenRefinement.Sim.Bt.Classify
