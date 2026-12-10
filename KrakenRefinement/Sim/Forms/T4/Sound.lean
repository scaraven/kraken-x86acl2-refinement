import KrakenRefinement.Sim.Forms.T4
import KrakenRefinement.Sim.Forms.T4.Classify

/-!
# Stage T4 (round 3, `S_t4Mul`): soundness of the classifier

`t4MulB_sound`: an instruction `t4MulB` accepts is in `S_t4Mul`.
-/

namespace KrakenRefinement.Sim.T4.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, _, _, rfl⟩ | exact ⟨_, _, _, _, _, rfl⟩
    | exact absurd $h:ident Bool.false_ne_true))

theorem t4MulB_sound {i : Instr} (h : t4MulB i = true) : S_t4Mul i := by
  simp only [t4MulB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h
  · exact .inl (by classify_sound mulM8B h)
  · exact .inr (.inl (by classify_sound imul1M8B h))
  · exact .inr (.inr (.inl (by classify_sound mulM16B h)))
  · exact .inr (.inr (.inr (.inl (by classify_sound imul1M16B h))))
  · exact .inr (.inr (.inr (.inr (.inl (by classify_sound imulRM16B h)))))
  · exact .inr (.inr (.inr (.inr (.inr (by classify_sound imulRMI16B h)))))

end KrakenRefinement.Sim.T4.Classify
