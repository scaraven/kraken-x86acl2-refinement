import KrakenRefinement.Sim.Forms.T4.Shxd16Forms
import KrakenRefinement.Sim.Forms.T4.ClassifyShxd16

/-!
# Stage T4 (round 3, `S_t4Shxd16`): soundness of the classifier

`t4Shxd16B_sound`: an instruction `t4Shxd16B` accepts is in `S_t4Shxd16`.
-/

namespace KrakenRefinement.Sim.T4.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, _, _, rfl⟩
    | exact absurd $h:ident Bool.false_ne_true))

theorem t4Shxd16B_sound {i : Instr} (h : t4Shxd16B i = true) : S_t4Shxd16 i := by
  simp only [t4Shxd16B, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h
  · exact .inl (by classify_sound shldI16B h)
  · exact .inr (.inl (by classify_sound shldCL16B h))
  · exact .inr (.inr (.inl (by classify_sound shrdI16B h)))
  · exact .inr (.inr (.inr (by classify_sound shrdCL16B h)))

end KrakenRefinement.Sim.T4.Classify
