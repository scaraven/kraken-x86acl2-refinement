import KrakenRefinement.Sim.Forms.T4.Shxd16M
import KrakenRefinement.Sim.Forms.T4.ClassifyShxd16M

/-!
# Stage T4 (round 3, `S_t4Shxd16M`): soundness of the classifier

`t4Shxd16MB_sound`: an instruction `t4Shxd16MB` accepts is in `S_t4Shxd16M`.
-/

namespace KrakenRefinement.Sim.T4.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact ⟨_, _, _, _, rfl⟩ | exact ⟨_, _, _, _, _, rfl⟩
    | exact absurd $h:ident Bool.false_ne_true))

theorem t4Shxd16MB_sound {i : Instr} (h : t4Shxd16MB i = true) : S_t4Shxd16M i := by
  simp only [t4Shxd16MB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h
  · exact .inl (by classify_sound shldMI16B h)
  · exact .inr (.inl (by classify_sound shldMCL16B h))
  · exact .inr (.inr (.inl (by classify_sound shrdMI16B h)))
  · exact .inr (.inr (.inr (by classify_sound shrdMCL16B h)))

end KrakenRefinement.Sim.T4.Classify
