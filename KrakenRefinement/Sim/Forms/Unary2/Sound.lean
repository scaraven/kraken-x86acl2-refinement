import KrakenRefinement.Sim.Forms.Unary2
import KrakenRefinement.Sim.Forms.Unary2.Classify

/-!
# Stage E2 (`Unary2`): soundness of the classifier

`unary2B_sound`: an instruction `unary2B` accepts is in `S_unary2`.
-/

namespace KrakenRefinement.Sim.Unary2.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;> first | exact ⟨_, _, rfl⟩ | cases $h:ident))

theorem unary2B_sound {i : Instr} (h : unary2B i = true) : S_unary2 i := by
  simp only [unary2B, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact .inl (by classify_sound neg64B h)
  · exact .inr (.inl (by classify_sound neg32B h))
  · exact .inr (.inr (.inl (by classify_sound dec64B h)))
  · exact .inr (.inr (.inr (.inl (by classify_sound dec32B h))))
  · exact .inr (.inr (.inr (.inr (.inl (by classify_sound mul64B h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by classify_sound mul32B h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound imul1_64B h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by classify_sound imul1_32B h)))))))

end KrakenRefinement.Sim.Unary2.Classify
