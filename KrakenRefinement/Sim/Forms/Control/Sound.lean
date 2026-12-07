import KrakenRefinement.Sim.Forms.Control
import KrakenRefinement.Sim.Forms.Control.Classify

/-!
# B5 `Control`: soundness of the Boolean classifiers

`controlB i = true → S_control i`, so `ProgIn` facts for `S_control` follow from a
`decide`-checkable statement about `controlB` (`progIn_of_all`).
-/

namespace KrakenRefinement.Sim.Control.Classify

theorem jmpRelB_sound {i : Instr} (h : jmpRelB i = true) : JmpRel i := by
  unfold jmpRelB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem callRegB_sound {i : Instr} (h : callRegB i = true) : CallReg i := by
  unfold callRegB at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h

theorem callGotB_sound {i : Instr} (h : callGotB i = true) : CallGot i := by
  unfold callGotB at h; split at h <;> first | exact ⟨_, rfl⟩ | cases h

theorem controlB_sound {i : Instr} (h : controlB i = true) : S_control i := by
  simp only [controlB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact .inl (jmpRelB_sound h)
  · exact .inr (.inl (callRegB_sound h))
  · exact .inr (.inr (callGotB_sound h))

end KrakenRefinement.Sim.Control.Classify
