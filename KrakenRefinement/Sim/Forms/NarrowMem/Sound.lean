import KrakenRefinement.Sim.Forms.NarrowMem
import KrakenRefinement.Sim.Forms.NarrowMem.Classify

/-!
# B4 `NarrowMem`: soundness of the classifier `narrowMemB`
-/

namespace KrakenRefinement.Sim.NarrowMem

theorem narrowMemB_sound {i : Instr} (h : narrowMemB i = true) : S_narrowMem i := by
  simp only [narrowMemB, Bool.or_eq_true] at h
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · refine .inl ?_
    unfold movStore8B at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inl ?_)
    unfold movStore16B at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inl ?_))
    unfold movMI64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inl ?_)))
    unfold movMI16B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    unfold movMI8B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
    unfold movzx8RB at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
    unfold movzx16RB at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold movzx8MB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
    unfold movzx16MB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
    unfold xorMI8B at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    unfold cmpMI8B at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))
    unfold lea32B at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))))))
    unfold movzx8HB at h
    split at h <;> first
      | exact ⟨_, _, .inl rfl, rfl⟩ | exact ⟨_, _, .inr (.inl rfl), rfl⟩
      | exact ⟨_, _, .inr (.inr (.inl rfl)), rfl⟩ | exact ⟨_, _, .inr (.inr (.inr rfl)), rfl⟩
      | cases h

end KrakenRefinement.Sim.NarrowMem
