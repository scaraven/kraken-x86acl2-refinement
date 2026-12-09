import KrakenRefinement.Sim.Forms.MemIx
import KrakenRefinement.Sim.Forms.MemIx.Classify

/-!
# Stage S2 (`MemIx`): soundness of the classifier

`memIxB_sound`: an instruction `memIxB` accepts is in `S_memIx`.
-/

namespace KrakenRefinement.Sim.MemIx

theorem memIxB_sound {i : Instr} (h : memIxB i = true) : S_memIx i := by
  simp only [memIxB, Bool.or_eq_true] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · refine .inl ?_
    unfold movLoad32IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inl ?_)
    unfold movStore32IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inl ?_))
    unfold movMI64IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inl ?_)))
    unfold movMI32IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    unfold movMI16IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
    unfold movMI8IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
    unfold xorMR64IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold movLoad64IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
    unfold movStore64IxB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h

end KrakenRefinement.Sim.MemIx
