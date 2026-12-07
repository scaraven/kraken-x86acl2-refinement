import KrakenRefinement.Sim.Forms.AluReg
import KrakenRefinement.Sim.Forms.AluReg.Classify

/-!
# Batch B1 (`AluReg`): soundness of the classifier

`aluRegB_sound`: an instruction `aluRegB` accepts is in `S_aluReg`.
-/

namespace KrakenRefinement.Sim.AluReg.Classify

theorem aluRegB_sound {i : Instr} (h : aluRegB i = true) : S_aluReg i := by
  simp only [aluRegB, Bool.or_eq_true] at h
  rcases h with (((((h | (h | h) | h) | h) | h) | h) | h)
  · refine .inl ?_
    unfold testRR64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inl (.inl ?_))
    unfold orRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inl (.inr (.inl ?_)))
    unfold addRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inl (.inr (.inr ?_)))
    unfold testRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inl ?_))
    unfold movRR64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inl ?_)))
    unfold movRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    unfold cmov64B at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr ?_))))
    unfold imul64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

end KrakenRefinement.Sim.AluReg.Classify
