import KrakenRefinement.Sim.Forms.Reg32
import KrakenRefinement.Sim.Forms.Reg32.Classify

/-!
# Batch `Reg32`: soundness of the classifier `reg32B`
-/

namespace KrakenRefinement.Sim.Reg32

theorem subRR32B_sound {i : Instr} (h : subRR32B i = true) : SubRR32 i := by
  unfold subRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem andRR32B_sound {i : Instr} (h : andRR32B i = true) : AndRR32 i := by
  unfold andRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem cmpRR32B_sound {i : Instr} (h : cmpRR32B i = true) : CmpRR32 i := by
  unfold cmpRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem orRI64B_sound {i : Instr} (h : orRI64B i = true) : OrRI64 i := by
  unfold orRI64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem xorRI64B_sound {i : Instr} (h : xorRI64B i = true) : XorRI64 i := by
  unfold xorRI64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem addRI32B_sound {i : Instr} (h : addRI32B i = true) : AddRI32 i := by
  unfold addRI32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem subRI32B_sound {i : Instr} (h : subRI32B i = true) : SubRI32 i := by
  unfold subRI32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem andRI32B_sound {i : Instr} (h : andRI32B i = true) : AndRI32 i := by
  unfold andRI32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem xorRI32B_sound {i : Instr} (h : xorRI32B i = true) : XorRI32 i := by
  unfold xorRI32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

/-- An instruction `reg32B` accepts is in `S_reg32`. -/
theorem reg32B_sound {i : Instr} (h : reg32B i = true) : S_reg32 i := by
  simp only [reg32B, Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact .inl (subRR32B_sound h)
  · exact .inr (.inl (andRR32B_sound h))
  · exact .inr (.inr (.inl (cmpRR32B_sound h)))
  · exact .inr (.inr (.inr (.inl (orRI64B_sound h))))
  · exact .inr (.inr (.inr (.inr (.inl (xorRI64B_sound h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (addRI32B_sound h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (subRI32B_sound h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (andRI32B_sound h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (xorRI32B_sound h))))))))

end KrakenRefinement.Sim.Reg32
