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

theorem testRI64B_sound {i : Instr} (h : testRI64B i = true) : TestRI64 i := by
  unfold testRI64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem testRI32B_sound {i : Instr} (h : testRI32B i = true) : TestRI32 i := by
  unfold testRI32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem inc32B_sound {i : Instr} (h : inc32B i = true) : Inc32 i := by
  unfold inc32B at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h

theorem not32B_sound {i : Instr} (h : not32B i = true) : Not32 i := by
  unfold not32B at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h

theorem cmov32B_sound {i : Instr} (h : cmov32B i = true) : Cmov32 i := by
  unfold cmov32B at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h

theorem imul32B_sound {i : Instr} (h : imul32B i = true) : Imul32 i := by
  unfold imul32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem imulRI64B_sound {i : Instr} (h : imulRI64B i = true) : ImulRI64 i := by
  unfold imulRI64B at h
  split at h
  · exact ⟨_, _, _, _, _, .inl rfl, rfl⟩
  · exact ⟨_, _, _, _, _, .inr ⟨rfl, rfl⟩, rfl⟩
  · cases h

theorem imulRI32B_sound {i : Instr} (h : imulRI32B i = true) : ImulRI32 i := by
  unfold imulRI32B at h
  split at h
  · exact ⟨_, _, _, _, _, .inl rfl, rfl⟩
  · exact ⟨_, _, _, _, _, .inr ⟨rfl, rfl⟩, rfl⟩
  · cases h

/-- An instruction `reg32B` accepts is in `S_reg32`. -/
theorem reg32B_sound {i : Instr} (h : reg32B i = true) : S_reg32 i := by
  simp only [reg32B, Bool.or_eq_true] at h
  unfold S_reg32
  rcases h with (((((((((((((((( h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
    h) | h) | h) | h)
  · exact .inl (subRR32B_sound h)
  · exact .inr <| .inl (andRR32B_sound h)
  · exact .inr <| .inr <| .inl (cmpRR32B_sound h)
  · exact .inr <| .inr <| .inr <| .inl (orRI64B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inl (xorRI64B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl (addRI32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl (subRI32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl (andRI32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl (xorRI32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      (testRI64B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      (testRI32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inl (inc32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inl (not32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inr <| .inl (cmov32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inr <| .inr <| .inl (imul32B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inr <| .inr <| .inr <| .inl (imulRI64B_sound h)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inr <| .inr <| .inr <| .inr <| .inr (imulRI32B_sound h)

end KrakenRefinement.Sim.Reg32
