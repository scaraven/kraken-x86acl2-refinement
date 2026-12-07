import KrakenRefinement.Sim.Pilot
import KrakenRefinement.Sim.Lib.Classify

/-!
# Soundness of the Boolean classifiers

`pilotB i = true → S_pilot i`, so `ProgIn S_pilot p` for a concrete `p` follows from a
`decide`-checkable statement about `pilotB` (`progIn_of_all`).
-/

namespace KrakenRefinement.Sim.Classify

theorem addRRB_sound {i : Instr} (h : addRRB i = true) : AddRR i := by
  unfold addRRB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem movLoadB_sound {i : Instr} (h : movLoadB i = true) : MovLoad i := by
  unfold movLoadB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem movStoreB_sound {i : Instr} (h : movStoreB i = true) : MovStore i := by
  unfold movStoreB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem jccB_sound {i : Instr} (h : jccB i = true) : Jcc i := by
  unfold jccB at h; split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h

theorem callB_sound {i : Instr} (h : callB i = true) : Call i := by
  unfold callB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem retB_sound {i : Instr} (h : retB i = true) : Ret i := by
  unfold retB at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h

theorem movLoadIdxB_sound {i : Instr} (h : movLoadIdxB i = true) : MovLoadIdx i := by
  unfold movLoadIdxB at h; split at h <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases h

theorem movStoreIdxB_sound {i : Instr} (h : movStoreIdxB i = true) : MovStoreIdx i := by
  unfold movStoreIdxB at h; split at h <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases h

theorem pilotB_sound {i : Instr} (h : pilotB i = true) : S_pilot i := by
  simp only [pilotB, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact .inl (addRRB_sound h)
  · exact .inr (.inl (movLoadB_sound h))
  · exact .inr (.inr (.inl (movStoreB_sound h)))
  · exact .inr (.inr (.inr (.inl (jccB_sound h))))
  · exact .inr (.inr (.inr (.inr (.inl (callB_sound h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (retB_sound h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (movLoadIdxB_sound h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (movStoreIdxB_sound h)))))))

theorem not_popToRsp {i : Instr} (h : popToRspB i = false) : ¬ PopToRsp i := by
  unfold popToRspB at h
  split at h <;> simp_all [PopToRsp]

theorem progIn_of_all {S : Instr → Prop} {f : Instr → Bool} (hf : ∀ i, f i = true → S i)
    {p : Program} (h : allInstrs f p = true) : ProgIn S p := by
  intro k i hk
  have hmem : (Kraken.Directive.instr i : Directive) ∈ p := List.mem_of_getElem? hk
  have := List.all_eq_true.1 h _ hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨hf i this.1, not_popToRsp this.2⟩

end KrakenRefinement.Sim.Classify
