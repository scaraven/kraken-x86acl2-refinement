import KrakenRefinement.Sim.Forms.ExtMisc
import KrakenRefinement.Sim.Forms.ExtMisc.Classify

/-!
# Stage E4 (`ExtMisc`): soundness of the classifier

`extMiscB_sound`: an instruction `extMiscB` accepts is in `S_extMisc`.
-/

namespace KrakenRefinement.Sim.ExtMisc.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact ⟨_, _, rfl⟩ | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, _, _, rfl⟩
    | exact absurd $h:ident Bool.false_ne_true))

theorem extMiscB_sound {i : Instr} (h : extMiscB i = true) : S_extMisc i := by
  simp only [extMiscB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl (by classify_sound movsx8R32B h)
  · exact .inr (.inl (by classify_sound movsx16R32B h))
  · exact .inr (.inr (.inl (by classify_sound movsx8R64B h)))
  · exact .inr (.inr (.inr (.inl (by classify_sound movsx16R64B h))))
  · exact .inr (.inr (.inr (.inr (.inl (by classify_sound movsxd64RB h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by classify_sound movsx8M64B h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound movsx16M64B h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound movsxd64MB h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound cldB h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound stdB h))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound nopNB h)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound jmpRegB h))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound jmpMemB h)))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound callMemB h))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound bswap64B h)))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (by classify_sound bswap32B h)))))))))))))))

end KrakenRefinement.Sim.ExtMisc.Classify
