import KrakenRefinement.Sim.Forms.Bts
import KrakenRefinement.Sim.Forms.Bts.Classify

/-!
# Stage S3 (`Bts`): soundness of the classifier

`btsB_sound`: an instruction `btsB` accepts is in `S_bts`.
-/

namespace KrakenRefinement.Sim.Bts.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;> first | exact ⟨_, _, _, rfl⟩ | cases $h:ident))

theorem btsB_sound {i : Instr} (h : btsB i = true) : S_bts i := by
  simp only [btsB, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact .inl (by classify_sound btsRR64B h)
  · exact .inr (.inl (by classify_sound btsRR32B h))
  · exact .inr (.inr (.inl (by classify_sound btsRI64B h)))
  · exact .inr (.inr (.inr (.inl (by classify_sound btsRI32B h))))
  · exact .inr (.inr (.inr (.inr (.inl (by classify_sound btcRR64B h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by classify_sound btcRR32B h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound btcRI64B h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by classify_sound btcRI32B h)))))))

end KrakenRefinement.Sim.Bts.Classify
