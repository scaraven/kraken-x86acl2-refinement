import KrakenRefinement.Sim.Forms.Bts16
import KrakenRefinement.Sim.Forms.Bts.Classify16

/-!
# Stage S3 (`Bts`): soundness of the 16-bit classifier

`bts16B_sound`: an instruction `bts16B` accepts is in `S_bts16`.
-/

namespace KrakenRefinement.Sim.Bts.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;> first | exact ⟨_, _, _, rfl⟩ | cases $h:ident))

theorem bts16B_sound {i : Instr} (h : bts16B i = true) : S_bts16 i := by
  simp only [bts16B, Bool.or_eq_true] at h
  rcases h with h | h | h | h
  · exact .inl (by classify_sound btsRR16B h)
  · exact .inr (.inl (by classify_sound btsRI16B h))
  · exact .inr (.inr (.inl (by classify_sound btcRR16B h)))
  · exact .inr (.inr (.inr (by classify_sound btcRI16B h)))

end KrakenRefinement.Sim.Bts.Classify
