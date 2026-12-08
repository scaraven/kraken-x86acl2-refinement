import KrakenRefinement.Sim.Forms.Addr32
import KrakenRefinement.Sim.Forms.Addr32.Classify

/-!
# Stage E5 (`Addr32`): soundness of the classifier

`addr32B_sound`: an instruction `addr32B` accepts is in `S_addr32`.
-/

namespace KrakenRefinement.Sim.Addr32.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;> first | exact ⟨_, _, _, _, rfl⟩ | cases $h:ident))

theorem addr32B_sound {i : Instr} (h : addr32B i = true) : S_addr32 i := by
  simp only [addr32B, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (by classify_sound lea64AB h)
  · exact .inr (by classify_sound lea32AB h)

end KrakenRefinement.Sim.Addr32.Classify
