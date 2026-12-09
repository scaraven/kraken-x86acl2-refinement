import KrakenRefinement.Sim.Forms.BitCount
import KrakenRefinement.Sim.Forms.BitCount.Classify

/-!
# Stage S1 (`BitCount`): soundness of the classifier

`bitCountB_sound`: an instruction `bitCountB` accepts is in `S_bitCount`.
-/

namespace KrakenRefinement.Sim.BitCount.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;> first | exact ⟨_, _, _, rfl⟩ | cases $h:ident))

theorem bitCountB_sound {i : Instr} (h : bitCountB i = true) : S_bitCount i := by
  simp only [bitCountB, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl (by classify_sound tzcntRR64B h)
  · exact .inr (.inl (by classify_sound tzcntRR32B h))
  · exact .inr (.inr (.inl (by classify_sound lzcntRR64B h)))
  · exact .inr (.inr (.inr (.inl (by classify_sound lzcntRR32B h))))
  · exact .inr (.inr (.inr (.inr (.inl (by classify_sound popcntRR64B h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by classify_sound popcntRR32B h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound bsrRR64B h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by classify_sound bsrRR32B h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound tzcntRR16B h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound lzcntRR16B h))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (by classify_sound popcntRR16B h)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (by classify_sound bsrRR16B h)))))))))))

end KrakenRefinement.Sim.BitCount.Classify
