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
  split at $h:ident <;> first | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, _, _, rfl⟩ | cases $h:ident))

theorem bitCountB_sound {i : Instr} (h : bitCountB i = true) : S_bitCount i := by
  simp only [bitCountB, Bool.or_eq_true] at h
  unfold S_bitCount
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h
  · left; classify_sound tzcntRR64B h
  · (iterate 1 right); left; classify_sound tzcntRR32B h
  · (iterate 2 right); left; classify_sound lzcntRR64B h
  · (iterate 3 right); left; classify_sound lzcntRR32B h
  · (iterate 4 right); left; classify_sound popcntRR64B h
  · (iterate 5 right); left; classify_sound popcntRR32B h
  · (iterate 6 right); left; classify_sound bsrRR64B h
  · (iterate 7 right); left; classify_sound bsrRR32B h
  · (iterate 8 right); left; classify_sound tzcntRR16B h
  · (iterate 9 right); left; classify_sound lzcntRR16B h
  · (iterate 10 right); left; classify_sound popcntRR16B h
  · (iterate 11 right); left; classify_sound bsrRR16B h
  · (iterate 12 right); left; classify_sound tzcntRM64B h
  · (iterate 13 right); left; classify_sound lzcntRM64B h
  · (iterate 14 right); left; classify_sound popcntRM64B h
  · (iterate 15 right); left; classify_sound bsrRM64B h
  · (iterate 16 right); left; classify_sound tzcntRM32B h
  · (iterate 17 right); left; classify_sound lzcntRM32B h
  · (iterate 18 right); left; classify_sound popcntRM32B h
  · (iterate 19 right); left; classify_sound bsrRM32B h
  · (iterate 20 right); left; classify_sound tzcntRM16B h
  · (iterate 21 right); left; classify_sound lzcntRM16B h
  · (iterate 22 right); left; classify_sound popcntRM16B h
  · (iterate 23 right); classify_sound bsrRM16B h

end KrakenRefinement.Sim.BitCount.Classify
