import KrakenRefinement.Features.Guard
import KrakenRefinement.Manual.SetD

/-!
# Feature bounds of the `S_D` batches

One lemma per batch of `S_D` (`Manual/SetD.lean`): `feat_<b> : ∀ i, <B> i → featuresNeeded i ⊆ F`,
by `feat_guard`; a batch with a VEX-form operation also has `feat_<b>_low` (hypothesis
`usesHighVex i = false`), both through `featuresAt`. A batch appended to `S_D` appends its
lemma(s) here and its `feat_<b>` to the list of `features_D` (`Features/Sets.lean`; under the
hypothesis `S_D` needs the same features, so there is no set-level `_low` bound for it).
-/

namespace KrakenRefinement.Features

open KrakenRefinement KrakenRefinement.Sim

theorem feat_vexPsrldRI :
    ∀ i, Manual.VexPsrldRI i → featuresNeeded i ⊆ [.avx, .avx2, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vexPsrldRI_low :
    ∀ i, Manual.VexPsrldRI i → usesHighVex i = false → featuresNeeded i ⊆ [.avx, .avx2] :=
  features_low_of_at (by feat_guard)

theorem feat_vexMovqRR : ∀ i, Manual.VexMovqRR i → featuresNeeded i ⊆ [.avx, .avx512f] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vexMovqRR_low :
    ∀ i, Manual.VexMovqRR i → usesHighVex i = false → featuresNeeded i ⊆ [.avx] :=
  features_low_of_at (by feat_guard)

theorem feat_vexMovGpr : ∀ i, Manual.VexMovGpr i → featuresNeeded i ⊆ [.avx, .avx512f] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vexMovGpr_low :
    ∀ i, Manual.VexMovGpr i → usesHighVex i = false → featuresNeeded i ⊆ [.avx] :=
  features_low_of_at (by feat_guard)

theorem feat_sseShufRR : ∀ i, Manual.SseShufRR i → featuresNeeded i ⊆ [.ssse3, .sse41] := by
  feat_guard

theorem feat_shaRR : ∀ i, Manual.ShaRR i → featuresNeeded i ⊆ [.sha] := by
  feat_guard

theorem feat_evexMovRR : ∀ i, Manual.EvexMovRR i → featuresNeeded i ⊆ [.avx512f, .avx512vl] := by
  feat_guard

theorem feat_evexProrRI : ∀ i, Manual.EvexProrRI i → featuresNeeded i ⊆ [.avx512f, .avx512vl] := by
  feat_guard

theorem feat_evexPsrldZ : ∀ i, Manual.EvexPsrldZ i → featuresNeeded i ⊆ [.avx512f] := by
  feat_guard

theorem feat_evexTernRRI :
    ∀ i, Manual.EvexTernRRI i → featuresNeeded i ⊆ [.avx512f, .avx512vl] := by
  feat_guard

theorem feat_sseShufM : ∀ i, Manual.SseShufM i → featuresNeeded i ⊆ [.ssse3, .sse41] := by
  feat_guard

theorem feat_shaM : ∀ i, Manual.ShaM i → featuresNeeded i ⊆ [.sha] := by
  feat_guard

theorem feat_vexMovMem : ∀ i, Manual.VexMovMem i → featuresNeeded i ⊆ [.avx, .avx512f] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vexMovMem_low :
    ∀ i, Manual.VexMovMem i → usesHighVex i = false → featuresNeeded i ⊆ [.avx] :=
  features_low_of_at (by feat_guard)

theorem feat_evexMovMem : ∀ i, Manual.EvexMovMem i → featuresNeeded i ⊆ [.avx512f, .avx512vl] := by
  feat_guard

theorem feat_evexArithMem :
    ∀ i, Manual.EvexArithMem i → featuresNeeded i ⊆ [.avx512f, .avx512vl] := by
  feat_guard

end KrakenRefinement.Features
