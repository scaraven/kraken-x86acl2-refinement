import KrakenRefinement.Features.Guard
import KrakenRefinement.Manual.SetD

/-!
# Feature bounds of the `S_D` batches

One lemma per batch of `S_D` (`Manual/SetD.lean`): `feat_<b> : ∀ i, <B> i → featuresNeeded i ⊆ F`,
by `feat_guard`. A batch appended to `S_D` appends its lemma here and its name to the list of
`features_D` (`Features/Sets.lean`).
-/

namespace KrakenRefinement.Features

open KrakenRefinement KrakenRefinement.Sim

theorem feat_vexPsrldRI : ∀ i, Manual.VexPsrldRI i → featuresNeeded i ⊆ [.avx, .avx2] := by
  feat_guard

theorem feat_vexMovqRR : ∀ i, Manual.VexMovqRR i → featuresNeeded i ⊆ [.avx] := by
  feat_guard

theorem feat_vexMovGpr : ∀ i, Manual.VexMovGpr i → featuresNeeded i ⊆ [.avx] := by
  feat_guard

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

theorem feat_evexTernRRI : ∀ i, Manual.EvexTernRRI i → featuresNeeded i ⊆ [.avx512f, .avx512vl] := by
  feat_guard

end KrakenRefinement.Features
