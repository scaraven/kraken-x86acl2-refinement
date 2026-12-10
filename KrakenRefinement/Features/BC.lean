import KrakenRefinement.Features.Guard

/-!
# Feature bounds of the `S_B`, `S_sse` and `S_C` batches

One lemma per batch: `feat_<b> : ∀ i, S_<b> i → featuresNeeded i ⊆ F`, by `feat_guard`. A batch
with a VEX-form operation (whose features depend on `usesHighVex`) has two lemmas, `feat_<b>` and
`feat_<b>_low : ∀ i, S_<b> i → usesHighVex i = false → featuresNeeded i ⊆ F'`, both through
`featuresAt` (`features_of_at`, `features_low_of_at`). A batch appended to `S_B` or `S_C` appends
its lemma(s) here and the names to the lists of `features_B` or `features_C`/`features_C_low`
(`Features/Sets.lean`).
-/

namespace KrakenRefinement.Features

open KrakenRefinement KrakenRefinement.Sim

theorem feat_rot816 : ∀ i, Sim.Rot816.S_rot816 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_addr32 : ∀ i, Sim.Addr32.S_addr32 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_string : ∀ i, Sim.Rep.S_string i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_sse : ∀ i, Sim.Sse.S_sse i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_vex : ∀ i, Sim.Vex.S_vex i → featuresNeeded i ⊆ [.avx, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vex_low : ∀ i, Sim.Vex.S_vex i → usesHighVex i = false → featuresNeeded i ⊆ [.avx] :=
  features_low_of_at (by feat_guard)

theorem feat_vexPadd :
    ∀ i, Sim.Vex.S_vexPadd i → featuresNeeded i ⊆ [.avx, .avx2, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vexPadd_low :
    ∀ i, Sim.Vex.S_vexPadd i → usesHighVex i = false → featuresNeeded i ⊆ [.avx, .avx2] :=
  features_low_of_at (by feat_guard)

theorem feat_mulx : ∀ i, Sim.Vex.S_mulx i → featuresNeeded i ⊆ [.bmi2] := by
  feat_guard

theorem feat_vexMem : ∀ i, Sim.Vex.S_vexMem i → featuresNeeded i ⊆ [.avx, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vexMem_low :
    ∀ i, Sim.Vex.S_vexMem i → usesHighVex i = false → featuresNeeded i ⊆ [.avx] :=
  features_low_of_at (by feat_guard)

theorem feat_mulxMem : ∀ i, Sim.MemSrc.S_mulxMem i → featuresNeeded i ⊆ [.bmi2] := by
  feat_guard

theorem feat_vpadddMem :
    ∀ i, Sim.MemSrc.S_vpadddMem i → featuresNeeded i ⊆ [.avx, .avx2, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vpadddMem_low :
    ∀ i, Sim.MemSrc.S_vpadddMem i → usesHighVex i = false → featuresNeeded i ⊆ [.avx, .avx2] :=
  features_low_of_at (by feat_guard)

theorem feat_bmi2 : ∀ i, Sim.Vex.S_bmi2 i → featuresNeeded i ⊆ [.bmi2] := by
  feat_guard

theorem feat_addrAnyX :
    ∀ i, Sim.AddrAny.S_addrAnyX i → featuresNeeded i ⊆ [.bmi2, .avx, .avx2, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_addrAnyX_low :
    ∀ i, Sim.AddrAny.S_addrAnyX i → usesHighVex i = false →
      featuresNeeded i ⊆ [.bmi2, .avx, .avx2] :=
  features_low_of_at (by feat_guard)

theorem feat_vexA :
    ∀ i, Sim.VexA.S_vexA i → featuresNeeded i ⊆ [.bmi2, .avx, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vexA_low :
    ∀ i, Sim.VexA.S_vexA i → usesHighVex i = false → featuresNeeded i ⊆ [.bmi2, .avx] :=
  features_low_of_at (by feat_guard)

theorem feat_addrAny32X :
    ∀ i, Sim.AddrAny32X.S_addrAny32X i →
      featuresNeeded i ⊆ [.bmi2, .avx, .avx2, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_addrAny32X_low :
    ∀ i, Sim.AddrAny32X.S_addrAny32X i → usesHighVex i = false →
      featuresNeeded i ⊆ [.bmi2, .avx, .avx2] :=
  features_low_of_at (by feat_guard)

theorem feat_rot816X : ∀ i, Sim.Rot816X.S_rot816X i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_vexStoreY :
    ∀ i, Sim.VexStoreY.S_vexStoreY i → featuresNeeded i ⊆ [.avx, .avx512f, .avx512vl] :=
  features_of_at (by intro high; cases high <;> feat_guard)

theorem feat_vexStoreY_low :
    ∀ i, Sim.VexStoreY.S_vexStoreY i → usesHighVex i = false → featuresNeeded i ⊆ [.avx] :=
  features_low_of_at (by feat_guard)

end KrakenRefinement.Features
