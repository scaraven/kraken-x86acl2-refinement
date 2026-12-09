import KrakenRefinement.Ext.SetX

/-!
# I-7's static exclusion, stated for `S_extX`

Decision D-Q (i) keeps the VEX.256 stores `vmovups`/`vmovdqu [m], ymm` out of the extended set
(issue I-7; the model's side is in `Model/Forms/Vex/StoreI7.lean`). `not_extX_ymm_store` checks it
against the whole of `S_extX`, so a batch appended to `S_C` (or to `S_sse`) that admits such a store
breaks this file.
-/

namespace KrakenRefinement.Ext

/-- No VEX.256 `vmovups`/`vmovdqu` with a memory destination is in `S_extX`. -/
theorem not_extX_ymm_store (aw : Width) (m : AddrExpr) (src : AvxRegOrMem .W256) :
    ¬ S_extX (.avx aw .W256 (.vmovups (.mem m) src)) ∧
      ¬ S_extX (.avx aw .W256 (.vmovdqu (.mem m) src)) := by
  constructor <;>
  · rintro (h | (⟨_, _, _, h | h | h | h⟩ | ⟨_, _, _, _, h | h | h | h⟩ |
      ⟨_, _, _, _, h | h | h | h⟩) | (h | ⟨_, _, _, h | h | h | h⟩ | ⟨_, _, h⟩))
    · exact ext_not_vex _ h rfl
    all_goals first | exact h | cases h

end KrakenRefinement.Ext
