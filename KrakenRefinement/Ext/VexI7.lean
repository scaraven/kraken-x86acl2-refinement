import KrakenRefinement.Ext.SetX

/-!
# I-7's static exclusion, stated for `S_extX`

Decision D-Q (i) kept the VEX.256 stores `vmovups`/`vmovdqu [m], ymm` out of the extended set
(issue I-7; the model's side is in `Model/Forms/Vex/StoreI7.lean`). Stage P4 fixed the model
(the translator's `wme-size` override, `Model/Forms/Vex/StoreY.lean`) and proved these stores at
address size 64 and at address size 32 with a base register or none (`Sim.VexStoreY.S_vexStoreY`).
`not_extX_ymm_store` checks against the whole of `S_extX` that the rest (a memory source at any
address size, address size 16, and a `rip` base at address size 32) stays out, so a batch appended to `S_C` (or to `S_sse`) that admits
such a store breaks this file.
-/

namespace KrakenRefinement.Ext

/-- No VEX.256 `vmovups`/`vmovdqu` with a memory destination is in `S_extX` when its source is
memory (any address size), or when its address size is 16 or 8, or 32 with a `rip` base. -/
theorem not_extX_ymm_store (aw : Width) (m : AddrExpr) (src : AvxRegOrMem .W256) :
    ((∃ m', src = .mem m') ∨ (aw ≠ .W64 ∧ (aw ≠ .W32 ∨ m.base = some .rip))) →
      ¬ S_extX (.avx aw .W256 (.vmovups (.mem m) src)) ∧
        ¬ S_extX (.avx aw .W256 (.vmovdqu (.mem m) src)) := by
  obtain ⟨b, ix, e⟩ := m
  rintro (⟨m', rfl⟩ | ⟨hm, hm2⟩)
  -- Shape-independent: unfold every batch predicate of `S_sse` and `S_C` and let `simp` refute
  -- each disjunct by constructor or operand mismatch, so appending a batch needs no edit here.
  · constructor <;>
    · rintro (h | h | h)
      · exact ext_not_vex _ h rfl
      all_goals revert h; unfold_instr_preds; simp
  · constructor <;>
    · rintro (h | h | h)
      · exact ext_not_vex _ h rfl
      all_goals
        revert h; unfold_instr_preds
        cases aw <;> simp at hm hm2 <;> (try subst hm2) <;> simp
        -- the address-size-32 rows of `S_vexStoreY` take their base from `Option.map RegOrRip.reg`
        all_goals rintro (_ | _) h <;> cases h

end KrakenRefinement.Ext
