import KrakenRefinement.Ext.SetX

/-!
# The operations upstream Kraken added are in no instruction set

Upstream Kraken (scaraven/kraken@f714b538) has operations the fork 6930e39c did not: `tzcnt`,
`lzcnt`, `bsr`, `popcnt`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`, and the AVX moves
`vmovaps`, `vmovdqa`. Stage S1 proved some of their forms (`doc/design/EXTEND-2.md`): the
register forms of `tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64, 32 and 16 bits (batch `S_bitCount`).
Every other form has no simulation proof, so none may be in an instruction set.
`not_extX_upstream_ops` checks this against `S_extX`, the largest set (it contains `S_xmss`,
`S_ext` and the AVX batches), by unfolding every instruction predicate, so a later batch that
admits one of them breaks this file.
-/

namespace KrakenRefinement.Ext

/-- The instructions whose operation upstream Kraken added after the fork, less the forms stage
S1 proved (the register forms of the bit counts at 64, 32 and 16 bits). -/
def upstreamOpB : Instr → Bool
  | .regular _ .W64 (.tzcnt (.low _ .W64) (.reg (.low _ .W64)))
  | .regular _ .W32 (.tzcnt (.low _ .W32) (.reg (.low _ .W32)))
  | .regular _ .W64 (.lzcnt (.low _ .W64) (.reg (.low _ .W64)))
  | .regular _ .W32 (.lzcnt (.low _ .W32) (.reg (.low _ .W32)))
  | .regular _ .W64 (.popcnt (.low _ .W64) (.reg (.low _ .W64)))
  | .regular _ .W32 (.popcnt (.low _ .W32) (.reg (.low _ .W32)))
  | .regular _ .W64 (.bsr (.low _ .W64) (.reg (.low _ .W64)))
  | .regular _ .W32 (.bsr (.low _ .W32) (.reg (.low _ .W32)))
  | .regular _ .W16 (.tzcnt (.low _ .W16) (.reg (.low _ .W16)))
  | .regular _ .W16 (.lzcnt (.low _ .W16) (.reg (.low _ .W16)))
  | .regular _ .W16 (.popcnt (.low _ .W16) (.reg (.low _ .W16)))
  | .regular _ .W16 (.bsr (.low _ .W16) (.reg (.low _ .W16))) => false
  | .regular _ _ (.tzcnt ..) | .regular _ _ (.lzcnt ..) | .regular _ _ (.bsr ..)
  | .regular _ _ (.popcnt ..) | .regular _ _ (.btc ..) | .regular _ _ (.xchg ..)
  | .regular _ _ (.rorx ..) | .regular _ _ (.shlx ..) | .regular _ _ (.shrx ..)
  | .regular _ _ (.sarx ..) | .avx _ _ (.vmovaps ..) | .avx _ _ (.vmovdqa ..) => true
  | _ => false

/-- No instruction of `S_extX` has an operation upstream Kraken added, except the forms stage S1
proved. -/
theorem extX_not_upstreamOp : ∀ i, S_extX i → upstreamOpB i = false := by
  unfold_instr_preds
  simp only [or_imp, forall_and, forall_exists_index, forall_eq_apply_imp_iff, and_imp]
  and_intros
  all_goals (intros; first | contradiction | (subst_vars; simp [upstreamOpB]; done) | skip)
  -- Forms over a parameter (`NarrowRR (o : BOp) w`): split one parameter at a time.
  all_goals (repeat' (first | (subst_vars; exact rfl) | cases_finite_local))

/-- No operation added by upstream Kraken after the fork is in `S_extX`, except the register forms
of the bit counts at 64, 32 and 16 bits (stage S1): the bit counts with a memory source or at 8
bits are not. -/
theorem not_extX_upstream_ops (aw w aw' : Width) (v : AvxWidth) :
    (∀ d m, ¬ S_extX (.regular aw w (.tzcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.tzcnt d x))) ∧
    (∀ d m, ¬ S_extX (.regular aw w (.lzcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.lzcnt d x))) ∧
    (∀ d m, ¬ S_extX (.regular aw w (.bsr d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.bsr d x))) ∧
    (∀ d m, ¬ S_extX (.regular aw w (.popcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.popcnt d x))) ∧
    (∀ d x, ¬ S_extX (.regular aw w (.btc d x))) ∧
    (∀ d x, ¬ S_extX (.regular aw w (.xchg d x))) ∧
    (∀ d x i, ¬ S_extX (.regular aw w (.rorx d x i))) ∧
    (∀ d x c, ¬ S_extX (.regular aw w (.shlx d x c))) ∧
    (∀ d x c, ¬ S_extX (.regular aw w (.shrx d x c))) ∧
    (∀ d x c, ¬ S_extX (.regular aw w (.sarx d x c))) ∧
    (∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))) ∧
    (∀ d s, ¬ S_extX (.avx aw' v (.vmovdqa d s))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rintro rfl d x h; exact absurd (extX_not_upstreamOp _ h)
        (by cases x <;> simp [upstreamOpB]))
    | (intros; intro h; exact absurd (extX_not_upstreamOp _ h) (by simp [upstreamOpB]))

end KrakenRefinement.Ext
