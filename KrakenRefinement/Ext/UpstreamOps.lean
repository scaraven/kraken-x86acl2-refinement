import KrakenRefinement.Ext.SetX

/-!
# The operations upstream Kraken added are in no instruction set

Upstream Kraken (scaraven/kraken@f714b538) has operations the fork 6930e39c did not: `tzcnt`,
`lzcnt`, `bsr`, `popcnt`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`, and the AVX moves
`vmovaps`, `vmovdqa`. Apart from `btc` none of them has a simulation proof, so none may be in an
instruction set. `btc` (stage S3, `S_bts`, `S_bts16`) is proved only with a register destination
at width 64, 32 or 16 and a register or immediate offset; its memory forms and its 8-bit forms
stay out.
`not_extX_upstream_ops` checks this against `S_extX`, the largest set (it contains `S_xmss`,
`S_ext` and the AVX batches), by unfolding every instruction predicate, so a later batch that
admits one of them breaks this file.
-/

namespace KrakenRefinement.Ext

/-- The instructions whose operation upstream Kraken added after the fork, except the `btc`
forms of `S_bts` and `S_bts16` (register base at W64, W32, W16). -/
def upstreamOpB : Instr → Bool
  | .regular _ _ (.tzcnt ..) | .regular _ _ (.lzcnt ..) | .regular _ _ (.bsr ..)
  | .regular _ _ (.popcnt ..) | .regular _ _ (.btc (.mem _) _)
  | .regular _ _ (.btc _ (.regOrMem (.mem _))) | .regular _ .W8 (.btc ..)
  | .regular _ _ (.xchg ..)
  | .regular _ _ (.rorx ..) | .regular _ _ (.shlx ..) | .regular _ _ (.shrx ..)
  | .regular _ _ (.sarx ..) | .avx _ _ (.vmovaps ..) | .avx _ _ (.vmovdqa ..) => true
  | _ => false

/-- No instruction of `S_extX` has an operation upstream Kraken added. -/
theorem extX_not_upstreamOp : ∀ i, S_extX i → upstreamOpB i = false := by
  unfold_instr_preds
  simp only [or_imp, forall_and, forall_exists_index, forall_eq_apply_imp_iff, and_imp]
  and_intros
  all_goals (intros; first | contradiction | (subst_vars; simp [upstreamOpB]; done) | skip)
  -- Forms over a parameter (`NarrowRR (o : BOp) w`): split one parameter at a time.
  all_goals (repeat' (first | (subst_vars; exact rfl) | cases_finite_local))

/-- No operation added by upstream Kraken after the fork is in `S_extX`, except `btc` on a 64-, 32-
or 16-bit register destination with a register or immediate offset (stage S3). -/
theorem not_extX_upstream_ops (aw w aw' : Width) (v : AvxWidth) :
    (∀ d x, ¬ S_extX (.regular aw w (.tzcnt d x))) ∧
    (∀ d x, ¬ S_extX (.regular aw w (.lzcnt d x))) ∧
    (∀ d x, ¬ S_extX (.regular aw w (.bsr d x))) ∧
    (∀ d x, ¬ S_extX (.regular aw w (.popcnt d x))) ∧
    (∀ m x, ¬ S_extX (.regular aw w (.btc (.mem m) x))) ∧
    (∀ d m, ¬ S_extX (.regular aw w (.btc d (.regOrMem (.mem m))))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.btc d x))) ∧
    (∀ d x, ¬ S_extX (.regular aw w (.xchg d x))) ∧
    (∀ d x i, ¬ S_extX (.regular aw w (.rorx d x i))) ∧
    (∀ d x c, ¬ S_extX (.regular aw w (.shlx d x c))) ∧
    (∀ d x c, ¬ S_extX (.regular aw w (.shrx d x c))) ∧
    (∀ d x c, ¬ S_extX (.regular aw w (.sarx d x c))) ∧
    (∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))) ∧
    (∀ d s, ¬ S_extX (.avx aw' v (.vmovdqa d s))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rintro rfl d x h <;> have hb := extX_not_upstreamOp _ h <;>
        cases d <;> cases x <;> (try rename_i y; cases y) <;> simp [upstreamOpB] at hb)
    | (intro d m h; have hb := extX_not_upstreamOp _ h; cases d <;> simp [upstreamOpB] at hb)
    | (intros; intro h; exact absurd (extX_not_upstreamOp _ h) (by simp [upstreamOpB]))

end KrakenRefinement.Ext
