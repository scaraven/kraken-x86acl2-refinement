import KrakenRefinement.Ext.SetX

/-!
# The operations upstream Kraken added are in no instruction set

Upstream Kraken (scaraven/kraken@f714b538) has operations the fork 6930e39c did not: `tzcnt`,
`lzcnt`, `bsr`, `popcnt`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`, and the AVX moves
`vmovaps`, `vmovdqa`. Apart from `btc` none of them has a simulation proof, so none may be in an
instruction set. `btc` (stage S3, `S_bts`, `S_bts16`) is proved only with a register destination
at width 64, 32 or 16 and a register or immediate offset; its memory forms and its 8-bit forms
stay out.
`vmovaps`, `vmovdqa`. Stage S1 proved some of their forms (`doc/design/EXTEND-2.md`): the
register forms of `tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64, 32 and 16 bits, and the same with a
memory source `[b + ix + e]` at address size 64 (batch `S_bitCount`), and the register forms of
`shlx`, `sarx`, `shrx` and `rorx` at 64 and 32 bits (batch `S_bmi2`).
Every other form has no simulation proof, so none may be in an instruction set.
`not_extX_upstream_ops` checks this against `S_extX`, the largest set (it contains `S_xmss`,
`S_ext` and the AVX batches), by unfolding every instruction predicate, so a later batch that
admits one of them breaks this file.
-/

namespace KrakenRefinement.Ext

/-- The instructions whose operation upstream Kraken added after the fork, except the `btc`
forms of `S_bts` and `S_bts16` (register base at W64, W32, W16). -/
/-- The instructions whose operation upstream Kraken added after the fork, less the forms stage
S1 proved (the bit counts at 64, 32 and 16 bits with a register source, or a memory source
`[b + ix + e]` at address size 64; `shlx`/`sarx`/`shrx`/`rorx` at 64 and 32 bits with register
operands). -/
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
  | .regular _ .W16 (.bsr (.low _ .W16) (.reg (.low _ .W16)))
  | .regular .W64 .W64 (.tzcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W32 (.tzcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W16 (.tzcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W64 (.lzcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W32 (.lzcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W16 (.lzcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W64 (.popcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W32 (.popcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W16 (.popcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W64 (.bsr (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W32 (.bsr (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W64 .W16 (.bsr (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩))
  | .regular _ .W64 (.shlx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64))
  | .regular _ .W64 (.sarx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64))
  | .regular _ .W64 (.shrx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64))
  | .regular _ .W32 (.shlx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32))
  | .regular _ .W32 (.sarx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32))
  | .regular _ .W32 (.shrx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32))
  | .regular _ .W64 (.rorx (.low _ .W64) (.reg (.low _ .W64)) _)
  | .regular _ .W32 (.rorx (.low _ .W32) (.reg (.low _ .W32)) _) => false
  | .regular _ _ (.tzcnt ..) | .regular _ _ (.lzcnt ..) | .regular _ _ (.bsr ..)
  | .regular _ _ (.popcnt ..) | .regular _ _ (.btc (.mem _) _)
  | .regular _ _ (.btc _ (.regOrMem (.mem _))) | .regular _ .W8 (.btc ..)
  | .regular _ _ (.xchg ..)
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
/-- No operation added by upstream Kraken after the fork is in `S_extX`, except the bit counts at
64, 32 and 16 bits with a register source or a memory source `[b + ix + e]` at address size 64
and `shlx`/`sarx`/`shrx`/`rorx` with register operands at 64 and 32 bits (stage S1): the bit
counts at 8 bits, at address size 32, or with a memory operand without a base register
(rip-relative or index only), and the BMI2 operations with a memory source or at 8 or 16 bits,
are not. -/
theorem not_extX_upstream_ops (aw w aw' : Width) (v : AvxWidth) :
    (∀ d m, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) →
      ¬ S_extX (.regular aw w (.tzcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.tzcnt d x))) ∧
    (∀ d m, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) →
      ¬ S_extX (.regular aw w (.lzcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.lzcnt d x))) ∧
    (∀ d m, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) →
      ¬ S_extX (.regular aw w (.bsr d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.bsr d x))) ∧
    (∀ d m, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) →
      ¬ S_extX (.regular aw w (.popcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.popcnt d x))) ∧
    (∀ d x, ¬ S_extX (.regular aw w (.btc d x))) ∧
    (∀ d x, ¬ S_extX (.regular aw w (.xchg d x))) ∧
    (∀ d m i, ¬ S_extX (.regular aw w (.rorx d (.mem m) i))) ∧
    (w = .W8 ∨ w = .W16 → ∀ d x i, ¬ S_extX (.regular aw w (.rorx d x i))) ∧
    (∀ d m c, ¬ S_extX (.regular aw w (.shlx d (.mem m) c))) ∧
    (w = .W8 ∨ w = .W16 → ∀ d x c, ¬ S_extX (.regular aw w (.shlx d x c))) ∧
    (∀ d m c, ¬ S_extX (.regular aw w (.shrx d (.mem m) c))) ∧
    (w = .W8 ∨ w = .W16 → ∀ d x c, ¬ S_extX (.regular aw w (.shrx d x c))) ∧
    (∀ d m c, ¬ S_extX (.regular aw w (.sarx d (.mem m) c))) ∧
    (w = .W8 ∨ w = .W16 → ∀ d x c, ¬ S_extX (.regular aw w (.sarx d x c))) ∧
    (∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))) ∧
    (∀ d s, ¬ S_extX (.avx aw' v (.vmovdqa d s))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rintro rfl d x h <;> have hb := extX_not_upstreamOp _ h <;>
        cases d <;> cases x <;> (try rename_i y; cases y) <;> simp [upstreamOpB] at hb)
    | (intro d m h; have hb := extX_not_upstreamOp _ h; cases d <;> simp [upstreamOpB] at hb)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    -- the BMI2 conjuncts (stage S1 pass 3): typed binders, so these fail fast elsewhere
    | (rintro (rfl | rfl) d x (c : Reg _) h <;> refine absurd (extX_not_upstreamOp _ h) ?_ <;>
        cases x <;> simp [upstreamOpB])
    | (rintro (rfl | rfl) d x (c : ConstExpr) h <;> refine absurd (extX_not_upstreamOp _ h) ?_ <;>
        cases x <;> simp [upstreamOpB])
    | (rintro d (m : AddrExpr) (c : Reg _) h; refine absurd (extX_not_upstreamOp _ h) ?_
       cases w <;> cases d <;> cases c <;> simp [upstreamOpB])
    | (rintro d (m : AddrExpr) (c : ConstExpr) h; refine absurd (extX_not_upstreamOp _ h) ?_
       cases w <;> cases d <;> simp [upstreamOpB])
    | (rintro d ⟨bs, ix, e⟩ hm h
       have hu := extX_not_upstreamOp _ h
       revert hu
       rcases hm with hm | hm
       · cases aw <;> simp at hm <;> cases w <;> cases d <;> simp [upstreamOpB]
       · rcases bs with _ | ⟨b⟩ | _
         · cases aw <;> cases w <;> cases d <;> simp [upstreamOpB]
         · exact absurd rfl (hm b)
         · cases aw <;> cases w <;> cases d <;> simp [upstreamOpB])
    | (rintro rfl d x h; exact absurd (extX_not_upstreamOp _ h)
        (by cases x <;> simp [upstreamOpB]))
    | (intros; intro h; exact absurd (extX_not_upstreamOp _ h) (by simp [upstreamOpB]))

end KrakenRefinement.Ext
