import KrakenRefinement.Ext.SetX

/-!
# `upstreamOpB` and the per-batch guard tactic

`upstreamOpB` marks the instructions whose operation upstream Kraken added after the fork and
that no stage proved (`Ext/UpstreamOps.lean`). This file also gives the two tactics with which
`Ext/UpstreamOps/*.lean` prove `∀ i, S_<b> i → upstreamOpB i = false` one batch at a time and
combine the batches; see the recipe at the top of `Ext/UpstreamOps.lean`.
-/

namespace KrakenRefinement.Ext

/-- The instructions whose operation upstream Kraken added after the fork, less the forms stage
S1 proved (the bit counts at 64, 32 and 16 bits with a register source, or a memory source at
address size 64, any operand since stage S7 (at address size 32 since stage T5, removed by
`a32ProvedB`; a `rip` base at address size 32 stays flagged); `shlx`/`sarx`/`shrx`/`rorx` at 64 and 32 bits with
register operands), and the `btc` forms stage S3 proved (`S_bts`, `S_bts16`: a register destination
at W64, W32 or W16 with a register or immediate offset), and the forms stage T2 proved (`S_vexA`:
`shlx`/`sarx`/`shrx`/`rorx` at 64 and 32 bits with a memory source at address size 64;
`vmovaps`/`vmovdqa` xmm and ymm register-register, xmm and ymm loads and xmm stores at address size
64; the ymm stores since stage P4 fixed I-7, `S_vexStoreY`), and the `xchg` forms stage T1 proved (`S_xchg`: two registers, any
memory operand at address size 64, or a memory operand with a base register or no base at address
size 32), and `btc [b + ix + e], imm8` with a register base at address size 64 and width 16, 32
or 64 (stage T4, `S_t4BtcM`), and `btc [b + ix + e], r` with a register base at address size 64
and width 16, 32 or 64 (round 4 stage P2, `S_p2BtcMR`). The address-size-32 forms T2 proved
(`S_addrAny32X`) are still `true` here; `upstreamOpB` removes them with `a32ProvedB`. -/
def upstreamOpM : Instr → Bool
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
  | .regular .W64 .W64 (.tzcnt (.low _ .W64) (.mem _))
  | .regular .W64 .W32 (.tzcnt (.low _ .W32) (.mem _))
  | .regular .W64 .W16 (.tzcnt (.low _ .W16) (.mem _))
  | .regular .W64 .W64 (.lzcnt (.low _ .W64) (.mem _))
  | .regular .W64 .W32 (.lzcnt (.low _ .W32) (.mem _))
  | .regular .W64 .W16 (.lzcnt (.low _ .W16) (.mem _))
  | .regular .W64 .W64 (.popcnt (.low _ .W64) (.mem _))
  | .regular .W64 .W32 (.popcnt (.low _ .W32) (.mem _))
  | .regular .W64 .W16 (.popcnt (.low _ .W16) (.mem _))
  | .regular .W64 .W64 (.bsr (.low _ .W64) (.mem _))
  | .regular .W64 .W32 (.bsr (.low _ .W32) (.mem _))
  | .regular .W64 .W16 (.bsr (.low _ .W16) (.mem _))
  | .regular _ .W64 (.shlx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64))
  | .regular _ .W64 (.sarx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64))
  | .regular _ .W64 (.shrx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64))
  | .regular _ .W32 (.shlx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32))
  | .regular _ .W32 (.sarx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32))
  | .regular _ .W32 (.shrx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32))
  | .regular _ .W64 (.rorx (.low _ .W64) (.reg (.low _ .W64)) _)
  | .regular _ .W32 (.rorx (.low _ .W32) (.reg (.low _ .W32)) _)
  | .regular .W64 .W64 (.shlx (.low _ .W64) (.mem _) (.low _ .W64))
  | .regular .W64 .W64 (.sarx (.low _ .W64) (.mem _) (.low _ .W64))
  | .regular .W64 .W64 (.shrx (.low _ .W64) (.mem _) (.low _ .W64))
  | .regular .W64 .W32 (.shlx (.low _ .W32) (.mem _) (.low _ .W32))
  | .regular .W64 .W32 (.sarx (.low _ .W32) (.mem _) (.low _ .W32))
  | .regular .W64 .W32 (.shrx (.low _ .W32) (.mem _) (.low _ .W32))
  | .regular .W64 .W64 (.rorx (.low _ .W64) (.mem _) _)
  | .regular .W64 .W32 (.rorx (.low _ .W32) (.mem _) _)
  | .avx _ .W128 (.vmovaps (.avx (.xmm _)) (.avx (.xmm _)))
  | .avx _ .W128 (.vmovdqa (.avx (.xmm _)) (.avx (.xmm _)))
  | .avx _ .W256 (.vmovaps (.avx (.ymm _)) (.avx (.ymm _)))
  | .avx _ .W256 (.vmovdqa (.avx (.ymm _)) (.avx (.ymm _)))
  | .avx .W64 .W128 (.vmovaps (.avx (.xmm _)) (.mem _))
  | .avx .W64 .W128 (.vmovdqa (.avx (.xmm _)) (.mem _))
  | .avx .W64 .W256 (.vmovaps (.avx (.ymm _)) (.mem _))
  | .avx .W64 .W256 (.vmovdqa (.avx (.ymm _)) (.mem _))
  | .avx .W64 .W128 (.vmovaps (.mem _) (.avx (.xmm _)))
  | .avx .W64 .W128 (.vmovdqa (.mem _) (.avx (.xmm _)))
  | .avx .W64 .W256 (.vmovaps (.mem _) (.avx (.ymm _)))
  | .avx .W64 .W256 (.vmovdqa (.mem _) (.avx (.ymm _)))
  | .regular _ _ (.xchg (.reg _) _)
  | .regular .W64 _ (.xchg (.mem _) _)
  | .regular .W32 _ (.xchg (.mem ⟨none, _, _⟩) _)
  | .regular .W32 _ (.xchg (.mem ⟨some (.reg _), _, _⟩) _)
  | .regular .W64 .W16 (.btc (.mem ⟨some (.reg _), _, _⟩) (.imm _))
  | .regular .W64 .W32 (.btc (.mem ⟨some (.reg _), _, _⟩) (.imm _))
  | .regular .W64 .W64 (.btc (.mem ⟨some (.reg _), _, _⟩) (.imm _))
  | .regular .W64 .W16 (.btc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _)))
  | .regular .W64 .W32 (.btc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _)))
  | .regular .W64 .W64 (.btc (.mem ⟨some (.reg _), _, _⟩) (.regOrMem (.reg _))) => false
  | .regular _ _ (.tzcnt ..) | .regular _ _ (.lzcnt ..) | .regular _ _ (.bsr ..)
  | .regular _ _ (.popcnt ..) | .regular _ _ (.btc (.mem _) _)
  | .regular _ _ (.btc _ (.regOrMem (.mem _))) | .regular _ .W8 (.btc ..)
  | .regular _ _ (.xchg ..)
  | .regular _ _ (.rorx ..) | .regular _ _ (.shlx ..) | .regular _ _ (.shrx ..)
  | .regular _ _ (.sarx ..) | .avx _ _ (.vmovaps ..) | .avx _ _ (.vmovdqa ..) => true
  | _ => false

/-- The upstream operations stages T2 and T5 proved at address size 32 (`S_addrAny32X`): `shlx`/`sarx`/
`shrx`/`rorx` at 64 and 32 bits with a memory source, `vmovaps`/`vmovdqa` xmm and ymm loads and
xmm stores (and the ymm stores, stage P4's `S_vexStoreY`), each with a base register or none; and the bit counts stage T5 proved at address size
32 (`S_bitCountAny32`: `tzcnt`/`lzcnt`/`popcnt`/`bsr` at 64, 32 and 16 bits with a memory source
with a base register or none). A separate match: added as arms of `upstreamOpM`
they made the `simp [upstreamOpB]` guard proofs of `Ext/UpstreamOps.lean` exceed the heartbeat
limit. -/
def a32ProvedB : Instr → Bool
  | .regular .W32 .W64 (.shlx (.low _ .W64) (.mem ⟨none, _, _⟩) (.low _ .W64))
  | .regular .W32 .W64 (.sarx (.low _ .W64) (.mem ⟨none, _, _⟩) (.low _ .W64))
  | .regular .W32 .W64 (.shrx (.low _ .W64) (.mem ⟨none, _, _⟩) (.low _ .W64))
  | .regular .W32 .W32 (.shlx (.low _ .W32) (.mem ⟨none, _, _⟩) (.low _ .W32))
  | .regular .W32 .W32 (.sarx (.low _ .W32) (.mem ⟨none, _, _⟩) (.low _ .W32))
  | .regular .W32 .W32 (.shrx (.low _ .W32) (.mem ⟨none, _, _⟩) (.low _ .W32))
  | .regular .W32 .W64 (.rorx (.low _ .W64) (.mem ⟨none, _, _⟩) _)
  | .regular .W32 .W32 (.rorx (.low _ .W32) (.mem ⟨none, _, _⟩) _)
  | .avx .W32 .W128 (.vmovaps (.avx (.xmm _)) (.mem ⟨none, _, _⟩))
  | .avx .W32 .W256 (.vmovaps (.avx (.ymm _)) (.mem ⟨none, _, _⟩))
  | .avx .W32 .W128 (.vmovaps (.mem ⟨none, _, _⟩) (.avx (.xmm _)))
  | .avx .W32 .W128 (.vmovdqa (.avx (.xmm _)) (.mem ⟨none, _, _⟩))
  | .avx .W32 .W256 (.vmovdqa (.avx (.ymm _)) (.mem ⟨none, _, _⟩))
  | .avx .W32 .W128 (.vmovdqa (.mem ⟨none, _, _⟩) (.avx (.xmm _)))
  | .avx .W32 .W256 (.vmovaps (.mem ⟨none, _, _⟩) (.avx (.ymm _)))
  | .avx .W32 .W256 (.vmovdqa (.mem ⟨none, _, _⟩) (.avx (.ymm _)))
  | .regular .W32 .W64 (.shlx (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W64))
  | .regular .W32 .W64 (.sarx (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W64))
  | .regular .W32 .W64 (.shrx (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W64))
  | .regular .W32 .W32 (.shlx (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W32))
  | .regular .W32 .W32 (.sarx (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W32))
  | .regular .W32 .W32 (.shrx (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W32))
  | .regular .W32 .W64 (.rorx (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩) _)
  | .regular .W32 .W32 (.rorx (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩) _)
  | .avx .W32 .W128 (.vmovaps (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩))
  | .avx .W32 .W256 (.vmovaps (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩))
  | .avx .W32 .W128 (.vmovaps (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _)))
  | .avx .W32 .W128 (.vmovdqa (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩))
  | .avx .W32 .W256 (.vmovdqa (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩))
  | .avx .W32 .W128 (.vmovdqa (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _)))
  | .avx .W32 .W256 (.vmovaps (.mem ⟨some (.reg _), _, _⟩) (.avx (.ymm _)))
  | .avx .W32 .W256 (.vmovdqa (.mem ⟨some (.reg _), _, _⟩) (.avx (.ymm _)))
  | .regular .W32 .W64 (.tzcnt (.low _ .W64) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W64 (.tzcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W64 (.lzcnt (.low _ .W64) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W64 (.lzcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W64 (.popcnt (.low _ .W64) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W64 (.popcnt (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W64 (.bsr (.low _ .W64) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W64 (.bsr (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W32 (.tzcnt (.low _ .W32) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W32 (.tzcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W32 (.lzcnt (.low _ .W32) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W32 (.lzcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W32 (.popcnt (.low _ .W32) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W32 (.popcnt (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W32 (.bsr (.low _ .W32) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W32 (.bsr (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W16 (.tzcnt (.low _ .W16) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W16 (.tzcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W16 (.lzcnt (.low _ .W16) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W16 (.lzcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W16 (.popcnt (.low _ .W16) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W16 (.popcnt (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩))
  | .regular .W32 .W16 (.bsr (.low _ .W16) (.mem ⟨none, _, _⟩))
  | .regular .W32 .W16 (.bsr (.low _ .W16) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

/-- The instructions whose operation upstream Kraken added after the fork and that no stage
proved: `upstreamOpM` less `a32ProvedB`. -/
def upstreamOpB (i : Instr) : Bool := !a32ProvedB i && upstreamOpM i

open Lean Elab Tactic Meta in
/-- Close `∀ i, P i → upstreamOpB i = false` for one batch predicate `P` (or any predicate whose
forms `unfold_instr_preds` reaches, as for `ext_not_vex` in `Ext/SetX.lean`): unfold every
instruction predicate, split the disjunctions and existentials, and close each form by computing
`upstreamOpB`, splitting enumeration and structure parameters (`cases_finite_local`) until the
match reduces. `exact rfl` fails fast where the match is stuck; a `simp [upstreamOpB]` closer
here would cost seconds per stuck form. -/
macro "upstream_guard" : tactic => `(tactic| (
  unfold_instr_preds
  simp (maxSteps := 4000000) only
    [or_imp, forall_and, forall_exists_index, forall_eq_apply_imp_iff, and_imp]
  and_intros
  all_goals (intros; first | contradiction | (subst_vars; exact rfl) | skip)
  all_goals (repeat' (first | (subst_vars; exact rfl) | cases_finite_local))))

end KrakenRefinement.Ext
