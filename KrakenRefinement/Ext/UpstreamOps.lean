import KrakenRefinement.Ext.UpstreamOps.A
import KrakenRefinement.Ext.UpstreamOps.BC

/-!
# The operations upstream Kraken added are in no instruction set

Upstream Kraken (scaraven/kraken@f714b538) has operations the fork 6930e39c did not: `tzcnt`,
`lzcnt`, `bsr`, `popcnt`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`, and the AVX moves
`vmovaps`, `vmovdqa`. Stage S1 proved some of their forms (`doc/design/EXTEND-2.md`): the
register forms of `tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64, 32 and 16 bits, and the same with a
memory source `[b + ix + e]` at address size 64 (batch `S_bitCount`), and the register forms of
`shlx`, `sarx`, `shrx` and `rorx` at 64 and 32 bits (batch `S_bmi2`). Stage S7 extended the
bit-count memory sources to every address-size-64 operand (rip-relative, absolute, index only;
batch `S_addrAny`, issue I-70), and stage T5 to address size 32 with any operand but a `rip`
base (batch `S_bitCountAny32`). Stage S3 proved `btc`
(`S_bts`, `S_bts16`) only with a register destination at width 64, 32 or 16 and a register or
immediate offset; its 8-bit forms stay out. Stage T4 proved `btc [b + ix + e], imm8` with a
register base at address size 64 and width 16, 32 or 64 (batch `S_t4BtcM`); round 4 stage P2
proved `btc [b + ix + e], r` likewise (batch `S_p2BtcMR`; the model's one-byte access, I-110, gives
the same memory wherever Kraken has a step); `btc` with a memory offset, and `btc` with a memory
destination at address size 32 (I-111 for a register offset) or without a register base stay out. Stage T1 proved `xchg` with two
registers, with any memory operand at address size 64, and with a memory operand with a base
register or no base at address size 32 (batch `S_xchg`); `xchg` with a memory operand at address
size 8 or 16, or with a `rip` base at address size 32 (no encoding), stays out. Stage T2 proved the BMI2
operations at 64 and 32 bits with a memory source and `vmovaps`/`vmovdqa` (xmm and ymm
register-register, loads, xmm stores), the memory forms at address size 64 (any operand, batch
`S_vexA`) and at address size 32 with a base register or none (batch `S_addrAny32X`); out stay
address size 16, a rip-relative operand at address size 32, the ymm stores (I-7; stage P4 fixed the
model and proved them at address size 64 and at 32 with a base register or none, `S_vexStoreY`),
the W512 and memory-to-memory `vmovaps`/`vmovdqa` forms, and BMI2 at 8 or 16 bits.
The ten conjuncts of `not_extX_vmova_out` are meant to cover every `vmovaps`/`vmovdqa` form on
which `upstreamOpB` is true; no lemma checks this, so a batch that narrows `upstreamOpB` again
must re-read both matches of `Ext/UpstreamOps/Guard.lean` against them.
Every other form has no simulation proof, so none may be in an instruction set.
`not_extX_upstream_ops` checks this against `S_extX`, the largest set (it contains `S_xmss`,
`S_ext` and the AVX batches), so a later batch that admits one of them breaks its guard lemma.

**Layout.** `upstreamOpB` and the tactics `upstream_guard`, `upstream_cases` are in
`Ext/UpstreamOps/Guard.lean`. Each disjunct `P` of `S_xmss3a20`, `S_A`, `S_B`, `Sim.Sse.S_sse` and
`S_C` has its own lemma `∀ i, P i → upstreamOpB i = false` by `upstream_guard`
(`Ext/UpstreamOps/A.lean` for `S_A`, `Ext/UpstreamOps/BC.lean` for the rest), so the cost grows
by one small lemma per batch and the files elaborate in parallel; `A_not_upstreamOp`,
`B_not_upstreamOp`, `C_not_upstreamOp`, `xmss3a20_not_upstreamOp` and `sse_not_upstreamOp`
combine them, and `extX_not_upstreamOp` below combines those.

**Recipe for a batch `S_<b>` appended to `S_A` (or `S_B`, `S_C`).** Two appends, nothing else:
1. in `Ext/UpstreamOps/A.lean` (`BC.lean` for `S_B`/`S_C`), before the combining theorem:
   `theorem <b>_not_upstreamOp : ∀ i, <Ns>.S_<b> i → upstreamOpB i = false := by upstream_guard`;
2. `<b>_not_upstreamOp` appended to the `upstream_cases [...]` list of `A_not_upstreamOp`
   (`B_not_upstreamOp`, `C_not_upstreamOp`). The list's order does not matter: each case is closed
   by the lemma whose predicate matches its hypothesis.
If the batch admits an operation of `upstreamOpB` (true for it), its lemma fails: narrow
`upstreamOpB` and `not_extX_upstream_ops` to what stays excluded, as stages S1, S3, T1, T2, T4, T5 and P2 did. If
`upstreamOpB` and `not_extX_upstream_ops` to what stays excluded, as stages S1, S3, T1, T2, T4, T5 and P4 did. If
`upstream_guard` is slow on the batch (more than a few seconds), split it into one lemma per form
of the batch and combine them with `upstream_cases` the same way.
-/

namespace KrakenRefinement.Ext

/-- No instruction of `S_extX` has an operation upstream Kraken added, except the forms stages S1,
S3, T1, T2, T4, T5 and P2 proved. -/
theorem extX_not_upstreamOp : ∀ i, S_extX i → upstreamOpB i = false := by
  intro i h
  rcases h with (h | h | h) | h | h
  · exact xmss3a20_not_upstreamOp i h
  · exact A_not_upstreamOp i h
  · exact B_not_upstreamOp i h
  · exact sse_not_upstreamOp i h
  · exact C_not_upstreamOp i h

/-- The BMI2 operations with a memory source at address size 16, or rip-relative at address size
32, are not in `S_extX` (stage T2 proved address size 64, and 32 with a base register or none). -/
theorem not_extX_bmi2_mem_aw (aw w : Width) :
    (∀ d m i, aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.rorx d (.mem m) i))) ∧
    (∀ d m c, aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.shlx d (.mem m) c))) ∧
    (∀ d m c, aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.shrx d (.mem m) c))) ∧
    (∀ d m c, aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.sarx d (.mem m) c))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro d ⟨b, ix, e⟩ i hm hm2 h
    have hu := extX_not_upstreamOp _ h
    revert hu
    cases aw <;> simp at hm hm2 <;> (try subst hm2) <;> cases w <;> cases d <;>
      simp [upstreamOpB, upstreamOpM, a32ProvedB]
  all_goals
    rintro d ⟨b, ix, e⟩ c hm hm2 h
    have hu := extX_not_upstreamOp _ h
    revert hu
    cases aw <;> simp at hm hm2 <;> (try subst hm2) <;> cases w <;> cases d <;> cases c <;>
      simp [upstreamOpB, upstreamOpM, a32ProvedB]

/-- The `vmovaps`/`vmovdqa` forms stages T2 and P4 left out are not in `S_extX`: the ymm stores at
address size 16 or rip-relative at address size 32 (stage P4 proved the others), the memory forms at address size 16 or rip-relative at address size 32 (address size 64, and 32 with a
base register or none, are proved), the W512 forms and the memory-to-memory forms. -/
theorem not_extX_vmova_out (aw' : Width) (v : AvxWidth) :
    (∀ m (s : AvxRegOrMem .W256), aw' ≠ .W64 → (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' .W256 (.vmovaps (.mem m) s))) ∧
    (∀ m (s : AvxRegOrMem .W256), aw' ≠ .W64 → (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' .W256 (.vmovdqa (.mem m) s))) ∧
    (aw' ≠ .W64 → ∀ d m, (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' v (.vmovaps d (.mem m)))) ∧
    (aw' ≠ .W64 → ∀ d m, (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' v (.vmovdqa d (.mem m)))) ∧
    (aw' ≠ .W64 → ∀ m s, (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' v (.vmovaps (.mem m) s))) ∧
    (aw' ≠ .W64 → ∀ m s, (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' v (.vmovdqa (.mem m) s))) ∧
    (∀ d s : AvxRegOrMem .W512, ¬ S_extX (.avx aw' .W512 (.vmovaps d s))) ∧
    (∀ d s : AvxRegOrMem .W512, ¬ S_extX (.avx aw' .W512 (.vmovdqa d s))) ∧
    (∀ m m', ¬ S_extX (.avx aw' v (.vmovaps (.mem m) (.mem m')))) ∧
    (∀ m m', ¬ S_extX (.avx aw' v (.vmovdqa (.mem m) (.mem m')))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 2
    · rintro ⟨b, ix, e⟩ s hm hm2 h; have hb := extX_not_upstreamOp _ h; revert hb
      cases aw' <;> simp at hm hm2 <;> (try subst hm2) <;> cases s <;>
        (try rename_i y; cases y) <;>
        first
          | exact fun hb => Bool.noConfusion hb
          | (rename_i b' _ _; rcases b' with _ | ⟨_ | _⟩ <;> exact fun hb => Bool.noConfusion hb)
  rotate_right 4
  iterate 2
    · intro d s h; have hb := extX_not_upstreamOp _ h; revert hb
      cases aw' <;> simp [upstreamOpB, upstreamOpM, a32ProvedB]
  iterate 2
    · intro m m' h; have hb := extX_not_upstreamOp _ h; revert hb
      cases aw' <;> cases v <;> simp [upstreamOpB, upstreamOpM, a32ProvedB]
  all_goals
    first
      | rintro hm (x : AvxRegOrMem _) ⟨b, ix, e⟩ hm2 h
      | rintro hm ⟨b, ix, e⟩ (x : AvxRegOrMem _) hm2 h
    have hb := extX_not_upstreamOp _ h; revert hb
    cases aw' <;> simp at hm hm2 <;> (try subst hm2) <;> cases v <;> cases x <;>
      (try rename_i y; cases y) <;>
      first
        | exact fun hb => Bool.noConfusion hb
        -- the other operand is also memory: `a32ProvedB` matches on its base too
        | (rename_i b' _ _; rcases b' with _ | ⟨_ | _⟩ <;> exact fun hb => Bool.noConfusion hb)

/-- `btc [m], [m']` (a memory bit offset on a memory destination) is in no instruction set.
Stage T4 stated this for every `regOrMem` offset; round 4 stage P2 proved `btc [b + ix + e], r`
(`S_p2BtcMR`), so only the memory offset stays (it is also a case of the conjunct
`∀ d m, ¬ S_extX (.regular aw w (.btc d (.regOrMem (.mem m))))`). -/
theorem btc_mem_reg_not_extX (aw w : Width) :
    ∀ m m', ¬ S_extX (.regular aw w (.btc (.mem m) (.regOrMem (.mem m')))) := by
  intro m m' h
  have hb := extX_not_upstreamOp _ h
  obtain ⟨b, ix, e⟩ := m
  cases aw <;> cases w <;> (try rcases b with _ | _ | _) <;>
    simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb

/-- `btc` with a memory destination at an address size other than 64 is in no instruction set
(stage T4). -/
theorem btc_mem_aw_not_extX (aw w : Width) :
    aw ≠ .W64 → ∀ m x, ¬ S_extX (.regular aw w (.btc (.mem m) x)) := by
  intro haw m x h
  have hb := extX_not_upstreamOp _ h
  obtain ⟨b, ix, e⟩ := m
  cases aw <;> simp at haw <;> cases w <;> cases x <;> (try rcases b with _ | _ | _) <;>
    simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb

/-- `btc` with a memory destination without a register base (rip-relative, or no base) is in no
instruction set (stage T4). -/
theorem btc_mem_nobase_not_extX (aw w : Width) :
    ∀ m x, (∀ b, m.base ≠ some (.reg b)) → ¬ S_extX (.regular aw w (.btc (.mem m) x)) := by
  intro m x hm h
  have hb := extX_not_upstreamOp _ h
  obtain ⟨b, ix, e⟩ := m
  rcases b with _ | _ | _
  · cases aw <;> cases w <;> cases x <;> simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb
  · exact hm _ rfl
  · cases aw <;> cases w <;> cases x <;> simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb

/-- The bit-count conjuncts of `not_extX_upstream_ops` (stages S1, S7 and T5), proved apart so that
each declaration stays under the default heartbeat limit. -/
theorem not_extX_bitcount_out (aw w : Width) :
    (∀ d m, aw ≠ .W64 → (aw = .W32 → m.base = some .rip) →
      ¬ S_extX (.regular aw w (.tzcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.tzcnt d x))) ∧
    (∀ d m, aw ≠ .W64 → (aw = .W32 → m.base = some .rip) →
      ¬ S_extX (.regular aw w (.lzcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.lzcnt d x))) ∧
    (∀ d m, aw ≠ .W64 → (aw = .W32 → m.base = some .rip) →
      ¬ S_extX (.regular aw w (.bsr d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.bsr d x))) ∧
    (∀ d m, aw ≠ .W64 → (aw = .W32 → m.base = some .rip) →
      ¬ S_extX (.regular aw w (.popcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.popcnt d x))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rintro d (m : AddrExpr) (hm : aw ≠ .W64) (hr : aw = .W32 → m.base = some .rip) h
       have hu := extX_not_upstreamOp _ h
       revert hu
       obtain ⟨bo, ix, e⟩ := m
       cases aw <;> simp at hm
       all_goals first
         | (obtain rfl := hr rfl; cases w <;> cases d <;> simp [upstreamOpB, upstreamOpM, a32ProvedB])
         | (cases w <;> cases d <;> simp [upstreamOpB, upstreamOpM, a32ProvedB]))
    | (rintro rfl d x h; refine absurd (extX_not_upstreamOp _ h) ?_
       cases x <;> simp [upstreamOpB, upstreamOpM, a32ProvedB] <;> done)

/-- The `xchg` conjunct of `not_extX_upstream_ops` (stage T1), proved apart for the heartbeat
limit. -/
theorem not_extX_xchg_out (aw w : Width) :
    ∀ m x, (aw = .W8 ∨ aw = .W16 ∨ aw = .W32 ∧ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.xchg (.mem m) x)) := by
  rintro ⟨base, ix, e⟩ x (hm : _ ∨ _) h; have hb := extX_not_upstreamOp _ h
  rcases hm with rfl | rfl | ⟨rfl, hr⟩
  · cases w <;> cases base <;> (try rename_i y; cases y) <;> simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb <;> done
  · cases w <;> cases base <;> (try rename_i y; cases y) <;> simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb <;> done
  · simp only at hr; subst hr; cases w <;> simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb <;> done

/-- No operation added by upstream Kraken after the fork is in `S_extX`, except the bit counts at
64, 32 and 16 bits with a register source or a memory source at address size 64 (stage S1; any
operand, stage S7) or at address size 32 with any operand but a `rip` base (stage T5) and `shlx`/`sarx`/`shrx`/`rorx` with register operands at 64 and 32 bits (stage
S1) or a memory source at address size 64 or at address size 32 with a base register or none
(stage T2), `btc` on a 64-, 32- or 16-bit register destination with a register or immediate offset
(stage S3), and `vmovaps`/`vmovdqa` xmm and ymm register-register, loads and xmm stores at
address size 64 or at address size 32 with a base register or none (stage T2), and `xchg` with two
registers, with any memory operand at address size 64, or with a memory operand with a base
register or no base at address size 32 (stage T1): the bit counts at
8 bits or with a memory operand at address size 16 or 8 or with a `rip` base at address size 32,
the BMI2 operations at 8 or 16 bits or with a
memory source at address size 16 or rip-relative at address size 32, `btc` with a memory
destination and a memory offset, a memory destination at address size 32 or without a
register base, a memory offset or at 8 bits (stage T4 proved `btc [b + ix + e], imm8` and round 4
stage P2 `btc [b + ix + e], r` at address size 64), `xchg` with a memory operand at address size 8 or 16
or with a `rip` base at address size 32, and the `vmovaps`/`vmovdqa` ymm stores (I-7),
memory forms at address size 16 or rip-relative at address size 32, W512 forms and
destination and a register or memory offset, a memory destination at address size 32 or without a
register base, a memory offset or at 8 bits (stage T4 proved `btc [b + ix + e], imm8` at address
size 64), `xchg` with a memory operand at address size 8 or 16
or with a `rip` base at address size 32, and the `vmovaps`/`vmovdqa` ymm stores at address size
16 or rip-relative at address size 32 (stage P4 proved the ymm stores at address size 64 and at 32
with a base register or none), memory forms at address size 16 or rip-relative at address size 32, W512 forms and
memory-to-memory forms, are not. -/
theorem not_extX_upstream_ops (aw w aw' : Width) (v : AvxWidth) :
    (∀ d m, aw ≠ .W64 → (aw = .W32 → m.base = some .rip) →
      ¬ S_extX (.regular aw w (.tzcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.tzcnt d x))) ∧
    (∀ d m, aw ≠ .W64 → (aw = .W32 → m.base = some .rip) →
      ¬ S_extX (.regular aw w (.lzcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.lzcnt d x))) ∧
    (∀ d m, aw ≠ .W64 → (aw = .W32 → m.base = some .rip) →
      ¬ S_extX (.regular aw w (.bsr d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.bsr d x))) ∧
    (∀ d m, aw ≠ .W64 → (aw = .W32 → m.base = some .rip) →
      ¬ S_extX (.regular aw w (.popcnt d (.mem m)))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.popcnt d x))) ∧
    (∀ m m', ¬ S_extX (.regular aw w (.btc (.mem m) (.regOrMem (.mem m'))))) ∧
    (aw ≠ .W64 → ∀ m x, ¬ S_extX (.regular aw w (.btc (.mem m) x))) ∧
    (∀ m x, (∀ b, m.base ≠ some (.reg b)) → ¬ S_extX (.regular aw w (.btc (.mem m) x))) ∧
    (∀ d m, ¬ S_extX (.regular aw w (.btc d (.regOrMem (.mem m))))) ∧
    (w = .W8 → ∀ d x, ¬ S_extX (.regular aw w (.btc d x))) ∧
    (∀ m x, (aw = .W8 ∨ aw = .W16 ∨ aw = .W32 ∧ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.xchg (.mem m) x))) ∧
    (∀ d m i, aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.rorx d (.mem m) i))) ∧
    (w = .W8 ∨ w = .W16 → ∀ d x i, ¬ S_extX (.regular aw w (.rorx d x i))) ∧
    (∀ d m c, aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.shlx d (.mem m) c))) ∧
    (w = .W8 ∨ w = .W16 → ∀ d x c, ¬ S_extX (.regular aw w (.shlx d x c))) ∧
    (∀ d m c, aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.shrx d (.mem m) c))) ∧
    (w = .W8 ∨ w = .W16 → ∀ d x c, ¬ S_extX (.regular aw w (.shrx d x c))) ∧
    (∀ d m c, aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.regular aw w (.sarx d (.mem m) c))) ∧
    (w = .W8 ∨ w = .W16 → ∀ d x c, ¬ S_extX (.regular aw w (.sarx d x c))) ∧
    (∀ m (s : AvxRegOrMem .W256), aw' ≠ .W64 → (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' .W256 (.vmovaps (.mem m) s))) ∧
    (∀ m (s : AvxRegOrMem .W256), aw' ≠ .W64 → (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' .W256 (.vmovdqa (.mem m) s))) ∧
    (aw' ≠ .W64 → ∀ d m, (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' v (.vmovaps d (.mem m)))) ∧
    (aw' ≠ .W64 → ∀ d m, (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' v (.vmovdqa d (.mem m)))) ∧
    (aw' ≠ .W64 → ∀ m s, (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' v (.vmovaps (.mem m) s))) ∧
    (aw' ≠ .W64 → ∀ m s, (aw' ≠ .W32 ∨ m.base = some .rip) →
      ¬ S_extX (.avx aw' v (.vmovdqa (.mem m) s))) ∧
    (∀ d s : AvxRegOrMem .W512, ¬ S_extX (.avx aw' .W512 (.vmovaps d s))) ∧
    (∀ d s : AvxRegOrMem .W512, ¬ S_extX (.avx aw' .W512 (.vmovdqa d s))) ∧
    (∀ m m', ¬ S_extX (.avx aw' v (.vmovaps (.mem m) (.mem m')))) ∧
    (∀ m m', ¬ S_extX (.avx aw' v (.vmovdqa (.mem m) (.mem m')))) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := not_extX_bitcount_out aw w
  obtain ⟨b1, b2, b3, b4⟩ := not_extX_bmi2_mem_aw aw w
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := not_extX_vmova_out aw' v
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, ?_, ?_, ?_, ?_, ?_, not_extX_xchg_out aw w, b1, ?_, b2,
    ?_, b3, ?_, b4, ?_, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩
  all_goals first
    -- the `btc` memory-destination conjuncts (stage T4)
    | exact btc_mem_reg_not_extX aw w
    | exact btc_mem_aw_not_extX aw w
    | exact btc_mem_nobase_not_extX aw w
    -- the BMI2 conjuncts (stage S1 pass 3): typed binders, so these fail fast elsewhere
    | (rintro (rfl | rfl) d x (c : Reg _) h <;> refine absurd (extX_not_upstreamOp _ h) ?_ <;>
        cases x <;> simp [upstreamOpB, upstreamOpM, a32ProvedB])
    | (rintro (rfl | rfl) d x (c : ConstExpr) h <;> refine absurd (extX_not_upstreamOp _ h) ?_ <;>
        cases x <;> simp [upstreamOpB, upstreamOpM, a32ProvedB])
    -- the `btc` conjuncts (stage S3)
    | (rintro rfl d x h <;> have hb := extX_not_upstreamOp _ h <;>
        cases d <;> cases x <;> (try rename_i y; cases y) <;>
        simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb <;> done)
    | (intro d m h; have hb := extX_not_upstreamOp _ h
       cases d <;> simp [upstreamOpB, upstreamOpM, a32ProvedB] at hb <;> done)
    | (intros; intro h
       exact absurd (extX_not_upstreamOp _ h) (by simp [upstreamOpB, upstreamOpM, a32ProvedB]))

end KrakenRefinement.Ext
