# Issue 70 (I-70): the any-mode bit counts contradict `not_extX_upstream_ops`

Status: OPEN, a set-design decision, not a model or Kraken defect. Found at stage S7.

Stage S7 proves `tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64, 32 and 16 bits with any
address-size-64 memory operand, including rip-relative and base-less ones
(`TzcntRM64Any` … `BsrRM16Any`, `KrakenRefinement/Sim/Forms/AddrAny/BitCount.lean`, each with its
`instrSim_…Any : InstrSimFor Enc.enc …`, checked in `test/headline/Axioms.lean`).

Stage S1's `Ext.not_extX_upstream_ops` (`KrakenRefinement/Ext/UpstreamOps.lean`) states that
for these operations a memory operand at address size 32 or without a base register is not in
`S_extX`:

```
(∀ d m, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) → ¬ S_extX (.regular aw w (.tzcnt d (.mem m))))
```

(and the same for `lzcnt`, `bsr`, `popcnt`). Appending the twelve forms to `S_A` makes this
false; the first full build of stage S7 failed in `extX_not_upstreamOp`, the lemma behind it.
Existing statements stay byte-identical in round 2, so the twelve forms are not in `S_addrAny`.

To admit them: narrow `upstreamOpB` and the four conjuncts of `not_extX_upstream_ops` to the
operands that stay out (address size 32, at any base, for the bit counts), as earlier stages
narrowed the guard for the forms they proved, and append the twelve predicates to
`S_addrAny` (`instrSim_or` chain, classifier, soundness).
