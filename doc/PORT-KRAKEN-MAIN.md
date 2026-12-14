# Port to upstream Kraken (December 2026)

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../README.md).

**Historical record of the port** (2026-12-09). The decision to target upstream Kraken and its
consequences are stated in [DESIGN.md](DESIGN.md) §6.2 and §10.1.

From `kevaundray/kraken@6930e39c` (leanVM's fork) to
[`scaraven/kraken@f714b538`](https://github.com/scaraven/kraken/tree/f714b538699bffc53d9952dba293f700835dab68):
AeneasVerif/kraken `main` 5b3a3cbd plus PR #274, branch `refinement/main-plus-274`. Lean stays at
v4.36.0. The port starts at `a9d2873`.

This file lists every theorem or definition statement the port changed. For each one it gives
the old and new text (for the 67 changed only by a mechanical rule, Appendix 2, the rule and the
name) and says why the new statement means the same or more. §1 covers the
changes in Kraken that force edits. §2 covers the headline theorems. Appendices 1-4 (moved to `doc/evidence/port-statements.md`) list every
changed, removed and added declaration; they are generated from the declaration headers (the
text up to the first `:=`). Appendix 5 gives old and new text of every definition whose body
changed, including those whose header did not; for a `Prop`-valued definition such as `Step1ConjStatement`,
`Reach` or `RefinementStep1For`, the body is the statement.

## 1. What changed in Kraken, and the rule each change forces

| Kraken change | Fork (6930e39c) | Upstream (f714b538) | Rule applied here |
|---|---|---|---|
| Labels | `class Labels` with total `label : Label → Int64` (missing label: `-1`) and `gotSlot : Label → Int64` | `Kraken.Labels` with `label? : Label → Option Int64` and `gotSlot? : Label → Option Int64`. `label! l` / `gotSlot! l` return the opaque `unresolvedLabel l` / `unresolvedGotSlot l` on `none` | A statement that gave a label's address, `label l = a`, now reads `label? l = some a`. That is the same fact plus "it is defined". Semantics use sites read `label! l`. |
| `ConstExpr.interp` | total, through `Labels.label` | `ConstExpr.interp!`, through `label!` / `gotSlot!` | renamed at every use |
| `Layout` | one global `Layout` (`start`, `instrSize : Nat → Nat`); `Layout.size d i` | `Layout (p : Program)`, indexed by its program; `Layout.size i` reads `p[i]?`. `WellFormedLayout p` adds `no_overflow : p.size < 2^64` and `unique_labels : p.labels.Nodup` | Each layout is built over its own program. `Kraken.Layout.instrSize Instr ConstExpr k` becomes `Host.layout.instrSize k`. |
| `Host` | `prog`, `layout : Layout`, `gotSlot : Label → Int64`, `addr_determines_offset` | `prog`, `layout : WellFormedLayout prog`, `gotSlot : Label → Option Int64 := fun _ => none` | Each concrete host proves `no_overflow` and `unique_labels` (by `decide`, or from `Image.WF`). It no longer proves `addr_determines_offset`, which follows from `no_overflow` (`Kraken.Program.sizeBefore_eq_of_addrOf_eq`). |
| `step1` | `step1 [Layout] [Labels] e s post := (e.step s .done inferInstance).All post` | `step1 e (gotSlot := fun _ => none) s post := (e.step s .done (e.labels gotSlot)).All post` | `step1 Host.exe` becomes `step1 Host.exe Host.gotSlot` |
| `Executable.eval` | runs `straightline` blocks; `labels : Option Labels` (`none`: compute them, refuse GOT accesses) | runs one `step` per call; `labels : Labels := e.labels` | The mirror `evalT` follows; see §3 |
| removed | `Executable.straightline`, `directivesFromAddress`, `AvxOperand`, `hasSlot` | — | `Exec/Straightline.lean` deleted (§3) |
| `BitOffset.interp` | CPS (`ret : Nat → Effects`) | returns `Nat` | proofs only; `S_bt`'s statement is unchanged |
| `BitVec.cpop_` | local copy for Lean 4.27/4.28 | core `BitVec.cpop` | renamed (group D) |
| new `Operation`s | — | `tzcnt`, `lzcnt`, `bsr`, `popcnt`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`, `vmovaps`, `vmovdqa` | in no instruction set: `Ext/UpstreamOps.lean` proves `extX_not_upstreamOp`. The encoder returns `none` for them, by explicit arms. (Note of 2026-12-09, after the port: extension round 2 admitted some of them; see below the table.) |

**Note (2026-12-09, after the port).** The row "new `Operation`s" and the `bsr` paragraph below
record the state at the port. Extension round 2 (`doc/design/EXTEND-2.md`) later proved forms of
some of these operations and narrowed the guard in `KrakenRefinement/Ext/UpstreamOps.lean`
(`upstreamOpB`, `not_extX_upstream_ops`) to the forms that stay out: stage S1 the bit counts
`tzcnt`, `lzcnt`, `popcnt`, `bsr` at 64, 32 and 16 bits with a register or a base-register memory
source, and `shlx`, `sarx`, `shrx`, `rorx` with register operands; stage S3 `btc` with a register
destination at W64/W32/W16; stage S7 the bit counts at every address-size-64 memory operand.
Since S1, `Enc.enc` encodes `tzcnt`, `lzcnt`, `popcnt`, `bsr` and `xchg`, and `Enc.encX` encodes
`rorx`, `shlx`, `shrx`, `sarx`, `vmovaps` and `vmovdqa`; since S3, `Enc.enc` encodes `btc` with a
register destination. Extension round 3 (`doc/design/EXTEND-3.md`, "Round 3 as integrated")
narrowed the guard again: stage T1 for `xchg` (two registers; memory at address size 64, or with
a base register or no base at address size 32), stage T2 for `shlx`, `sarx`, `shrx`, `rorx` with a
memory source and for `vmovaps`/`vmovdqa` (register-register, loads, xmm stores; address sizes 64
and 32), stage T4 for `btc [b + ix + e], imm8` at address size 64, and stage T5 for the bit counts
at address size 32 (no `rip` base). Since T4, `Enc.enc` also encodes `btc` with a memory
destination. The forms still named in `not_extX_upstream_ops` (among them `btc [m], r`, the ymm
stores of `vmovaps`/`vmovdqa`, and address size 16) are in no set. Extension round 4
(`doc/design/EXTEND-4.md`, "Round 4 as integrated") narrowed it twice more: stage P2 for
`btc [b + ix + e], r` at address size 64 (the `btc [m], r` conjunct now excludes a memory offset
only; address size 32, no or a `rip` base and 8 bits stay excluded by their own conjuncts), and
stage P4 for the `vmovaps`/`vmovdqa` ymm stores at address size 64 and at 32 with a base register
or none (still excluded: address size 16 and 8, a `rip` base at 32). Appendix 5's (`doc/evidence/port-statements.md`) `operationForms`
and `avxForms` entries also describe the state at the port.

Why `step1 Host.exe Host.gotSlot` is the same predicate as the fork's `step1 Host.exe`: under
`[Host]` the fork's `Labels` instance was `Host.exe.labels Host.gotSlot`, and upstream's `step1`
takes `e.labels gotSlot` explicitly. `Executable.step` is the same definition in both
(`Directives.interp (e.directivesAtAddress s.pc) …`). `Effects.All` is unchanged, including
`require_exec_access`, which upstream now wraps around each instruction and which `All` passes
through.

Semantics changes that touch the proved sets:
- `bt` and `bts` (`S_bt`, `Ext/Bt.lean`). The only change is the non-CPS `BitOffset.interp`. The
  bit index is the same expression, `(reg).toNat % w.bits` or `(imm.take 8).toNat % w.bits`. The
  CF and ZF updates and the `bts` write are the same text. The `S_bt` simulation proofs build
  unchanged except for that unfolding.
- `bsr` and CF. `bsr`, `tzcnt`, `lzcnt`, `popcnt` and `btc` are new. They are outside every
  proved set, so no CF proof depends on them. (At the port; round 2 later proved forms of all
  five, with their own CF proofs: see the note above.)
- How this was checked. `diff` compares the upstream `Kraken/X64/Semantics.lean`, with
  `interp!`/`label!` renamed back, against `doc/evidence/fork/Semantics-fork.lean`. Inside
  `Instr.interp` it shows only three kinds of change: the new operations, the `bt`/`bts`
  unfolding above, and the reformatted `lea` (same expression). Outside `Instr.interp` it shows
  the `Labels`, `Layout`, `eval` and `straightline` changes of the table, the removal of
  `AvxOperand` (no operation used it), `cpop_` → `cpop`, and `@[kstep]` attributes.
  `Kraken/X64/Syntax.lean` differs from the fork only by the new constructors and the removed
  `AvxOperand` and `hasSlot`.

## 2. The headline theorems

The headers of these declarations are byte-identical to `a9d2873`: `headline`, `headline_sig`,
`headline_990`, `headline_ext`, `headline_extX`, `headline_step1`, `headline_990_step1`,
`headline_ext_step1`, `headline_ext_step1X`, `headline_extX_step1X`, `instrSim_transfer`,
`refinementFor_enc_restrict`, `RefinementFor`, `RefinementSigFor`, `RefinementStep1For`,
`RefinementStep1XFor`, `StepSimFor`, `R` and `step1C`.

Three changes in their bodies and their quantifier domain come from Kraken:

1. **`step1C` and the step1 premises** use `step1 Host.exe Host.gotSlot`, which is the same
   predicate (§1).
2. **`∀ [Host]` ranges over upstream's `Host`.** The old class needed `addr_determines_offset`.
   The new one needs `no_overflow` and `unique_labels`, and `no_overflow` implies
   `addr_determines_offset`. So every new `Host` gives an old one with the same program, start and sizes; its GOT
   map becomes `gotSlot! ∘ Host.gotSlot`, and an old total map `g` corresponds to the new
   `some ∘ g`. The old class also admitted hosts the new one
   rejects: programs with a duplicate label, or with a total size of at least `2^64` where
   addresses still determine offsets. The headline says nothing about those hosts now. This is
   forced, since Kraken's own `Host` excludes them and no Kraken proof can be about one. Every
   concrete host in this repository meets the new conditions: `six_wf`, `verify_wf`, the per-batch
   `<x>_wf` witnesses, and `decide` for the small witnesses.
3. **Unresolved labels.** For a label with no definition, `label!` is the opaque
   `unresolvedLabel l` rather than `-1`. The headlines quantify over every host. The encoder and
   Kraken read the same `label!` value, so the theorems hold whatever that value is. They do not
   become vacuous on the real hosts, which never reach it. `Programs/Resolved.lean` proves that
   every label any directive of `sixHost` (22 distinct) or `verifyHost` (40 distinct) uses has an
   address, and `Programs/ResolvedFns.lean` proves the same for the twelve per-function hosts the
   headline instances are stated on (`ae85Hosts_labels_resolved`, `a3a20Hosts_labels_resolved`)
   and for the other four per-function hosts in the tree (`i2Hosts_labels_resolved`): those of
   `xmssVerifyFn` and `wotsLeafFn`, the two of the eight ae850bda functions that I-2 makes not
   `Encodable` (`headline_i2`), so no headline instance is stated on them, and of their
   `Dropped` variants, which are `Encodable`, so `headline` applies to them.
   `fnHosts_usedLabels_count` shows each guard is about a non-empty label set (8 and 21 distinct
   labels for `xmssVerifyFn` and `wotsLeafFn`).
   The exec-diff corpus 4 run does reach `unresolvedLabel`: it parses only 12 text functions of
   the ae850bda file, so `rust_begin_unwind` (not parsed) and the `.rodata` round-constant label
   are undefined there. That run is a harness parse, not one of these hosts.
   GOT slots of `Image.host` are total (`Image.slots l = some …`). That `usedLabels` covers every
   label a step reads is Kraken's `Directives.interp_mono`; `step_labels_irrelevant` and its
   instances `sixHost_step_labels_irrelevant` and `verifyHost_step_labels_irrelevant` state the
   consequence: every `Executable.step` of those hosts is the same under any extension of their
   labels, so no step depends on what `unresolvedLabel` is. `label_eq_neg_one` became
   `label_eq_unresolved`.

`Step1ConjStatement` (`Statement/Main.lean`), proved by `step1_conj`, changes its quantifier
because `step1` changed its signature:

```lean
-- old
def Step1ConjStatement : Prop := ∀ [Layout] [Labels] (e : Executable) (s : MachineState)
  (Q Q' : MachineState → Prop), step1 e s Q → step1 e s Q' → step1 e s (fun x => Q x ∧ Q' x)
-- new
def Step1ConjStatement : Prop := ∀ (e : Executable) (gotSlot : Label → Option Int64)
  (s : MachineState) (Q Q' : MachineState → Prop),
  step1 e gotSlot s Q → step1 e gotSlot s Q' → step1 e gotSlot s (fun x => Q x ∧ Q' x)
```

The old statement ranged over every `Labels` instance; the new one only over labels of the form
`e.labels gotSlot`, because upstream's `step1 e gotSlot` builds its labels that way and cannot take
others. Nothing is lost: the proof is `Effects.all_and` (same file), which is stated for every
`Effects` value and so covers `(Executable.step e s .done L).All` for any `L`.

`headline_i2` and `ElfFn.noLayout` change shape only where Kraken's `Layout` became indexed by its
program. "No layout gives the ELF sizes" now quantifies over `Kraken.Layout f.code` (group B).
`headline_990_layout` states its label facts with `label?` (group A).

## 3. The Exec layer (the executable `eval` against `step1`)

Upstream removed `Executable.straightline`, so `Exec/Straightline.lean` and its block lemmas are
gone. `evalT` mirrors the new `eval`: one `Executable.step` per call, with non-`Option` labels.
- `evalT_ok` and `evalT_error` lose the hypothesis `AddrDeterminesOffset e`. That hypothesis
  linked `straightline` to `step1`, and one step per call does not need it. The new statements
  are stronger: they hold for every `Executable`.
- `evalT_none_ok_host` and `evalT_none_error_host` now mean "`eval` with its default labels
  `e.labels`", which is what upstream's `eval` does when no labels are passed. They drop the
  `fuel + 1` offset and the GOT-refusal side condition, because upstream has no refusal path.
  `evalT_none` is removed for the same reason.
- `fakeLayout_addrDeterminesOffset` is replaced by `fakeLayout_size_lt`: the fake layout's
  program size is below `2^16`, the bound `fakeHost` needs for `no_overflow`. `fakeHost` gains
  `hlab : (Kraken.Program.labels prog).Nodup`, forced by `WellFormedLayout.unique_labels`. So
  `fakeHost` and the `*_host` theorems reached through it now cover only programs with distinct
  labels. The exec-diff harness counts the programs that fail this (it does not reject them):
  none in corpora 1, 2 and 4, and 804 of the 2000 random programs of corpus 3. For those, the
  Host-free `evalT_ok`/`evalT_error` with `Step1Leaf.post` still link `eval` to `step1`.
- `Steps.inv`, `Steps.eventually` and `Step1Leaf.post` are stated over `e.labels gotSlot` for a
  `gotSlot`, so they meet the upstream `step1 e gotSlot`.

## 4. compose/

`compose/` is not changed. leanVM's proofs at 3a2085219b are written against the fork, and
`compose/lakefile.toml` still pins `kevaundray/kraken@6930e39c`, so it does not build against this
package's new pin. Composition is parked until leanVM moves to upstream Kraken. Then
`compose/` needs its Kraken pin moved, and its `step1 Host.exe` premises become
`step1 Host.exe Host.gotSlot` (or the default `none` slots, if leanVM's hosts have none).


## Appendices 1-5 (moved)

The five appendices (every statement whose text changed beyond the mechanical rules, grouped A-E
by the Kraken change of §1 that forced it; the 67 statements changed only by the mechanical rules;
the declarations removed; the declarations added; and old and new text of every definition whose
body changed) are in [evidence/port-statements.md](evidence/port-statements.md), verbatim and
under the same headings.
