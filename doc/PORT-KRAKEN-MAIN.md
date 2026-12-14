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
the old and new text and says why the new statement means the same or more. §1 covers the
changes in Kraken that force edits. §2 covers the headline theorems. Appendices 1-4 list every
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
or none (still excluded: address size 16 and 8, a `rip` base at 32). Appendix 5's `operationForms`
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


## Appendix 1: every statement whose text changed beyond the mechanical rules

Generated from the declaration headers at `a9d2873` and at the port head (text up to the first `:=`). Grouped by the Kraken change of §1 that forced it. The line under each group heading says why the new statement means the same or more.


### A. Labels became partial (`label?`, `label!`, `Option` GOT slots)

A fact `label l = a` becomes `label? l = some a`: the same address, plus the fact that the label is defined (stronger). Functions that returned `-1` for a missing label now return `none`. `Image.slots` becomes `some …` for every label, so GOT slots stay total.

- `Exec.Witness.w_end` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  theorem w_end : wLabels.label "end" = 0x40100c
  -- new
  theorem w_end : wLabels.label? "end" = some 0x40100c
  ```
- `headline_990_layout` (KrakenRefinement/Headline990.lean)
  ```lean
  -- old
  theorem headline_990_layout : Programs3a20.xmssVerifyFn.allPos = true ∧ verifyImage.allPos = true ∧ Programs3a20.xmssVerifyFn.labels.label Programs3a20.xmssVerifyFn.entry = .ofNat Programs3a20.xmssVerifyFn.start ∧ verifyImage.labels.label Programs3a20.xmssVerifyFn.entry = .ofNat Programs3a20.xmssVerifyFn.start ∧ Programs3a20.xmssVerifyFn.code.IsInfixAt Programs3a20.xmssVerifyFn.prog 13 ∧ Programs3a20.xmssVerifyFn.code.IsInfixAt verifyImage.prog 74
  -- new
  theorem headline_990_layout : Programs3a20.xmssVerifyFn.allPos = true ∧ verifyImage.allPos = true ∧ Programs3a20.xmssVerifyFn.labels.label? Programs3a20.xmssVerifyFn.entry = some (.ofNat Programs3a20.xmssVerifyFn.start) ∧ verifyImage.labels.label? Programs3a20.xmssVerifyFn.entry = some (.ofNat Programs3a20.xmssVerifyFn.start) ∧ Programs3a20.xmssVerifyFn.code.IsInfixAt Programs3a20.xmssVerifyFn.prog 13 ∧ Programs3a20.xmssVerifyFn.code.IsInfixAt verifyImage.prog 74
  ```
- `Programs.finalize_entry` (KrakenRefinement/Programs/EncFinalize.lean)
  ```lean
  -- old
  theorem finalize_entry : finalizeFn.labels.label finalizeFn.entry = .ofNat finalizeFn.start
  -- new
  theorem finalize_entry : finalizeFn.labels.label? finalizeFn.entry = some (.ofNat finalizeFn.start)
  ```
- `Programs.keccakF_entry` (KrakenRefinement/Programs/EncKeccakF.lean)
  ```lean
  -- old
  theorem keccakF_entry : keccakFFn.labels.label keccakFFn.entry = .ofNat keccakFFn.start
  -- new
  theorem keccakF_entry : keccakFFn.labels.label? keccakFFn.entry = some (.ofNat keccakFFn.start)
  ```
- `Programs.layerRead_entry` (KrakenRefinement/Programs/EncLayerRead.lean)
  ```lean
  -- old
  theorem layerRead_entry : layerReadFn.labels.label layerReadFn.entry = .ofNat layerReadFn.start
  -- new
  theorem layerRead_entry : layerReadFn.labels.label? layerReadFn.entry = some (.ofNat layerReadFn.start)
  ```
- `Programs.memcpy_entry` (KrakenRefinement/Programs/EncMemcpy.lean)
  ```lean
  -- old
  theorem memcpy_entry : memcpyFn.labels.label memcpyFn.entry = .ofNat memcpyFn.start
  -- new
  theorem memcpy_entry : memcpyFn.labels.label? memcpyFn.entry = some (.ofNat memcpyFn.start)
  ```
- `Programs.memset_entry` (KrakenRefinement/Programs/EncMemset.lean)
  ```lean
  -- old
  theorem memset_entry : memsetFn.labels.label memsetFn.entry = .ofNat memsetFn.start
  -- new
  theorem memset_entry : memsetFn.labels.label? memsetFn.entry = some (.ofNat memsetFn.start)
  ```
- `Programs.update_entry` (KrakenRefinement/Programs/EncUpdate.lean)
  ```lean
  -- old
  theorem update_entry : updateFn.labels.label updateFn.entry = .ofNat updateFn.start
  -- new
  theorem update_entry : updateFn.labels.label? updateFn.entry = some (.ofNat updateFn.start)
  ```
- `Programs.Image.slots` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  def slots (l : Label) : Int64
  -- new
  def slots (l : Label) : Option Int64
  ```
- `Programs.labelAddr` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  def labelAddr (l : Label) : Int64 → List (Kraken.Sized Directive) → Int64 | …
  -- new
  def labelAddr (l : Label) : Int64 → List (Kraken.Sized Directive) → Option Int64 | …
  ```
- `Programs.labelAddr_eq` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem labelAddr_eq (l : Label) : ∀ (cs : List (Kraken.Sized Directive)) (a : Int64), ((Kraken.Executable.withAddresses ⟨a, cs⟩).findSome? (fun {directive, addr, ..} => if directive = .label l then .some addr else .none)).getD (-1) = labelAddr l a cs | …
  -- new
  theorem labelAddr_eq (l : Label) : ∀ (cs : List (Kraken.Sized Directive)) (a : Int64), (Kraken.Executable.withAddresses ⟨a, cs⟩).findSome? (fun {directive, addr, ..} => if directive.isLabel l then .some addr else .none) = labelAddr l a cs | …
  ```
- `Programs.labels_eq` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem labels_eq (e : Executable) (slots : Label → Int64) : e.labels slots = ⟨fun l => labelAddr l e.startAddr e.program, slots⟩
  -- new
  theorem labels_eq (e : Executable) (slots : Label → Option Int64) : e.labels slots = ⟨fun l => labelAddr l e.startAddr e.program, slots⟩
  ```
- `Programs.six_entry` (KrakenRefinement/Programs/Six.lean)
  ```lean
  -- old
  theorem six_entry : ∀ f ∈ sixSet.fns, sixImage.labels.label f.entry = .ofNat f.start
  -- new
  theorem six_entry : ∀ f ∈ sixSet.fns, sixImage.labels.label? f.entry = some (.ofNat f.start)
  ```
- `Programs.rodata_label` (KrakenRefinement/Programs/Start.lean)
  ```lean
  -- old
  theorem rodata_label : sixImage.labels.label ".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5" = 0x2001c8 ∧ rodataBase.toNat = LeanXmssElf.Rodata.start
  -- new
  theorem rodata_label : sixImage.labels.label? ".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5" = some 0x2001c8 ∧ rodataBase.toNat = LeanXmssElf.Rodata.start
  ```
- `Programs.start_gotLabel` (KrakenRefinement/Programs/Start.lean)
  ```lean
  -- old
  theorem start_gotLabel : sixImage.labels.label memcpyFn.entry = 0x2015e0 ∧ sixImage.labels.label memsetFn.entry = 0x201640
  -- new
  theorem start_gotLabel : sixImage.labels.label? memcpyFn.entry = some 0x2015e0 ∧ sixImage.labels.label? memsetFn.entry = some 0x201640
  ```
- `Programs.start_pc` (KrakenRefinement/Programs/Start.lean)
  ```lean
  -- old
  theorem start_pc : startMemcpy.pc = sixImage.labels.label memcpyFn.entry ∧ startMemset.pc = sixImage.labels.label memsetFn.entry ∧ startKeccakF.pc = sixImage.labels.label keccakFFn.entry ∧ startUpdate.pc = sixImage.labels.label updateFn.entry ∧ startFinalize.pc = sixImage.labels.label finalizeFn.entry ∧ startLayerRead.pc = sixImage.labels.label layerReadFn.entry
  -- new
  theorem start_pc : sixImage.labels.label? memcpyFn.entry = some startMemcpy.pc ∧ sixImage.labels.label? memsetFn.entry = some startMemset.pc ∧ sixImage.labels.label? keccakFFn.entry = some startKeccakF.pc ∧ sixImage.labels.label? updateFn.entry = some startUpdate.pc ∧ sixImage.labels.label? finalizeFn.entry = some startFinalize.pc ∧ sixImage.labels.label? layerReadFn.entry = some startLayerRead.pc
  ```
- `Programs.start_ret` (KrakenRefinement/Programs/Start.lean)
  ```lean
  -- old
  theorem start_ret : sixImage.labels.label "_start" = 0x2015c0 ∧ (letI
  -- new
  theorem start_ret : sixImage.labels.label? "_start" = some 0x2015c0 ∧ (letI
  ```
- `Programs3a20.finalize_entry` (KrakenRefinement/Programs3a20/EncFinalize.lean)
  ```lean
  -- old
  theorem finalize_entry : finalizeFn.labels.label finalizeFn.entry = .ofNat finalizeFn.start
  -- new
  theorem finalize_entry : finalizeFn.labels.label? finalizeFn.entry = some (.ofNat finalizeFn.start)
  ```
- `Programs3a20.keccakF_entry` (KrakenRefinement/Programs3a20/EncKeccakF.lean)
  ```lean
  -- old
  theorem keccakF_entry : keccakFFn.labels.label keccakFFn.entry = .ofNat keccakFFn.start
  -- new
  theorem keccakF_entry : keccakFFn.labels.label? keccakFFn.entry = some (.ofNat keccakFFn.start)
  ```
- `Programs3a20.memcpy_entry` (KrakenRefinement/Programs3a20/EncMemcpy.lean)
  ```lean
  -- old
  theorem memcpy_entry : memcpyFn.labels.label memcpyFn.entry = .ofNat memcpyFn.start
  -- new
  theorem memcpy_entry : memcpyFn.labels.label? memcpyFn.entry = some (.ofNat memcpyFn.start)
  ```
- `Programs3a20.memset_entry` (KrakenRefinement/Programs3a20/EncMemset.lean)
  ```lean
  -- old
  theorem memset_entry : memsetFn.labels.label memsetFn.entry = .ofNat memsetFn.start
  -- new
  theorem memset_entry : memsetFn.labels.label? memsetFn.entry = some (.ofNat memsetFn.start)
  ```
- `Programs3a20.update_entry` (KrakenRefinement/Programs3a20/EncUpdate.lean)
  ```lean
  -- old
  theorem update_entry : updateFn.labels.label updateFn.entry = .ofNat updateFn.start
  -- new
  theorem update_entry : updateFn.labels.label? updateFn.entry = some (.ofNat updateFn.start)
  ```
- `Programs3a20.xmssVerify_entry` (KrakenRefinement/Programs3a20/EncXmssVerify.lean)
  ```lean
  -- old
  theorem xmssVerify_entry : xmssVerifyFn.labels.label xmssVerifyFn.entry = .ofNat xmssVerifyFn.start
  -- new
  theorem xmssVerify_entry : xmssVerifyFn.labels.label? xmssVerifyFn.entry = some (.ofNat xmssVerifyFn.start)
  ```
- `Programs3a20.rodata_label` (KrakenRefinement/Programs3a20/Start.lean)
  ```lean
  -- old
  theorem rodata_label : verifyImage.labels.label ".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5" = 0x200190 ∧ rodataBase.toNat = LeanXmss3a20Elf.Rodata.start
  -- new
  theorem rodata_label : verifyImage.labels.label? ".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5" = some 0x200190 ∧ rodataBase.toNat = LeanXmss3a20Elf.Rodata.start
  ```
- `Programs3a20.start_pc` (KrakenRefinement/Programs3a20/Start.lean)
  ```lean
  -- old
  theorem start_pc : starts.map (·.pc) = fns.map (verifyImage.labels.label ·.entry)
  -- new
  theorem start_pc : starts.map (some ·.pc) = fns.map (verifyImage.labels.label? ·.entry)
  ```
- `Programs3a20.start_ret` (KrakenRefinement/Programs3a20/Start.lean)
  ```lean
  -- old
  theorem start_ret : verifyImage.labels.label "_start" = 0x2014b0 ∧ (letI
  -- new
  theorem start_ret : verifyImage.labels.label? "_start" = some 0x2014b0 ∧ (letI
  ```
- `Programs3a20.verify_entry` (KrakenRefinement/Programs3a20/Verify.lean)
  ```lean
  -- old
  theorem verify_entry : ∀ f ∈ verifySet.fns, verifyImage.labels.label f.entry = .ofNat f.start
  -- new
  theorem verify_entry : ∀ f ∈ verifySet.fns, verifyImage.labels.label? f.entry = some (.ofNat f.start)
  ```

### B. `Layout` is indexed by its program; `Host` carries a `WellFormedLayout`

A layout is now built over its program, with the same `start` and `instrSize`, so every address and size is the same number. `NoWrap` hypotheses become `WF = NoWrap ∧ LabelsNodup`, because Kraken's `WellFormedLayout` asks for both. Every concrete image discharges `WF` by `decide` (`<x>_wf`). `fakeHost` gains the `Nodup` hypothesis for the same reason. The per-address `_next` lemmas only spell `instrSize` the new way.

- `Exec.fakeHost` (KrakenRefinement/Exec/FakeLayout.lean)
  ```lean
  -- old
  @[instance_reducible] def fakeHost (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) : Host where
  -- new
  @[instance_reducible] def fakeHost (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) (hlab : (Kraken.Program.labels prog).Nodup) : Host where
  ```
- `Exec.fakeHost_exe` (KrakenRefinement/Exec/FakeLayout.lean)
  ```lean
  -- old
  theorem fakeHost_exe (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) : @Host.exe (fakeHost prog hsize) = prog.fakeLayout
  -- new
  theorem fakeHost_exe (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) (hlab : (Kraken.Program.labels prog).Nodup) : @Host.exe (fakeHost prog hsize hlab) = prog.fakeLayout
  ```
- `Exec.fakeHost_labels` (KrakenRefinement/Exec/FakeLayout.lean)
  ```lean
  -- old
  theorem fakeHost_labels (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) : (@instLabelsOfHost (fakeHost prog hsize)) = prog.fakeLayout.labels panicSlots
  -- new
  theorem fakeHost_labels (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) (hlab : (Kraken.Program.labels prog).Nodup) : (@instLabelsOfHost (fakeHost prog hsize hlab)) = prog.fakeLayout.labels
  ```
- `Exec.fakeLayoutOf` (KrakenRefinement/Exec/FakeLayout.lean)
  ```lean
  -- old
  @[instance_reducible] def fakeLayoutOf (prog : Program) : Layout
  -- new
  @[instance_reducible] def fakeLayoutOf (prog : Program) : Kraken.Layout prog
  ```
- `Exec.Witness.dLayout` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def dLayout : Layout where
  -- new
  @[instance_reducible] def dLayout : Kraken.Layout dProg where
  ```
- `Exec.Witness.wLayout` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def wLayout : Layout where
  -- new
  @[instance_reducible] def wLayout : Kraken.Layout wProg where
  ```
- `Ext.addr32_next_0` (KrakenRefinement/Ext/Addr32Witness.lean)
  ```lean
  -- old
  private theorem addr32_next_0 : Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1
  -- new
  private theorem addr32_next_0 : Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1
  ```
- `Ext.bt_next_0` (KrakenRefinement/Ext/BtWitness.lean)
  ```lean
  -- old
  private theorem bt_next_0 : Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1
  -- new
  private theorem bt_next_0 : Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1
  ```
- `e1_addrOf_1` (KrakenRefinement/Ext/E1/Witness.lean)
  ```lean
  -- old
  private theorem e1_addrOf_1 : Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1
  -- new
  private theorem e1_addrOf_1 : Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1
  ```
- `e1_addrOf_2` (KrakenRefinement/Ext/E1/Witness.lean)
  ```lean
  -- old
  private theorem e1_addrOf_2 : Host.addrOf 1 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 1) = Host.addrOf 2
  -- new
  private theorem e1_addrOf_2 : Host.addrOf 1 + Int64.ofNat (Host.layout.instrSize 1) = Host.addrOf 2
  ```
- `Ext.extMisc_next_4` (KrakenRefinement/Ext/ExtMiscWitness.lean)
  ```lean
  -- old
  private theorem extMisc_next_4 : Host.addrOf 4 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 4) = Host.addrOf 5
  -- new
  private theorem extMisc_next_4 : Host.addrOf 4 + Int64.ofNat (Host.layout.instrSize 4) = Host.addrOf 5
  ```
- `Programs.Image.checkX_host` (KrakenRefinement/Ext/LayoutX.lean)
  ```lean
  -- old
  theorem checkX_host (hw : f.NoWrap) (h : f.checkX = true) : letI
  -- new
  theorem checkX_host (hw : f.WF) (h : f.checkX = true) : letI
  ```
- `Programs.Image.codeConsistentX` (KrakenRefinement/Ext/LayoutX.lean)
  ```lean
  -- old
  theorem codeConsistentX (hw : f.NoWrap) (hints : Nat → encX.Hint) : @CodeConsistent (f.host hw) encX hints
  -- new
  theorem codeConsistentX (hw : f.WF) (hints : Nat → encX.Hint) : @CodeConsistent (f.host hw) encX hints
  ```
- `Programs.Image.encodableX` (KrakenRefinement/Ext/LayoutX.lean)
  ```lean
  -- old
  theorem encodableX (hw : f.NoWrap) (h : f.checkX = true) : @Encodable (f.host hw) encX (fun _ => hintX0)
  -- new
  theorem encodableX (hw : f.WF) (h : f.checkX = true) : @Encodable (f.host hw) encX (fun _ => hintX0)
  ```
- `Ext.narrowRI_next_0` (KrakenRefinement/Ext/NarrowRIWitness.lean)
  ```lean
  -- old
  private theorem narrowRI_next_0 : Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1
  -- new
  private theorem narrowRI_next_0 : Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1
  ```
- `Ext.narrow_next_0` (KrakenRefinement/Ext/NarrowWitness.lean)
  ```lean
  -- old
  private theorem narrow_next_0 : Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1
  -- new
  private theorem narrow_next_0 : Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1
  ```
- `Ext.narrow_next_5` (KrakenRefinement/Ext/NarrowWitness.lean)
  ```lean
  -- old
  private theorem narrow_next_5 : Host.addrOf 5 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 5) = Host.addrOf 6
  -- new
  private theorem narrow_next_5 : Host.addrOf 5 + Int64.ofNat (Host.layout.instrSize 5) = Host.addrOf 6
  ```
- `Ext.joint_next` (KrakenRefinement/Ext/RepJointWitness.lean)
  ```lean
  -- old
  private theorem joint_next (k : Nat) (hk : k < 4) : Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) = Host.addrOf (k + 1)
  -- new
  private theorem joint_next (k : Nat) (hk : k < 4) : Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1)
  ```
- `Ext.image_byteAddr_lt` (KrakenRefinement/Ext/RepWitness.lean)
  ```lean
  -- old
  theorem image_byteAddr_lt {f : Image} (hw : f.NoWrap) {e : Nat} (hend : f.base + (f.exeProg.map (·.size)).sum = e) (he : e < 2 ^ 64) (hints : Nat → Enc.enc.Hint) {k j : Nat} (hj : j < (@codeBytes (f.host hw) Enc.enc hints k).length) : (@byteAddr (f.host hw) k j).toNat < e
  -- new
  theorem image_byteAddr_lt {f : Image} (hw : f.WF) {e : Nat} (hend : f.base + (f.exeProg.map (·.size)).sum = e) (he : e < 2 ^ 64) (hints : Nat → Enc.enc.Hint) {k j : Nat} (hj : j < (@codeBytes (f.host hw) Enc.enc hints k).length) : (@byteAddr (f.host hw) k j).toNat < e
  ```
- `Ext.string_next_0` (KrakenRefinement/Ext/RepWitness.lean)
  ```lean
  -- old
  private theorem string_next_0 : Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1
  -- new
  private theorem string_next_0 : Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1
  ```
- `Ext.rot816_next_3` (KrakenRefinement/Ext/Rot816Witness.lean)
  ```lean
  -- old
  private theorem rot816_next_3 : Host.addrOf 3 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 3) = Host.addrOf 4
  -- new
  private theorem rot816_next_3 : Host.addrOf 3 + Int64.ofNat (Host.layout.instrSize 3) = Host.addrOf 4
  ```
- `Ext.rot816_next_5` (KrakenRefinement/Ext/Rot816Witness.lean)
  ```lean
  -- old
  private theorem rot816_next_5 : Host.addrOf 5 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 5) = Host.addrOf 6
  -- new
  private theorem rot816_next_5 : Host.addrOf 5 + Int64.ofNat (Host.layout.instrSize 5) = Host.addrOf 6
  ```
- `Ext.shift2_next_0` (KrakenRefinement/Ext/Shift2Witness.lean)
  ```lean
  -- old
  private theorem shift2_next_0 : Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1
  -- new
  private theorem shift2_next_0 : Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1
  ```
- `Ext.shift2_next_19` (KrakenRefinement/Ext/Shift2Witness.lean)
  ```lean
  -- old
  private theorem shift2_next_19 : Host.addrOf 19 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 19) = Host.addrOf 20
  -- new
  private theorem shift2_next_19 : Host.addrOf 19 + Int64.ofNat (Host.layout.instrSize 19) = Host.addrOf 20
  ```
- `Ext.arith_next` (KrakenRefinement/Ext/SseArithWitness.lean)
  ```lean
  -- old
  private theorem arith_next (k : Nat) (hk : k ≤ 2) : Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) = Host.addrOf (k + 1)
  -- new
  private theorem arith_next (k : Nat) (hk : k ≤ 2) : Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1)
  ```
- `Ext.image_byteAddrX_lt` (KrakenRefinement/Ext/SseMemWitness.lean)
  ```lean
  -- old
  theorem image_byteAddrX_lt {f : Image} (hw : f.NoWrap) {e : Nat} (hend : f.base + (f.exeProg.map (·.size)).sum = e) (he : e < 2 ^ 64) (hints : Nat → Enc.encX.Hint) {k j : Nat} (hj : j < (@codeBytes (f.host hw) Enc.encX hints k).length) : (@byteAddr (f.host hw) k j).toNat < e
  -- new
  theorem image_byteAddrX_lt {f : Image} (hw : f.WF) {e : Nat} (hend : f.base + (f.exeProg.map (·.size)).sum = e) (he : e < 2 ^ 64) (hints : Nat → Enc.encX.Hint) {k j : Nat} (hj : j < (@codeBytes (f.host hw) Enc.encX hints k).length) : (@byteAddr (f.host hw) k j).toNat < e
  ```
- `Ext.mem_next` (KrakenRefinement/Ext/SseMemWitness.lean)
  ```lean
  -- old
  private theorem mem_next (k : Nat) (hk : k ≤ 3) : Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) = Host.addrOf (k + 1)
  -- new
  private theorem mem_next (k : Nat) (hk : k ≤ 3) : Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1)
  ```
- `Ext.sse_next` (KrakenRefinement/Ext/SseWitness.lean)
  ```lean
  -- old
  private theorem sse_next (k : Nat) (hk : k ≤ 2) : Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) = Host.addrOf (k + 1)
  -- new
  private theorem sse_next (k : Nat) (hk : k ≤ 2) : Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1)
  ```
- `Ext.unary2_next_0` (KrakenRefinement/Ext/Unary2Witness.lean)
  ```lean
  -- old
  private theorem unary2_next_0 : Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1
  -- new
  private theorem unary2_next_0 : Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1
  ```
- `Ext.unary2_next_4` (KrakenRefinement/Ext/Unary2Witness.lean)
  ```lean
  -- old
  private theorem unary2_next_4 : Host.addrOf 4 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 4) = Host.addrOf 5
  -- new
  private theorem unary2_next_4 : Host.addrOf 4 + Int64.ofNat (Host.layout.instrSize 4) = Host.addrOf 5
  ```
- `Ext.vmem_next` (KrakenRefinement/Ext/VexMemWitness.lean)
  ```lean
  -- old
  private theorem vmem_next (k : Nat) (hk : k ≤ 3) : Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) = Host.addrOf (k + 1)
  -- new
  private theorem vmem_next (k : Nat) (hk : k ≤ 3) : Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1)
  ```
- `Ext.vex_next` (KrakenRefinement/Ext/VexWitness.lean)
  ```lean
  -- old
  private theorem vex_next (k : Nat) (hk : k ≤ 2) : Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) = Host.addrOf (k + 1)
  -- new
  private theorem vex_next (k : Nat) (hk : k ≤ 2) : Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1)
  ```
- `EncTransfer.addrOf_substProg` (KrakenRefinement/Glue/EncTransfer.lean)
  ```lean
  -- old
  private theorem addrOf_substProg (he : Encodable E' hints) (j : Nat) : (Host.layout.apply (substProg E' hints k)).addrOf j = Host.addrOf j
  -- new
  private theorem addrOf_substProg (he : Encodable E' hints) (j : Nat) : ((substLayout E' hints k).apply (substProg E' hints k)).addrOf j = Host.addrOf j
  ```
- `EncTransfer.map_size_substProg` (KrakenRefinement/Glue/EncTransfer.lean)
  ```lean
  -- old
  private theorem map_size_substProg (he : Encodable E' hints) : (Host.layout.apply (substProg E' hints k)).program.map (·.size) = Host.exe.program.map (·.size)
  -- new
  private theorem map_size_substProg (he : Encodable E' hints) : ((substLayout E' hints k).apply (substProg E' hints k)).program.map (·.size) = Host.exe.program.map (·.size)
  ```
- `EncTransfer.sizeBefore_substProg` (KrakenRefinement/Glue/EncTransfer.lean)
  ```lean
  -- old
  private theorem sizeBefore_substProg (he : Encodable E' hints) (n : Nat) : (Host.layout.apply (substProg E' hints k)).sizeBefore n = Host.exe.sizeBefore n
  -- new
  private theorem sizeBefore_substProg (he : Encodable E' hints) (n : Nat) : ((substLayout E' hints k).apply (substProg E' hints k)).sizeBefore n = Host.exe.sizeBefore n
  ```
- `EncTransfer.size_substDir` (KrakenRefinement/Glue/EncTransfer.lean)
  ```lean
  -- old
  private theorem size_substDir (he : Encodable E' hints) {j : Nat} {d : Directive} (hd : Host.prog[j]? = some d) : Host.layout.size (substDir E' hints k j d) j = Host.layout.size d j
  -- new
  private theorem size_substDir (he : Encodable E' hints) (j : Nat) : @Kraken.Layout.size _ _ (substProg E' hints k) (substLayout E' hints k) j = Host.size j
  ```
- `label_eq_addrOf` (KrakenRefinement/Glue/Unfold.lean)
  ```lean
  -- old
  theorem label_eq_addrOf {k : Nat} {l : Kraken.Label} (hk : Host.prog[k]? = some (.label l : Directive)) (hfirst : ∀ j < k, Host.prog[j]? ≠ some (.label l : Directive)) : Labels.label l = Host.addrOf k
  -- new
  theorem label_eq_addrOf {k : Nat} {l : Kraken.Label} (hk : Host.prog[k]? = some (.label l : Directive)) (hfirst : ∀ j < k, Host.prog[j]? ≠ some (.label l : Directive)) : Kraken.label! l = Host.addrOf k
  ```
- `headline_i2` (KrakenRefinement/Headline.lean)
  ```lean
  -- old
  theorem headline_i2 : ProgIn S_xmss xmssVerifyFn.code ∧ ProgIn S_xmss wotsLeafFn.code ∧ (¬ ∃ L : Layout, ∀ k i, xmssVerifyFn.code[k]? = some (.instr i : Directive) → L.instrSize k = (xmssVerifyFn.codeBytes.getD k []).length) ∧ (¬ ∃ L : Layout, ∀ k i, wotsLeafFn.code[k]? = some (.instr i : Directive) → L.instrSize k = (wotsLeafFn.codeBytes.getD k []).length) ∧ (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat), xmssVerifyFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 52) = 0x204b40 → ¬ Encodable Enc.enc hints) ∧ (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat), wotsLeafFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 447) = 0x2067f0 → ¬ Encodable Enc.enc hints) ∧ (∀ hints, ¬ @Encodable (xmssVerifyFn.host xmssVerify_noWrap) Enc.enc hints) ∧ (∀ hints, ¬ @Encodable (wotsLeafFn.host wotsLeaf_noWrap) Enc.enc hints)
  -- new
  theorem headline_i2 : ProgIn S_xmss xmssVerifyFn.code ∧ ProgIn S_xmss wotsLeafFn.code ∧ (¬ ∃ L : Kraken.Layout xmssVerifyFn.code, ∀ k i, xmssVerifyFn.code[k]? = some (.instr i : Directive) → L.instrSize k = (xmssVerifyFn.codeBytes.getD k []).length) ∧ (¬ ∃ L : Kraken.Layout wotsLeafFn.code, ∀ k i, wotsLeafFn.code[k]? = some (.instr i : Directive) → L.instrSize k = (wotsLeafFn.codeBytes.getD k []).length) ∧ (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat), xmssVerifyFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 52) = 0x204b40 → ¬ Encodable Enc.enc hints) ∧ (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat), wotsLeafFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 447) = 0x2067f0 → ¬ Encodable Enc.enc hints) ∧ (∀ hints, ¬ @Encodable (xmssVerifyFn.host xmssVerify_wf) Enc.enc hints) ∧ (∀ hints, ¬ @Encodable (wotsLeafFn.host wotsLeaf_wf) Enc.enc hints)
  ```
- `six_addrOf_9` (KrakenRefinement/Headline/Witness.lean)
  ```lean
  -- old
  private theorem six_addrOf_9 : Host.addrOf 8 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 8) = Host.addrOf 9
  -- new
  private theorem six_addrOf_9 : Host.addrOf 8 + Int64.ofNat (Host.layout.instrSize 8) = Host.addrOf 9
  ```
- `Programs.ElfFn.noLayout` (KrakenRefinement/Programs/I2.lean)
  ```lean
  -- old
  theorem ElfFn.noLayout (f : ElfFn) {k : Nat} (h : f.EmptyAt k) : ¬ ∃ L : Layout, ∀ k i, f.code[k]? = some (.instr i : Directive) → L.instrSize k = (f.codeBytes.getD k []).length
  -- new
  theorem ElfFn.noLayout (f : ElfFn) {k : Nat} (h : f.EmptyAt k) : ¬ ∃ L : Kraken.Layout f.code, ∀ k i, f.code[k]? = some (.instr i : Directive) → L.instrSize k = (f.codeBytes.getD k []).length
  ```
- `Programs.wotsLeaf_noLayout` (KrakenRefinement/Programs/I2.lean)
  ```lean
  -- old
  theorem wotsLeaf_noLayout : ¬ ∃ L : Layout, ∀ k i, wotsLeafFn.code[k]? = some (.instr i : Directive) → L.instrSize k = (wotsLeafFn.codeBytes.getD k []).length
  -- new
  theorem wotsLeaf_noLayout : ¬ ∃ L : Kraken.Layout wotsLeafFn.code, ∀ k i, wotsLeafFn.code[k]? = some (.instr i : Directive) → L.instrSize k = (wotsLeafFn.codeBytes.getD k []).length
  ```
- `Programs.xmssVerify_noLayout` (KrakenRefinement/Programs/I2.lean)
  ```lean
  -- old
  theorem xmssVerify_noLayout : ¬ ∃ L : Layout, ∀ k i, xmssVerifyFn.code[k]? = some (.instr i : Directive) → L.instrSize k = (xmssVerifyFn.codeBytes.getD k []).length
  -- new
  theorem xmssVerify_noLayout : ¬ ∃ L : Kraken.Layout xmssVerifyFn.code, ∀ k i, xmssVerifyFn.code[k]? = some (.instr i : Directive) → L.instrSize k = (xmssVerifyFn.codeBytes.getD k []).length
  ```
- `Programs.ElfFn.codeConsistent` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem codeConsistent (hw : f.NoWrap) (hints : Nat → enc.Hint) : @CodeConsistent (f.host hw) enc hints
  -- new
  theorem codeConsistent (hw : f.WF) (hints : Nat → enc.Hint) : @CodeConsistent (f.host hw) enc hints
  ```
- `Programs.ElfFn.encodable` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem encodable (hw : f.NoWrap) (h : f.check = true) : @Encodable (f.host hw) enc (fun _ => {})
  -- new
  theorem encodable (hw : f.WF) (h : f.check = true) : @Encodable (f.host hw) enc (fun _ => {})
  ```
- `Programs.ElfFn.encode_eq_bytes` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem encode_eq_bytes (hw : f.NoWrap) (h : f.check = true) {k : Nat} {i : Instr} (hk : f.prog[k]? = some (.instr i : Directive)) : letI
  -- new
  theorem encode_eq_bytes (hw : f.WF) (h : f.check = true) {k : Nat} {i : Instr} (hk : f.prog[k]? = some (.instr i : Directive)) : letI
  ```
- `Programs.ElfFn.host` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  abbrev host (h : f.NoWrap) : Host
  -- new
  abbrev host (h : f.WF) : Host
  ```
- `Programs.ElfFn.host_prog` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem host_prog (hw : f.NoWrap) : (letI
  -- new
  theorem host_prog (hw : f.WF) : (letI
  ```
- `Programs.ElfFn.layout` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  abbrev layout : Layout
  -- new
  abbrev layout : Kraken.Layout f.toImage.prog
  ```
- `Programs.Image.check_host` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem check_host (hw : f.NoWrap) (h : f.check = true) : letI
  -- new
  theorem check_host (hw : f.WF) (h : f.check = true) : letI
  ```
- `Programs.Image.codeConsistent` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem codeConsistent (hw : f.NoWrap) (hints : Nat → enc.Hint) : @CodeConsistent (f.host hw) enc hints
  -- new
  theorem codeConsistent (hw : f.WF) (hints : Nat → enc.Hint) : @CodeConsistent (f.host hw) enc hints
  ```
- `Programs.Image.encodable` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem encodable (hw : f.NoWrap) (h : f.check = true) : @Encodable (f.host hw) enc (fun _ => {})
  -- new
  theorem encodable (hw : f.WF) (h : f.check = true) : @Encodable (f.host hw) enc (fun _ => {})
  ```
- `Programs.Image.encode_eq_bytes` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem encode_eq_bytes (hw : f.NoWrap) (h : f.check = true) {k : Nat} {i : Instr} (hk : f.prog[k]? = some (.instr i : Directive)) : letI
  -- new
  theorem encode_eq_bytes (hw : f.WF) (h : f.check = true) {k : Nat} {i : Instr} (hk : f.prog[k]? = some (.instr i : Directive)) : letI
  ```
- `Programs.Image.host` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  @[instance_reducible] def host (h : f.NoWrap) : Host where
  -- new
  @[instance_reducible] def host (h : f.WF) : Host where
  ```
- `Programs.Image.host_addrOf` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem host_addrOf (h : f.NoWrap) (k : Nat) : (letI
  -- new
  theorem host_addrOf (h : f.WF) (k : Nat) : (letI
  ```
- `Programs.Image.host_labels` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  theorem host_labels (hw : f.NoWrap) : (letI
  -- new
  theorem host_labels (hw : f.WF) : (letI
  ```
- `Programs.Image.layout` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  @[instance_reducible] def layout : Layout where
  -- new
  @[instance_reducible] def layout : Kraken.Layout f.prog where
  ```
- `Sim.Witness.pilotLayout` (KrakenRefinement/Sim/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def pilotLayout : Layout where
  -- new
  @[instance_reducible] def pilotLayout : Kraken.Layout pilotProg where
  ```
- `Witness.leafLayout` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def leafLayout : Layout where
  -- new
  @[instance_reducible] def leafLayout (p : Program) : Layout p where
  ```
- `Witness.leaf_apply` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem leaf_apply : leafLayout.apply leafProg = leafExe
  -- new
  theorem leaf_apply : (leafLayout leafProg).apply leafProg = leafExe
  ```
- `Witness.rz_apply` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem rz_apply (D : Int64) : leafLayout.apply (rzProg D) = rzExe D
  -- new
  theorem rz_apply (D : Int64) : (leafLayout (rzProg D)).apply (rzProg D) = rzExe D
  ```

### C. `Executable.eval` steps one directive at a time; `straightline` is gone

`eval` steps one directive per call and takes plain `Labels` (§3). `evalT_ok`/`evalT_error` drop `AddrDeterminesOffset` (stronger). The `_none_` forms mean `eval` with its default labels, since upstream has no `none` path. `Glue.step_eq_*` spell out the instance `Host.exe.labels Host.gotSlot`, which is definitionally the old `inferInstance`.

- `Exec.Step1Leaf.post` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem Step1Leaf.post [Layout] [labels : Labels] {e : Executable} {s t : MachineState} {Q : MachineState → Prop} (h : step1 e s Q) (ht : Step1Leaf e labels s t) : Q t
  -- new
  theorem Step1Leaf.post {e : Executable} {gotSlot : Label → Option Int64} {s t : MachineState} {Q : MachineState → Prop} (h : step1 e gotSlot s Q) (ht : Step1Leaf e (e.labels gotSlot) s t) : Q t
  ```
- `Exec.Steps.eventually` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem Steps.eventually [Layout] [labels : Labels] {e : Executable} {post : MachineState → Prop} {s s' : MachineState} (h : Steps (fun a b => ¬ post a ∧ Step1Leaf e labels a b) s s') (hs : Eventually (step1 e) post s) : Eventually (step1 e) post s'
  -- new
  theorem Steps.eventually {e : Executable} {gotSlot : Label → Option Int64} {post : MachineState → Prop} {s s' : MachineState} (h : Steps (fun a b => ¬ post a ∧ Step1Leaf e (e.labels gotSlot) a b) s s') (hs : Eventually (step1 e gotSlot) post s) : Eventually (step1 e gotSlot) post s'
  ```
- `Exec.Steps.inv` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem Steps.inv [Layout] [labels : Labels] {e : Executable} {Inv : MachineState → Prop} (hinv : ∀ t, Inv t → step1 e t Inv) {s s' : MachineState} (h : Steps (Step1Leaf e labels) s s') (hs : Inv s) : Inv s'
  -- new
  theorem Steps.inv {e : Executable} {gotSlot : Label → Option Int64} {Inv : MachineState → Prop} (hinv : ∀ t, Inv t → step1 e gotSlot t Inv) {s s' : MachineState} (h : Steps (Step1Leaf e (e.labels gotSlot)) s s') (hs : Inv s) : Inv s'
  ```
- `Exec.evalT_error` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem evalT_error (hado : AddrDeterminesOffset e) (labels : Labels) : ∀ (fuel : Nat) (s : MachineState) (msg : String), evalT fuel e s until_ (some labels) = .error msg → msg ≠ outOfFuel → ∃ t, Steps (Step1Leaf e labels) s t ∧ Fails (e.step t .done labels)
  -- new
  theorem evalT_error (labels : Labels) : ∀ (fuel : Nat) (s : MachineState) (msg : String), evalT fuel e s until_ labels = .error msg → msg ≠ outOfFuel → ∃ t, Steps (Step1Leaf e labels) s t ∧ Fails (e.step t .done labels)
  ```
- `Exec.evalT_error_host` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem evalT_error_host {fuel : Nat} {s : MachineState} {msg : String} (h : evalT fuel Host.exe s until_ (some inferInstance) = .error msg) (hne : msg ≠ outOfFuel) : ∃ t, Steps (Step1Leaf Host.exe inferInstance) s t ∧ ∀ Q, ¬ step1 Host.exe t Q
  -- new
  theorem evalT_error_host {fuel : Nat} {s : MachineState} {msg : String} (h : evalT fuel Host.exe s until_ inferInstance = .error msg) (hne : msg ≠ outOfFuel) : ∃ t, Steps (Step1Leaf Host.exe inferInstance) s t ∧ ∀ Q, ¬ step1 Host.exe Host.gotSlot t Q
  ```
- `Exec.evalT_eventually` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem evalT_eventually {post : MachineState → Prop} {fuel : Nat} {s s' : MachineState} (h : evalT fuel Host.exe s until_ (some inferInstance) = .ok s') (hs : Eventually (step1 Host.exe) post s) : (∃ t, post t ∧ Steps (Step1Leaf Host.exe inferInstance) s t ∧ Steps (Step1Leaf Host.exe inferInstance) t s') ∨ Eventually (step1 Host.exe) post s'
  -- new
  theorem evalT_eventually {post : MachineState → Prop} {fuel : Nat} {s s' : MachineState} (h : evalT fuel Host.exe s until_ inferInstance = .ok s') (hs : Eventually (step1 Host.exe Host.gotSlot) post s) : (∃ t, post t ∧ Steps (Step1Leaf Host.exe inferInstance) s t ∧ Steps (Step1Leaf Host.exe inferInstance) t s') ∨ Eventually (step1 Host.exe Host.gotSlot) post s'
  ```
- `Exec.evalT_inv` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem evalT_inv {Inv : MachineState → Prop} (hinv : ∀ t, Inv t → step1 Host.exe t Inv) {fuel : Nat} {s s' : MachineState} (h : evalT fuel Host.exe s until_ (some inferInstance) = .ok s') (hs : Inv s) : Inv s'
  -- new
  theorem evalT_inv {Inv : MachineState → Prop} (hinv : ∀ t, Inv t → step1 Host.exe Host.gotSlot t Inv) {fuel : Nat} {s s' : MachineState} (h : evalT fuel Host.exe s until_ inferInstance = .ok s') (hs : Inv s) : Inv s'
  ```
- `Exec.evalT_none_error_host` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem evalT_none_error_host (hg : Host.gotSlot = panicSlots) {fuel : Nat} {s : MachineState} {msg : String} (h : evalT (fuel + 1) Host.exe s until_ none = .error msg) (hne : msg ≠ outOfFuel) (hgot : msg ≠ "No GOT slot address mapping supplied") : ∃ t, Steps (Step1Leaf Host.exe inferInstance) s t ∧ ∀ Q, ¬ step1 Host.exe t Q
  -- new
  theorem evalT_none_error_host (hg : Host.gotSlot = fun _ => none) {fuel : Nat} {s : MachineState} {msg : String} (h : evalT fuel Host.exe s until_ Host.exe.labels = .error msg) (hne : msg ≠ outOfFuel) : ∃ t, Steps (Step1Leaf Host.exe inferInstance) s t ∧ ∀ Q, ¬ step1 Host.exe Host.gotSlot t Q
  ```
- `Exec.evalT_none_ok_host` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem evalT_none_ok_host (hg : Host.gotSlot = panicSlots) {fuel : Nat} {s s' : MachineState} (h : evalT (fuel + 1) Host.exe s until_ none = .ok s') : Steps (Step1Leaf Host.exe inferInstance) s s' ∧ until_ s' = true
  -- new
  theorem evalT_none_ok_host (hg : Host.gotSlot = fun _ => none) {fuel : Nat} {s s' : MachineState} (h : evalT fuel Host.exe s until_ Host.exe.labels = .ok s') : Steps (Step1Leaf Host.exe inferInstance) s s' ∧ until_ s' = true
  ```
- `Exec.evalT_ok` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem evalT_ok (hado : AddrDeterminesOffset e) (labels : Labels) : ∀ (fuel : Nat) (s s' : MachineState), evalT fuel e s until_ (some labels) = .ok s' → Steps (Step1Leaf e labels) s s' ∧ until_ s' = true
  -- new
  theorem evalT_ok (labels : Labels) : ∀ (fuel : Nat) (s s' : MachineState), evalT fuel e s until_ labels = .ok s' → Steps (Step1Leaf e labels) s s' ∧ until_ s' = true
  ```
- `Exec.evalT_ok_host` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem evalT_ok_host {fuel : Nat} {s s' : MachineState} (h : evalT fuel Host.exe s until_ (some inferInstance) = .ok s') : Steps (Step1Leaf Host.exe inferInstance) s s' ∧ until_ s' = true
  -- new
  theorem evalT_ok_host {fuel : Nat} {s s' : MachineState} (h : evalT fuel Host.exe s until_ inferInstance = .ok s') : Steps (Step1Leaf Host.exe inferInstance) s s' ∧ until_ s' = true
  ```
- `Exec.host_labels_eq` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem host_labels_eq (hg : Host.gotSlot = panicSlots) : (inferInstance : Labels) = Host.exe.labels panicSlots
  -- new
  theorem host_labels_eq (hg : Host.gotSlot = fun _ => none) : (inferInstance : Labels) = Host.exe.labels
  ```
- `Exec.evalT` (KrakenRefinement/Exec/Mirror.lean)
  ```lean
  -- old
  def evalT : Nat → (e : Executable) → (s : MachineState) → (until_ : MachineState → Bool) → (labels : Option Labels) → Except String MachineState | 0, _, _, _, _ => .error outOfFuel | fuel + 1, e, s, until_, labels => match labels with | some labels' => if until_ s then .ok s else handleEffectsT (hashResolver s) (fun s => evalT fuel e s until_ labels) (Executable.straightline e s .done labels') | none => if e.program.any (fun d => match d.directive with | .instr i => i.hasSlot | .word _ e => e.hasSlot | _ => false) then .error "No GOT slot address mapping supplied" else evalT fuel e s until_ (some (e.labels panicSlots))
  -- new
  def evalT : Nat → (e : Executable) → (s : MachineState) → (until_ : MachineState → Bool) → (labels : Labels) → Except String MachineState | 0, _, _, _, _ => .error outOfFuel | fuel + 1, e, s, until_, labels => if until_ s then .ok s else handleEffectsT (hashResolver s) (fun s => evalT fuel e s until_ labels) (Executable.step e s .done labels)
  ```
- `Exec.Witness.d_apply` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  theorem d_apply : dLayout.apply [.byteArray ⟨#[0x90]⟩] = dExe
  -- new
  theorem d_apply : dLayout.apply dProg = dExe
  ```
- `Exec.Witness.d_error` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  theorem d_error : ∃ msg, evalT 1 dExe s0 (fun _ => false) (some (dExe.labels panicSlots)) = .error msg ∧ msg ≠ outOfFuel
  -- new
  theorem d_error : ∃ msg, evalT 1 dExe s0 (fun _ => false) dExe.labels = .error msg ∧ msg ≠ outOfFuel
  ```
- `Exec.Witness.f_eval` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  theorem f_eval : evalT 2 fExe f0 (fun s => s.data.regs.rax == 41) (some (fExe.labels panicSlots)) = .ok f1
  -- new
  theorem f_eval : evalT 2 fExe f0 (fun s => s.data.regs.rax == 41) fExe.labels = .ok f1
  ```
- `Exec.Witness.w_eval` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  theorem w_eval : evalT 2 wExe s0 (fun s => s.pc == 0x40100c) (some wLabels) = .ok s1
  -- new
  theorem w_eval : evalT 3 wExe s0 (fun s => s.pc == 0x40100c) wLabels = .ok s1
  ```
- `Glue.step_eq_directive` (KrakenRefinement/Glue/Fetch.lean)
  ```lean
  -- old
  theorem step_eq_directive {k : Nat} {c : Kraken.Sized Directive} (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) (s : MachineState) (hpc : s.pc = Host.addrOf k) (ret : MachineState → Effects) : Host.exe.step s ret inferInstance = c.directive.interp s.data ⟨s.pc, s.pc + .ofNat c.size⟩ (fun d => ret ⟨d, s.pc + .ofNat c.size⟩) (fun pc d => ret ⟨d, pc⟩)
  -- new
  theorem step_eq_directive {k : Nat} {c : Kraken.Sized Directive} (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) (s : MachineState) (hpc : s.pc = Host.addrOf k) (ret : MachineState → Effects) : Host.exe.step s ret (Host.exe.labels Host.gotSlot) = c.directive.interp s.data ⟨s.pc, s.pc + .ofNat c.size⟩ (fun d => ret ⟨d, s.pc + .ofNat c.size⟩) (fun pc d => ret ⟨d, pc⟩)
  ```
- `Glue.step_eq_ret_of_forall_size_eq_zero` (KrakenRefinement/Glue/Fetch.lean)
  ```lean
  -- old
  theorem step_eq_ret_of_forall_size_eq_zero (s : MachineState) (ret : MachineState → Effects) (h : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0) : Host.exe.step s ret inferInstance = ret s
  -- new
  theorem step_eq_ret_of_forall_size_eq_zero (s : MachineState) (ret : MachineState → Effects) (h : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0) : Host.exe.step s ret (Host.exe.labels Host.gotSlot) = ret s
  ```

### D. Kraken renamed `cpop_`/`cpopNatRec_` to the core `cpop`/`cpopNatRec`

Kraken dropped its private copies of `BitVec.cpop`; the statements name the core functions, which compute the same value.

- `Sim.cpop8_eq_bitCount` (KrakenRefinement/Sim/Bridge/Flags.lean)
  ```lean
  -- old
  theorem cpop8_eq_bitCount (x : BitVec 8) : BitVec.cpopNatRec_ x 8 0 = bitCount x.toNat
  -- new
  theorem cpop8_eq_bitCount (x : BitVec 8) : BitVec.cpopNatRec x 8 0 = bitCount x.toNat
  ```
- `Sim.pf_eq` (KrakenRefinement/Sim/Bridge/Flags.lean)
  ```lean
  -- old
  theorem pf_eq (v : BitVec 64) : ((v.take 8).cpop_ % 2 == BitVec.zero _) = (bitCount (v.toNat % 256) % 2 == 0)
  -- new
  theorem pf_eq (v : BitVec 64) : ((v.take 8).cpop % 2 == BitVec.zero _) = (bitCount (v.toNat % 256) % 2 == 0)
  ```
- `Sim.pf32_eq'` (KrakenRefinement/Sim/Lib/AluRR32.lean)
  ```lean
  -- old
  theorem pf32_eq' (v : BitVec 32) : ((v.take 8).cpop_ % 2 == BitVec.zero _) = (bitCount (v.toNat % 256) % 2 == 0)
  -- new
  theorem pf32_eq' (v : BitVec 32) : ((v.take 8).cpop % 2 == BitVec.zero _) = (bitCount (v.toNat % 256) % 2 == 0)
  ```

### E. `step1` takes the GOT-slot map

`bothMentioned` takes the `gotSlot` map that `step1` now takes, in place of the `[Layout] [Labels]` instances.

- `Smoke.bothMentioned` (KrakenRefinement/Smoke.lean)
  ```lean
  -- old
  def bothMentioned [Layout] [Labels] (e : Executable) (post : MachineState → Prop) (s : MachineState) : Prop
  -- new
  def bothMentioned (e : Executable) (gotSlot : Label → Option Int64) (post : MachineState → Prop) (s : MachineState) : Prop
  ```

## Appendix 2: statements changed only by the mechanical rules

These differ from the old text only by: `step1 Host.exe` → `step1 Host.exe Host.gotSlot`; `ConstExpr.interp` → `ConstExpr.interp!`; `Labels.label l`/`label l` → `label! l`; `<x>_noWrap` → `<x>_wf` in an argument. §1 says why each rule keeps the meaning.

- `Check.step1_eq_all` (KrakenRefinement/Check/Step.lean)
  ```lean
  -- old
  theorem step1_eq_all [Host] (s : MachineState) (P : MachineState → Prop) : step1 Host.exe s P = (Executable.step Host.exe s .done inferInstance).All P
  -- new
  theorem step1_eq_all [Host] (s : MachineState) (P : MachineState → Prop) : step1 Host.exe Host.gotSlot s P = (Executable.step Host.exe s .done inferInstance).All P
  ```
- `Exec.fuzzStep_unique` (KrakenRefinement/Exec/Determinism.lean)
  ```lean
  -- old
  theorem fuzzStep_unique {k : Nat} {c : Kraken.Sized Directive} (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) (d : MachineData) (h : UInt64) {d' : MachineData} (he : evalEffectsT h false (c.directive.interp d ⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩ (fun s => .done ⟨s, (⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩ : Std.Rco Int64).upper⟩) (fun _ _ => .unimplemented "jump")) = some (d', false)) (Q : MachineState → Prop) : step1 Host.exe ⟨d, Host.addrOf k⟩ Q ↔ Q ⟨d', Host.addrOf k + .ofNat c.size⟩
  -- new
  theorem fuzzStep_unique {k : Nat} {c : Kraken.Sized Directive} (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) (d : MachineData) (h : UInt64) {d' : MachineData} (he : evalEffectsT h false (c.directive.interp d ⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩ (fun s => .done ⟨s, (⟨Host.addrOf k, Host.addrOf k + .ofNat c.size⟩ : Std.Rco Int64).upper⟩) (fun _ _ => .unimplemented "jump")) = some (d', false)) (Q : MachineState → Prop) : step1 Host.exe Host.gotSlot ⟨d, Host.addrOf k⟩ Q ↔ Q ⟨d', Host.addrOf k + .ofNat c.size⟩
  ```
- `Exec.reach_iff` (KrakenRefinement/Exec/Eval.lean)
  ```lean
  -- old
  theorem reach_iff (t s' : MachineState) : Reach t s' ↔ step1 Host.exe t (fun _ => True) ∧ Step1Leaf Host.exe inferInstance t s'
  -- new
  theorem reach_iff (t s' : MachineState) : Reach t s' ↔ step1 Host.exe Host.gotSlot t (fun _ => True) ∧ Step1Leaf Host.exe inferInstance t s'
  ```
- `Exec.Witness.d_fails` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  theorem d_fails : ∃ t, Steps (Step1Leaf Host.exe inferInstance) s0 t ∧ ∀ Q, ¬ step1 Host.exe t Q
  -- new
  theorem d_fails : ∃ t, Steps (Step1Leaf Host.exe inferInstance) s0 t ∧ ∀ Q, ¬ step1 Host.exe Host.gotSlot t Q
  ```
- `Exec.Witness.f_step` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  theorem f_step (Q : MachineState → Prop) : step1 Host.exe ⟨{}, Host.addrOf 1⟩ Q ↔ Q ⟨({} : MachineData).setReg (.low .rax .W64) 41, Host.addrOf 1 + .ofNat fSz⟩
  -- new
  theorem f_step (Q : MachineState → Prop) : step1 Host.exe Host.gotSlot ⟨{}, Host.addrOf 1⟩ Q ↔ Q ⟨({} : MachineData).setReg (.low .rax .W64) 41, Host.addrOf 1 + .ofNat fSz⟩
  ```
- `Exec.Witness.u_step` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  theorem u_step (Q : MachineState → Prop) : step1 Host.exe s0 Q ↔ Q ⟨({} : MachineData).setReg (.low .rax .W64) 41, 0x401000 + .ofNat 4⟩
  -- new
  theorem u_step (Q : MachineState → Prop) : step1 Host.exe Host.gotSlot s0 Q ↔ Q ⟨({} : MachineData).setReg (.low .rax .W64) 41, 0x401000 + .ofNat 4⟩
  ```
- `headline_990_ret_of_ext` (KrakenRefinement/Ext/Lift/Headline.lean)
  ```lean
  -- old
  theorem headline_990_ret_of_ext [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_xmss3a20 Host.prog) (he : Encodable Enc.enc hints) (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  -- new
  theorem headline_990_ret_of_ext [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_xmss3a20 Host.prog) (he : Encodable Enc.enc hints) (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe Host.gotSlot) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  ```
- `headline_ext_retX` (KrakenRefinement/Ext/Lift/Headline.lean)
  ```lean
  -- old
  theorem headline_ext_retX [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_ext Host.prog) (he : Encodable Enc.enc hints) (hst : StackDisciplineX Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  -- new
  theorem headline_ext_retX [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_ext Host.prog) (he : Encodable Enc.enc hints) (hst : StackDisciplineX Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe Host.gotSlot) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  ```
- `headline_ret_of_ext` (KrakenRefinement/Ext/Lift/Headline.lean)
  ```lean
  -- old
  theorem headline_ret_of_ext [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_xmss Host.prog) (he : Encodable Enc.enc hints) (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  -- new
  theorem headline_ret_of_ext [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_xmss Host.prog) (he : Encodable Enc.enc hints) (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe Host.gotSlot) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  ```
- `Ext.Lift.eventually_step1C_of_step1X` (KrakenRefinement/Ext/Lift/Step1.lean)
  ```lean
  -- old
  theorem eventually_step1C_of_step1X (hc : CodeFits) (hp : StackDisciplineX Host.prog) {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {s : MachineState} (hm : DomMargin s.data.dmem) (hnear : StackNear s.data) (hev : Eventually (step1 Host.exe) post s) : Eventually step1C post s
  -- new
  theorem eventually_step1C_of_step1X (hc : CodeFits) (hp : StackDisciplineX Host.prog) {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {s : MachineState} (hm : DomMargin s.data.dmem) (hnear : StackNear s.data) (hev : Eventually (step1 Host.exe Host.gotSlot) post s) : Eventually step1C post s
  ```
- `Ext.Lift.lift_stepX` (KrakenRefinement/Ext/Lift/Step1.lean)
  ```lean
  -- old
  theorem lift_stepX (hc : CodeFits) (hp : StackDisciplineX Host.prog) {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {m₀ : DataMem} (hm : DomMargin m₀) : ∀ s Q, LiftInvX post m₀ s → ¬ post s → step1 Host.exe s Q → step1 Host.exe s (fun s' => LiftInvX post m₀ s' ∧ CanonSucc s')
  -- new
  theorem lift_stepX (hc : CodeFits) (hp : StackDisciplineX Host.prog) {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {m₀ : DataMem} (hm : DomMargin m₀) : ∀ s Q, LiftInvX post m₀ s → ¬ post s → step1 Host.exe Host.gotSlot s Q → step1 Host.exe Host.gotSlot s (fun s' => LiftInvX post m₀ s' ∧ CanonSucc s')
  ```
- `Ext.joint_run` (KrakenRefinement/Ext/RepJointWitness.lean)
  ```lean
  -- old
  theorem joint_run : Eventually (step1 Host.exe) jointPost startJoint
  -- new
  theorem joint_run : Eventually (step1 Host.exe Host.gotSlot) jointPost startJoint
  ```
- `Ext.mulRet_run` (KrakenRefinement/Ext/RepJointWitness.lean)
  ```lean
  -- old
  theorem mulRet_run : Eventually (step1 Host.exe) mulRetPost startMulRet
  -- new
  theorem mulRet_run : Eventually (step1 Host.exe Host.gotSlot) mulRetPost startMulRet
  ```
- `step1_eq_directive` (KrakenRefinement/Glue/Reduction.lean)
  ```lean
  -- old
  theorem step1_eq_directive {k : Nat} {c : Kraken.Sized Directive} (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) {s : MachineState} (hpc : s.pc = Host.addrOf k) (P : MachineState → Prop) : step1 Host.exe s P = (c.directive.interp s.data ⟨s.pc, s.pc + .ofNat c.size⟩ (fun d => .done ⟨d, s.pc + .ofNat c.size⟩) (fun pc d => .done ⟨d, pc⟩)).All P
  -- new
  theorem step1_eq_directive {k : Nat} {c : Kraken.Sized Directive} (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) {s : MachineState} (hpc : s.pc = Host.addrOf k) (P : MachineState → Prop) : step1 Host.exe Host.gotSlot s P = (c.directive.interp s.data ⟨s.pc, s.pc + .ofNat c.size⟩ (fun d => .done ⟨d, s.pc + .ofNat c.size⟩) (fun pc d => .done ⟨d, pc⟩)).All P
  ```
- `step1_eq_instrEffect` (KrakenRefinement/Glue/Reduction.lean)
  ```lean
  -- old
  theorem step1_eq_instrEffect {k : Nat} {i : Instr} (hk : Host.prog[k]? = some (.instr i : Directive)) {s : MachineState} (hpc : s.pc = Host.addrOf k) (P : MachineState → Prop) : step1 Host.exe s P = (instrEffect k i s.data).All P
  -- new
  theorem step1_eq_instrEffect {k : Nat} {i : Instr} (hk : Host.prog[k]? = some (.instr i : Directive)) {s : MachineState} (hpc : s.pc = Host.addrOf k) (P : MachineState → Prop) : step1 Host.exe Host.gotSlot s P = (instrEffect k i s.data).All P
  ```
- `step1_eq_of_forall_size_eq_zero` (KrakenRefinement/Glue/Reduction.lean)
  ```lean
  -- old
  theorem step1_eq_of_forall_size_eq_zero {s : MachineState} (h : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0) (P : MachineState → Prop) : step1 Host.exe s P = P s
  -- new
  theorem step1_eq_of_forall_size_eq_zero {s : MachineState} (h : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0) (P : MachineState → Prop) : step1 Host.exe Host.gotSlot s P = P s
  ```
- `Witness.leaf_eventually_step1` (KrakenRefinement/Headline/Lift.lean)
  ```lean
  -- old
  theorem leaf_eventually_step1 : Eventually (step1 Host.exe) leafPost ⟨d0, 0x401000⟩
  -- new
  theorem leaf_eventually_step1 : Eventually (step1 Host.exe Host.gotSlot) leafPost ⟨d0, 0x401000⟩
  ```
- `Witness.leaf_hinv` (KrakenRefinement/Headline/Lift.lean)
  ```lean
  -- old
  theorem leaf_hinv : ∀ s Q, leafInv s → ¬ leafPost s → step1 Host.exe s Q → step1 Host.exe s (fun s' => leafInv s' ∧ CanonSucc s')
  -- new
  theorem leaf_hinv : ∀ s Q, leafInv s → ¬ leafPost s → step1 Host.exe Host.gotSlot s Q → step1 Host.exe Host.gotSlot s (fun s' => leafInv s' ∧ CanonSucc s')
  ```
- `Witness.step1_pop` (KrakenRefinement/Headline/Lift.lean)
  ```lean
  -- old
  theorem step1_pop : step1 Host.exe ⟨d1, 0x401001⟩ (· = ⟨d2, 0x401002⟩)
  -- new
  theorem step1_pop : step1 Host.exe Host.gotSlot ⟨d1, 0x401001⟩ (· = ⟨d2, 0x401002⟩)
  ```
- `Witness.step1_push` (KrakenRefinement/Headline/Lift.lean)
  ```lean
  -- old
  theorem step1_push : step1 Host.exe ⟨d0, 0x401000⟩ (· = ⟨d1, 0x401001⟩)
  -- new
  theorem step1_push : step1 Host.exe Host.gotSlot ⟨d0, 0x401000⟩ (· = ⟨d1, 0x401001⟩)
  ```
- `Witness.step1_ret` (KrakenRefinement/Headline/Lift.lean)
  ```lean
  -- old
  theorem step1_ret : step1 Host.exe ⟨d2, 0x401002⟩ leafPost
  -- new
  theorem step1_ret : step1 Host.exe Host.gotSlot ⟨d2, 0x401002⟩ leafPost
  ```
- `Witness.lift_needs_canonPost` (KrakenRefinement/Headline/Step1.lean)
  ```lean
  -- old
  theorem lift_needs_canonPost : StackDiscipline Host.prog ∧ DomMargin dR.dmem ∧ StackNear dR ∧ Eventually (step1 Host.exe) postR ⟨dR, 0x401002⟩ ∧ ¬ Eventually step1C postR ⟨dR, 0x401002⟩
  -- new
  theorem lift_needs_canonPost : StackDiscipline Host.prog ∧ DomMargin dR.dmem ∧ StackNear dR ∧ Eventually (step1 Host.exe Host.gotSlot) postR ⟨dR, 0x401002⟩ ∧ ¬ Eventually step1C postR ⟨dR, 0x401002⟩
  ```
- `Witness.lift_needs_margin` (KrakenRefinement/Headline/Step1.lean)
  ```lean
  -- old
  theorem lift_needs_margin : StackDiscipline Host.prog ∧ (∀ s', postM s' → CanonSucc s') ∧ StackNear dM ∧ ¬ DomMargin dM.dmem ∧ Eventually (step1 Host.exe) postM ⟨dM, 0x401000⟩ ∧ ¬ Eventually step1C postM ⟨dM, 0x401000⟩
  -- new
  theorem lift_needs_margin : StackDiscipline Host.prog ∧ (∀ s', postM s' → CanonSucc s') ∧ StackNear dM ∧ ¬ DomMargin dM.dmem ∧ Eventually (step1 Host.exe Host.gotSlot) postM ⟨dM, 0x401000⟩ ∧ ¬ Eventually step1C postM ⟨dM, 0x401000⟩
  ```
- `headline_ret` (KrakenRefinement/Headline/Step1.lean)
  ```lean
  -- old
  theorem headline_ret [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_xmss Host.prog) (he : Encodable Enc.enc hints) (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  -- new
  theorem headline_ret [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_xmss Host.prog) (he : Encodable Enc.enc hints) (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe Host.gotSlot) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  ```
- `headline_990_ret` (KrakenRefinement/Headline990/Step1.lean)
  ```lean
  -- old
  theorem headline_990_ret [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_xmss3a20 Host.prog) (he : Encodable Enc.enc hints) (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  -- new
  theorem headline_990_ret [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState} {r : Int64} {Q : MachineData → Prop} (hp : ProgIn S_xmss3a20 Host.prog) (he : Encodable Enc.enc hints) (hst : StackDiscipline Host.prog) (hm : DomMargin s.data.dmem) (hrsp : rspOf s.data ∈ s.data.dmem) (hr : Canonical r.toBitVec) (hR : R Enc.enc hints s σ) (hev : Eventually (step1 Host.exe Host.gotSlot) (fun st => st.pc = r ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q st.data) s) : ∃ n σ' s', runN n σ = some σ' ∧ (s'.pc = r ∧ rspOf s'.data = rspOf s.data + 8#64 ∧ Q s'.data) ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  ```
- `Lift.KindPost` (KrakenRefinement/Lift/Kinds.lean)
  ```lean
  -- old
  def KindPost (k : Nat) (d : MachineData) : RspKind → MachineState → Prop | .keep, s' => s'.pc = fallOf k ∧ Keep d s'.data | .branch l, s' => (s'.pc = fallOf k ∨ s'.pc = Labels.label l) ∧ Keep d s'.data | .jmp l, s' => s'.pc = Labels.label l ∧ Keep d s'.data | .push, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem | .pop, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8 | .call, s' => DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem | .ret, s' => DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8 | .subRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - n.toBitVec | .addRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d + n.toBitVec | .access j, s' => s'.pc = fallOf k ∧ Keep d s'.data ∧ rspOf d + j.toBitVec ∈ d.dmem | .other, _ => True
  -- new
  def KindPost (k : Nat) (d : MachineData) : RspKind → MachineState → Prop | .keep, s' => s'.pc = fallOf k ∧ Keep d s'.data | .branch l, s' => (s'.pc = fallOf k ∨ s'.pc = label! l) ∧ Keep d s'.data | .jmp l, s' => s'.pc = label! l ∧ Keep d s'.data | .push, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem | .pop, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8 | .call, s' => DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem | .ret, s' => DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8 | .subRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - n.toBitVec | .addRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d + n.toBitVec | .access j, s' => s'.pc = fallOf k ∧ Keep d s'.data ∧ rspOf d + j.toBitVec ∈ d.dmem | .other, _ => True
  ```
- `Lift.eventually_inv` (KrakenRefinement/Lift/Step1.lean)
  ```lean
  -- old
  theorem eventually_inv {post : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) post s) (hn : ¬ post s) : ∃ mid, step1 Host.exe s mid ∧ ∀ x, mid x → Eventually (step1 Host.exe) post x
  -- new
  theorem eventually_inv {post : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe Host.gotSlot) post s) (hn : ¬ post s) : ∃ mid, step1 Host.exe Host.gotSlot s mid ∧ ∀ x, mid x → Eventually (step1 Host.exe Host.gotSlot) post x
  ```
- `Lift.eventually_step1C_of_step1` (KrakenRefinement/Lift/Step1.lean)
  ```lean
  -- old
  theorem eventually_step1C_of_step1 (hc : CodeFits) (hp : StackDiscipline Host.prog) {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {s : MachineState} (hm : DomMargin s.data.dmem) (hnear : StackNear s.data) (hev : Eventually (step1 Host.exe) post s) : Eventually step1C post s
  -- new
  theorem eventually_step1C_of_step1 (hc : CodeFits) (hp : StackDiscipline Host.prog) {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {s : MachineState} (hm : DomMargin s.data.dmem) (hnear : StackNear s.data) (hev : Eventually (step1 Host.exe Host.gotSlot) post s) : Eventually step1C post s
  ```
- `Lift.label_addr` (KrakenRefinement/Lift/Step1.lean)
  ```lean
  -- old
  theorem label_addr {l : Kraken.Label} (h : ∃ j : Nat, Host.prog[j]? = some (.label l : Directive)) : ∃ j : Nat, Host.prog[j]? = some (.label l : Directive) ∧ Labels.label l = Host.addrOf j
  -- new
  theorem label_addr {l : Kraken.Label} (h : ∃ j : Nat, Host.prog[j]? = some (.label l : Directive)) : ∃ j : Nat, Host.prog[j]? = some (.label l : Directive) ∧ label! l = Host.addrOf j
  ```
- `Lift.lift_step` (KrakenRefinement/Lift/Step1.lean)
  ```lean
  -- old
  theorem lift_step (hc : CodeFits) (hp : StackDiscipline Host.prog) {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {m₀ : DataMem} (hm : DomMargin m₀) : ∀ s Q, LiftInv post m₀ s → ¬ post s → step1 Host.exe s Q → step1 Host.exe s (fun s' => LiftInv post m₀ s' ∧ CanonSucc s')
  -- new
  theorem lift_step (hc : CodeFits) (hp : StackDiscipline Host.prog) {post : MachineState → Prop} (hpost : ∀ s, post s → CanonSucc s) {m₀ : DataMem} (hm : DomMargin m₀) : ∀ s Q, LiftInv post m₀ s → ¬ post s → step1 Host.exe Host.gotSlot s Q → step1 Host.exe Host.gotSlot s (fun s' => LiftInv post m₀ s' ∧ CanonSucc s')
  ```
- `Lift.pc_of_eventually` (KrakenRefinement/Lift/Step1.lean)
  ```lean
  -- old
  theorem pc_of_eventually {post : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) post s) (hn : ¬ post s) : ∃ k i, Host.prog[k]? = some (.instr i : Directive) ∧ s.pc = Host.addrOf k
  -- new
  theorem pc_of_eventually {post : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe Host.gotSlot) post s) (hn : ¬ post s) : ∃ k i, Host.prog[k]? = some (.instr i : Directive) ∧ s.pc = Host.addrOf k
  ```
- `Programs.wotsLeafDropped_encodable` (KrakenRefinement/Programs/I2.lean)
  ```lean
  -- old
  theorem wotsLeafDropped_encodable : @Encodable (wotsLeafDroppedFn.host wotsLeafDropped_noWrap) enc (fun _ => {})
  -- new
  theorem wotsLeafDropped_encodable : @Encodable (wotsLeafDroppedFn.host wotsLeafDropped_wf) enc (fun _ => {})
  ```
- `Programs.wotsLeaf_host_not_encodable` (KrakenRefinement/Programs/I2.lean)
  ```lean
  -- old
  theorem wotsLeaf_host_not_encodable (hints : Nat → enc.Hint) : ¬ @Encodable (wotsLeafFn.host wotsLeaf_noWrap) enc hints
  -- new
  theorem wotsLeaf_host_not_encodable (hints : Nat → enc.Hint) : ¬ @Encodable (wotsLeafFn.host wotsLeaf_wf) enc hints
  ```
- `Programs.xmssVerifyDropped_encodable` (KrakenRefinement/Programs/I2.lean)
  ```lean
  -- old
  theorem xmssVerifyDropped_encodable : @Encodable (xmssVerifyDroppedFn.host xmssVerifyDropped_noWrap) enc (fun _ => {})
  -- new
  theorem xmssVerifyDropped_encodable : @Encodable (xmssVerifyDroppedFn.host xmssVerifyDropped_wf) enc (fun _ => {})
  ```
- `Programs.xmssVerify_host_not_encodable` (KrakenRefinement/Programs/I2.lean)
  ```lean
  -- old
  theorem xmssVerify_host_not_encodable (hints : Nat → enc.Hint) : ¬ @Encodable (xmssVerifyFn.host xmssVerify_noWrap) enc hints
  -- new
  theorem xmssVerify_host_not_encodable (hints : Nat → enc.Hint) : ¬ @Encodable (xmssVerifyFn.host xmssVerify_wf) enc hints
  ```
- `Sim.krAddr_eq` (KrakenRefinement/Sim/Bridge/Mov.lean)
  ```lean
  -- old
  theorem krAddr_eq [Labels] (regs : Reg64s) (b : Reg64) (e : ConstExpr) (p : Std.Rco Int64) : krAddr regs b e p = regs.get64 b + (e.interp p).toBitVec
  -- new
  theorem krAddr_eq [Labels] (regs : Reg64s) (b : Reg64) (e : ConstExpr) (p : Std.Rco Int64) : krAddr regs b e p = regs.get64 b + (e.interp! p).toBitVec
  ```
- `Sim.memOperand` (KrakenRefinement/Sim/Bridge/Mov.lean)
  ```lean
  -- old
  theorem memOperand {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {op : UInt8} {r b : Reg64} {e : ConstExpr} {bs : List UInt8} (hs : MemShape L a [rexRB r b, op] r b e bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {base : BitVec 64} (hbase : gprGet? σ.regs b = some base) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ∧ _get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 3#2 ∧ ((Enc.regNum b % 8 ≠ 4 ∧ bs.length = 3 + n ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 3).setWidth 48) (rexRB r b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) 0#8 0#3).run σ = .ok (base + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ) ∨ (Enc.regNum b % 8 = 4 ∧ bs.length = 4 + n ∧ σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 4).setWidth 48) (rexRB r b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec 0#3).run σ = .ok (base + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ))
  -- new
  theorem memOperand {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {op : UInt8} {r b : Reg64} {e : ConstExpr} {bs : List UInt8} (hs : MemShape L a [rexRB r b, op] r b e bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {base : BitVec 64} (hbase : gprGet? σ.regs b = some base) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ∧ _get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 3#2 ∧ ((Enc.regNum b % 8 ≠ 4 ∧ bs.length = 3 + n ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 3).setWidth 48) (rexRB r b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) 0#8 0#3).run σ = .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ) ∨ (Enc.regNum b % 8 = 4 ∧ bs.length = 4 + n ∧ σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 4).setWidth 48) (rexRB r b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec 0#3).run σ = .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ))
  ```
- `Sim.krAddrIdx_eq` (KrakenRefinement/Sim/Bridge/MovIdx.lean)
  ```lean
  -- old
  theorem krAddrIdx_eq [Labels] (regs : Reg64s) (b x : Reg64) (s : Width) (e : ConstExpr) (p : Std.Rco Int64) : krAddrIdx regs b x s e p = regs.get64 b + (regs.get64 x <<< Enc.scaleBits s) + (e.interp p).toBitVec
  -- new
  theorem krAddrIdx_eq [Labels] (regs : Reg64s) (b x : Reg64) (s : Width) (e : ConstExpr) (p : Std.Rco Int64) : krAddrIdx regs b x s e p = regs.get64 b + (regs.get64 x <<< Enc.scaleBits s) + (e.interp! p).toBitVec
  ```
- `Sim.memOperandIdx` (KrakenRefinement/Sim/Bridge/MovIdx.lean)
  ```lean
  -- old
  theorem memOperandIdx {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {op : UInt8} {r b x : Reg64} {s : Width} {e : ConstExpr} {bs : List UInt8} (hs : MemShapeIdx L a [rexRXB r x b, op] r b x s e bs) (hx : x ≠ .rsp) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {base idx : BitVec 64} (hbase : gprGet? σ.regs b = some base) (hidx : gprGet? σ.regs x = some idx) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ bs.length = 4 + n ∧ σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some (Enc.modrm md (Enc.regNum r) 4).toBitVec ∧ σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some (sibIdx s x b).toBitVec ∧ _get_modr_m_mod (Enc.modrm md (Enc.regNum r) 4).toBitVec ≠ 3#2 ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 4).setWidth 48) (rexRXB r x b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) 4).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) 4).toBitVec) (sibIdx s x b).toBitVec 0#3).run σ = .ok (base + (idx <<< Enc.scaleBits s) + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ
  -- new
  theorem memOperandIdx {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {op : UInt8} {r b x : Reg64} {s : Width} {e : ConstExpr} {bs : List UInt8} (hs : MemShapeIdx L a [rexRXB r x b, op] r b x s e bs) (hx : x ≠ .rsp) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {base idx : BitVec 64} (hbase : gprGet? σ.regs b = some base) (hidx : gprGet? σ.regs x = some idx) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ bs.length = 4 + n ∧ σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some (Enc.modrm md (Enc.regNum r) 4).toBitVec ∧ σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some (sibIdx s x b).toBitVec ∧ _get_modr_m_mod (Enc.modrm md (Enc.regNum r) 4).toBitVec ≠ 3#2 ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 4).setWidth 48) (rexRXB r x b).toBitVec (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) 4).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) 4).toBitVec) (sibIdx s x b).toBitVec 0#3).run σ = .ok (base + (idx <<< Enc.scaleBits s) + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ
  ```
- `Sim.Addr32.dispE_toInt` (KrakenRefinement/Sim/Forms/Addr32/Enc.lean)
  ```lean
  -- old
  theorem dispE_toInt [Labels] (v : Int) (p : Std.Rco Int64) : ((dispE v).interp p).toInt = Enc.dispVal .W32 v
  -- new
  theorem dispE_toInt [Labels] (v : Int) (p : Std.Rco Int64) : ((dispE v).interp! p).toInt = Enc.dispVal .W32 v
  ```
- `Sim.Addr32.enc_ashape32` (KrakenRefinement/Sim/Forms/Addr32/Enc.lean)
  ```lean
  -- old
  theorem enc_ashape32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr} {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {X : Bool} (hm : Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ = some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [0x67] fun reg => (Enc.dispCands .W32 h.disp (Enc.regNum b % 8 != 5) e).map fun y => Enc.Piece.lit (Enc.modrm y.1 reg (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2))) (hop : Enc.encodeAt L a h i = (Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m => Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a) (he : Enc.encode L a n h i = some bs) : n = bs.length ∧ ∃ rx T, Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex = some rx ∧ (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧ AShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num b ix (dispE (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs
  -- new
  theorem enc_ashape32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr} {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {X : Bool} (hm : Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ = some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [0x67] fun reg => (Enc.dispCands .W32 h.disp (Enc.regNum b % 8 != 5) e).map fun y => Enc.Piece.lit (Enc.modrm y.1 reg (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2))) (hop : Enc.encodeAt L a h i = (Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m => Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a) (he : Enc.encode L a n h i = some bs) : n = bs.length ∧ ∃ rx T, Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex = some rx ∧ (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧ AShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num b ix (dispE (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs
  ```
- `Sim.Addr32.enc_ashape_ix32` (KrakenRefinement/Sim/Forms/Addr32/Enc.lean)
  ```lean
  -- old
  theorem enc_ashape_ix32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr} {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} (hop : Enc.encodeAt L a h i = (Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m => Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a) (he : Enc.encode L a n h i = some bs) : IxOk ix ∧ n = bs.length ∧ ∃ rx T, Enc.rex W (decide (8 ≤ rc.num)) (ixX ix) (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex = some rx ∧ (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧ AShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num b ix (dispE (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs
  -- new
  theorem enc_ashape_ix32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr} {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} (hop : Enc.encodeAt L a h i = (Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m => Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a) (he : Enc.encode L a n h i = some bs) : IxOk ix ∧ n = bs.length ∧ ∃ rx T, Enc.rex W (decide (8 ≤ rc.num)) (ixX ix) (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex = some rx ∧ (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧ AShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num b ix (dispE (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs
  ```
- `Sim.Addr32.krAddrIx32_eq` (KrakenRefinement/Sim/Forms/Addr32/Enc.lean)
  ```lean
  -- old
  theorem krAddrIx32_eq [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (p q : Std.Rco Int64) : krAddrIx32 regs b ix e p = ((krAddrIx regs b ix (dispE (e.interp p).toInt) q).setWidth 32).setWidth 64
  -- new
  theorem krAddrIx32_eq [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (p q : Std.Rco Int64) : krAddrIx32 regs b ix e p = ((krAddrIx regs b ix (dispE (e.interp! p).toInt) q).setWidth 32).setWidth 64
  ```
- `Sim.Addr32.krAddrIx_dispE` (KrakenRefinement/Sim/Forms/Addr32/Enc.lean)
  ```lean
  -- old
  theorem krAddrIx_dispE [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (p q : Std.Rco Int64) : (krAddrIx regs b ix (dispE (e.interp p).toInt) q).setWidth 32 = (krAddrIx regs b ix e p).setWidth 32
  -- new
  theorem krAddrIx_dispE [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) (p q : Std.Rco Int64) : (krAddrIx regs b ix (dispE (e.interp! p).toInt) q).setWidth 32 = (krAddrIx regs b ix e p).setWidth 32
  ```
- `Sim.AluImm.immK8_eq` (KrakenRefinement/Sim/Forms/AluImm/AluRI8.lean)
  ```lean
  -- old
  theorem immK8_eq [Host] {hints : Nat → Enc.enc.Hint} {k : Nat} {e : ConstExpr} {bs : List UInt8} (hlen : bs.length = Host.layout.instrSize k) : immK8 k e = BitVec.ofInt 8 (@ConstExpr.interp _ e ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt
  -- new
  theorem immK8_eq [Host] {hints : Nat → Enc.enc.Hint} {k : Nat} {e : ConstExpr} {bs : List UInt8} (hlen : bs.length = Host.layout.instrSize k) : immK8 k e = BitVec.ofInt 8 (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt
  ```
- `Sim.Control.jmpRel_instrEffect` (KrakenRefinement/Sim/Forms/Control/JmpRel.lean)
  ```lean
  -- old
  theorem jmpRel_instrEffect [Host] (k : Nat) (aw w : Width) (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) : (instrEffect k (.regular aw w (.jmp (.rel e))) dat).All P ↔ P ⟨dat, Int64.ofBitVec (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) + e.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec⟩
  -- new
  theorem jmpRel_instrEffect [Host] (k : Nat) (aw w : Width) (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) : (instrEffect k (.regular aw w (.jmp (.rel e))) dat).All P ↔ P ⟨dat, Int64.ofBitVec (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) + e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec⟩
  ```
- `Sim.jcc_instrEffect` (KrakenRefinement/Sim/Forms/Jcc.lean)
  ```lean
  -- old
  theorem jcc_instrEffect [Host] (k : Nat) (aw w : Width) (cc : CondCode) (l : String) (dat : MachineData) (P : MachineState → Prop) : (instrEffect k (.regular aw w (.jcc cc l)) dat).All P ↔ P ⟨dat, if cc.interp dat.status then Labels.label l else Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
  -- new
  theorem jcc_instrEffect [Host] (k : Nat) (aw w : Width) (cc : CondCode) (l : String) (dat : MachineData) (P : MachineState → Prop) : (instrEffect k (.regular aw w (.jcc cc l)) dat).All P ↔ P ⟨dat, if cc.interp dat.status then label! l else Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
  ```
- `Sim.NarrowMem.operand_bd` (KrakenRefinement/Sim/Forms/NarrowMem/Fields.lean)
  ```lean
  -- old
  theorem operand_bd {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat} {b : Reg64} {e : ConstExpr} {T bs : List UInt8} (hsh : AShape L a P rg b none e T bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hB : logbitp_bits 0 rx = decide (8 ≤ Enc.regNum b)) (hX : logbitp_bits 1 rx = false) {base : BitVec 64} (hbase : gprGet? σ.regs b = some base) : ∃ md s n sb, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg (rmB b none)).toBitVec ∧ ((s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg (rmB b none)).toBitVec false = false ∧ sb = 0#8) ∨ (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg (rmB b none)).toBitVec false = true ∧ σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb)) ∧ _get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec ≠ 3#2 ∧ (_get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec = 0#2 → _get_modr_m_r_m (Enc.modrm md rg (rmB b none)).toBitVec ≠ 5#3) ∧ _get_modr_m_reg (Enc.modrm md rg (rmB b none)).toBitVec = BitVec.ofNat 3 rg ∧ bs.length = P.length + 1 + s + n + T.length ∧ ∀ M, M = P.length + 1 + s → (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md rg (rmB b none)).toBitVec) (_get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec) sb 0#3).run σ = .ok (base + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ
  -- new
  theorem operand_bd {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat} {b : Reg64} {e : ConstExpr} {T bs : List UInt8} (hsh : AShape L a P rg b none e T bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hB : logbitp_bits 0 rx = decide (8 ≤ Enc.regNum b)) (hX : logbitp_bits 1 rx = false) {base : BitVec 64} (hbase : gprGet? σ.regs b = some base) : ∃ md s n sb, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg (rmB b none)).toBitVec ∧ ((s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg (rmB b none)).toBitVec false = false ∧ sb = 0#8) ∨ (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg (rmB b none)).toBitVec false = true ∧ σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb)) ∧ _get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec ≠ 3#2 ∧ (_get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec = 0#2 → _get_modr_m_r_m (Enc.modrm md rg (rmB b none)).toBitVec ≠ 5#3) ∧ _get_modr_m_reg (Enc.modrm md rg (rmB b none)).toBitVec = BitVec.ofNat 3 rg ∧ bs.length = P.length + 1 + s + n + T.length ∧ ∀ M, M = P.length + 1 + s → (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md rg (rmB b none)).toBitVec) (_get_modr_m_mod (Enc.modrm md rg (rmB b none)).toBitVec) sb 0#3).run σ = .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ
  ```
- `Sim.NarrowMem.tail_num` (KrakenRefinement/Sim/Forms/NarrowMem/Fields.lean)
  ```lean
  -- old
  theorem tail_num {L : Labels} {p : Std.Rco Int64} {c : ConstExpr} {k : Nat} {ok : Int → Bool} {T : List UInt8} (h : (([Enc.Piece.num c k ok]).mapM (pieceRes L p)).map List.flatten = some T) : T = Enc.leBytes (@ConstExpr.interp L c p).toInt k ∧ ok (@ConstExpr.interp L c p).toInt = true
  -- new
  theorem tail_num {L : Labels} {p : Std.Rco Int64} {c : ConstExpr} {k : Nat} {ok : Int → Bool} {T : List UInt8} (h : (([Enc.Piece.num c k ok]).mapM (pieceRes L p)).map List.flatten = some T) : T = Enc.leBytes (@ConstExpr.interp! L c p).toInt k ∧ ok (@ConstExpr.interp! L c p).toInt = true
  ```
- `Sim.NarrowMem.operand_nosib` (KrakenRefinement/Sim/Forms/NarrowMem/Operand.lean)
  ```lean
  -- old
  theorem operand_nosib {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg rm : Nat} {z : Prop} {e : ConstExpr} {T bs : List UInt8} (hs : CShape L a P rg rm [] z e T bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hrm8 : rm < 8) (hrm4 : rm ≠ 4) (hz : z → rm ≠ 5) {base : BitVec 64} (hbase : gprGet? σ.regs (regOfIdx (reg_index (BitVec.ofNat 3 rm) rx 0#2)) = some base) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg rm).toBitVec ∧ _get_modr_m_mod (Enc.modrm md rg rm).toBitVec ≠ 3#2 ∧ (_get_modr_m_mod (Enc.modrm md rg rm).toBitVec = 0#2 → _get_modr_m_r_m (Enc.modrm md rg rm).toBitVec ≠ 5#3) ∧ bs.length = P.length + 1 + n + T.length ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (P.length + 1)).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md rg rm).toBitVec) (_get_modr_m_mod (Enc.modrm md rg rm).toBitVec) 0#8 0#3).run σ = .ok (base + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ
  -- new
  theorem operand_nosib {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg rm : Nat} {z : Prop} {e : ConstExpr} {T bs : List UInt8} (hs : CShape L a P rg rm [] z e T bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hrm8 : rm < 8) (hrm4 : rm ≠ 4) (hz : z → rm ≠ 5) {base : BitVec 64} (hbase : gprGet? σ.regs (regOfIdx (reg_index (BitVec.ofNat 3 rm) rx 0#2)) = some base) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg rm).toBitVec ∧ _get_modr_m_mod (Enc.modrm md rg rm).toBitVec ≠ 3#2 ∧ (_get_modr_m_mod (Enc.modrm md rg rm).toBitVec = 0#2 → _get_modr_m_r_m (Enc.modrm md rg rm).toBitVec ≠ 5#3) ∧ bs.length = P.length + 1 + n + T.length ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (P.length + 1)).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md rg rm).toBitVec) (_get_modr_m_mod (Enc.modrm md rg rm).toBitVec) 0#8 0#3).run σ = .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ
  ```
- `Sim.NarrowMem.operand_sib` (KrakenRefinement/Sim/Forms/NarrowMem/Operand.lean)
  ```lean
  -- old
  theorem operand_sib {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat} {sb : UInt8} {z : Prop} {e : ConstExpr} {T bs : List UInt8} (hs : CShape L a P rg 4 [sb] z e T bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hz : z → _get_sib_base sb.toBitVec ≠ 5#3) {base idx : BitVec 64} (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sb.toBitVec) rx 0#2)) = some base) (hidx : SibIndex σ.regs rx sb.toBitVec idx) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg 4).toBitVec ∧ σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb.toBitVec ∧ _get_modr_m_mod (Enc.modrm md rg 4).toBitVec ≠ 3#2 ∧ _get_modr_m_r_m (Enc.modrm md rg 4).toBitVec = 4#3 ∧ bs.length = P.length + 2 + n + T.length ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (P.length + 2)).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md rg 4).toBitVec) (_get_modr_m_mod (Enc.modrm md rg 4).toBitVec) sb.toBitVec 0#3).run σ = .ok (base + (idx <<< (_get_sib_scale sb.toBitVec).toNat) + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ
  -- new
  theorem operand_sib {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat} {sb : UInt8} {z : Prop} {e : ConstExpr} {T bs : List UInt8} (hs : CShape L a P rg 4 [sb] z e T bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hz : z → _get_sib_base sb.toBitVec ≠ 5#3) {base idx : BitVec 64} (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sb.toBitVec) rx 0#2)) = some base) (hidx : SibIndex σ.regs rx sb.toBitVec idx) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg 4).toBitVec ∧ σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb.toBitVec ∧ _get_modr_m_mod (Enc.modrm md rg 4).toBitVec ≠ 3#2 ∧ _get_modr_m_r_m (Enc.modrm md rg 4).toBitVec = 4#3 ∧ bs.length = P.length + 2 + n + T.length ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (P.length + 2)).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md rg 4).toBitVec) (_get_modr_m_mod (Enc.modrm md rg 4).toBitVec) sb.toBitVec 0#3).run σ = .ok (base + (idx <<< (_get_sib_scale sb.toBitVec).toNat) + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ
  ```
- `Sim.NarrowMem.operand_bi` (KrakenRefinement/Sim/Forms/NarrowMem/OperandIx.lean)
  ```lean
  -- old
  theorem operand_bi {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat} {b x : Reg64} {sc : Width} {e : ConstExpr} {T bs : List UInt8} (hsh : AShape L a P rg b (some ⟨x, sc⟩) e T bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hB : logbitp_bits 0 rx = decide (8 ≤ Enc.regNum b)) (hX : logbitp_bits 1 rx = decide (8 ≤ Enc.regNum x)) (hx : x ≠ .rsp) {base idx : BitVec 64} (hbase : gprGet? σ.regs b = some base) (hidx : gprGet? σ.regs x = some idx) : OpAt σ pc P rg (rmB b (some ⟨x, sc⟩)) rx T bs (base + (idx <<< Enc.scaleBits sc) + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec)
  -- new
  theorem operand_bi {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat} {b x : Reg64} {sc : Width} {e : ConstExpr} {T bs : List UInt8} (hsh : AShape L a P rg b (some ⟨x, sc⟩) e T bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) (hB : logbitp_bits 0 rx = decide (8 ≤ Enc.regNum b)) (hX : logbitp_bits 1 rx = decide (8 ≤ Enc.regNum x)) (hx : x ≠ .rsp) {base idx : BitVec 64} (hbase : gprGet? σ.regs b = some base) (hidx : gprGet? σ.regs x = some idx) : OpAt σ pc P rg (rmB b (some ⟨x, sc⟩)) rx T bs (base + (idx <<< Enc.scaleBits sc) + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec)
  ```
- `Sim.Narrow.immK_eq` (KrakenRefinement/Sim/Forms/NarrowRI/RI.lean)
  ```lean
  -- old
  theorem immK_eq [Host] {w : Width} (hw : Narrow w) (k : Nat) (e : ConstExpr) : immK k w.bits e = BitVec.ofInt w.bits (e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toInt
  -- new
  theorem immK_eq [Host] {w : Width} (hw : Narrow w) (k : Nat) (e : ConstExpr) : immK k w.bits e = BitVec.ofInt w.bits (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toInt
  ```
- `Sim.Shift2.enc_shxd32_imm` (KrakenRefinement/Sim/Forms/Shift2/Enc.lean)
  ```lean
  -- old
  theorem enc_shxd32_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} (l : Bool) {d r : Reg64} {e : ConstExpr} {bs : List UInt8} (he : Enc.encode L a n h (.regular aw .W32 (shxdOperation l (.reg (.low d .W32)) (.low r .W32) (.imm8 e))) = some bs) : bs = rex32 r d ++ [0x0F, shxdImm l, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++ Enc.leBytes (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt 1
  -- new
  theorem enc_shxd32_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} (l : Bool) {d r : Reg64} {e : ConstExpr} {bs : List UInt8} (he : Enc.encode L a n h (.regular aw .W32 (shxdOperation l (.reg (.low d .W32)) (.low r .W32) (.imm8 e))) = some bs) : bs = rex32 r d ++ [0x0F, shxdImm l, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++ Enc.leBytes (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt 1
  ```
- `Sim.Shift2.enc_shxd64_imm` (KrakenRefinement/Sim/Forms/Shift2/Enc.lean)
  ```lean
  -- old
  theorem enc_shxd64_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} (l : Bool) {d r : Reg64} {e : ConstExpr} {bs : List UInt8} (he : Enc.encode L a n h (.regular aw .W64 (shxdOperation l (.reg (.low d .W64)) (.low r .W64) (.imm8 e))) = some bs) : bs = [rexRB r d, 0x0F, shxdImm l, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++ Enc.leBytes (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt 1
  -- new
  theorem enc_shxd64_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} (l : Bool) {d r : Reg64} {e : ConstExpr} {bs : List UInt8} (he : Enc.encode L a n h (.regular aw .W64 (shxdOperation l (.reg (.low d .W64)) (.low r .W64) (.imm8 e))) = some bs) : bs = [rexRB r d, 0x0F, shxdImm l, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++ Enc.leBytes (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt 1
  ```
- `Sim.memOperandAt` (KrakenRefinement/Sim/Lib/MovLoad32.lean)
  ```lean
  -- old
  theorem memOperandAt {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {pre : List UInt8} {r b : Reg64} {e : ConstExpr} {bs : List UInt8} (hs : MemShape L a pre r b e bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) {base : BitVec 64} (hbase : gprGet? σ.regs b = some base) (hrm : Enc.regNum b % 8 ≠ 4 → ∀ md < 3, _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 4#3 ∧ (Enc.regNum b % 8 ≠ 5 → _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 5#3) ∧ regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) rx 0#2) = b) (hsib : Enc.regNum b % 8 = 4 → ∀ md < 3, _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec = 4#3 ∧ _get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ≠ 5#3 ∧ regOfIdx (reg_index (_get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec) rx 0#2) = b ∧ reg_index (_get_sib_index (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec) rx 1#2 = 4#4) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 pre.length)]? = some (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ∧ _get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 3#2 ∧ ((Enc.regNum b % 8 ≠ 4 ∧ bs.length = pre.length + 1 + n ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (pre.length + 1)).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) 0#8 0#3).run σ = .ok (base + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ) ∨ (Enc.regNum b % 8 = 4 ∧ bs.length = pre.length + 2 + n ∧ σ.mem[memKey (pc + BitVec.ofNat 64 (pre.length + 1))]? = some (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (pre.length + 2)).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec 0#3).run σ = .ok (base + (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ))
  -- new
  theorem memOperandAt {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {pre : List UInt8} {r b : Reg64} {e : ConstExpr} {bs : List UInt8} (hs : MemShape L a pre r b e bs) (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8) {base : BitVec 64} (hbase : gprGet? σ.regs b = some base) (hrm : Enc.regNum b % 8 ≠ 4 → ∀ md < 3, _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 4#3 ∧ (Enc.regNum b % 8 ≠ 5 → _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 5#3) ∧ regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) rx 0#2) = b) (hsib : Enc.regNum b % 8 = 4 → ∀ md < 3, _get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec = 4#3 ∧ _get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ≠ 5#3 ∧ regOfIdx (reg_index (_get_sib_base (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec) rx 0#2) = b ∧ reg_index (_get_sib_index (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec) rx 1#2 = 4#4) : ∃ md n, md < 3 ∧ n ≤ 4 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 pre.length)]? = some (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ∧ _get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 3#2 ∧ ((Enc.regNum b % 8 ≠ 4 ∧ bs.length = pre.length + 1 + n ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (pre.length + 1)).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) 0#8 0#3).run σ = .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ) ∨ (Enc.regNum b % 8 = 4 ∧ bs.length = pre.length + 2 + n ∧ σ.mem[memKey (pc + BitVec.ofNat 64 (pre.length + 1))]? = some (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec ∧ (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (pre.length + 2)).setWidth 48) rx (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (32 + UInt8.ofNat (Enc.regNum b % 8)).toBitVec 0#3).run σ = .ok (base + (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec, (n : Int)) σ))
  ```
- `Sim.krAddrRip_eq` (KrakenRefinement/Sim/Lib/RipRel.lean)
  ```lean
  -- old
  theorem krAddrRip_eq [Labels] (regs : Reg64s) (e : ConstExpr) (p : Std.Rco Int64) : krAddrRip regs e p = p.upper.toBitVec + (e.interp p).toBitVec
  -- new
  theorem krAddrRip_eq [Labels] (regs : Reg64s) (e : ConstExpr) (p : Std.Rco Int64) : krAddrRip regs e p = p.upper.toBitVec + (e.interp! p).toBitVec
  ```
- `can` (KrakenRefinement/Statement/Main.lean)
  ```lean
  -- old
  lemma can use, since after `post` (e.g. `pc = retAddr`) the run continues in code the lemma knows nothing about (review r3-G G-1; proof from the reviewer's `revG-work/Lift.lean`). -/ theorem eventually_step1C_of_inv_until [Host] (Inv : MachineState → Prop) {post : MachineState → Prop} (hinv : ∀ s Q, Inv s → ¬ post s → step1 Host.exe s Q → step1 Host.exe s (fun s' => Inv s' ∧ CanonSucc s')) {s : MachineState} (hev : Eventually (step1 Host.exe) post s) (hs : Inv s) : Eventually step1C post s
  -- new
  lemma can use, since after `post` (e.g. `pc = retAddr`) the run continues in code the lemma knows nothing about (review r3-G G-1; proof from the reviewer's `revG-work/Lift.lean`). -/ theorem eventually_step1C_of_inv_until [Host] (Inv : MachineState → Prop) {post : MachineState → Prop} (hinv : ∀ s Q, Inv s → ¬ post s → step1 Host.exe Host.gotSlot s Q → step1 Host.exe Host.gotSlot s (fun s' => Inv s' ∧ CanonSucc s')) {s : MachineState} (hev : Eventually (step1 Host.exe Host.gotSlot) post s) (hs : Inv s) : Eventually step1C post s
  ```
- `eventually_step1C_of_inv` (KrakenRefinement/Statement/Main.lean)
  ```lean
  -- old
  theorem eventually_step1C_of_inv [Host] (Inv : MachineState → Prop) (hinv : ∀ s Q, Inv s → step1 Host.exe s Q → step1 Host.exe s (fun s' => Inv s' ∧ CanonSucc s')) {post : MachineState → Prop} {s : MachineState} (hev : Eventually (step1 Host.exe) post s) (hs : Inv s) : Eventually step1C post s
  -- new
  theorem eventually_step1C_of_inv [Host] (Inv : MachineState → Prop) (hinv : ∀ s Q, Inv s → step1 Host.exe Host.gotSlot s Q → step1 Host.exe Host.gotSlot s (fun s' => Inv s' ∧ CanonSucc s')) {post : MachineState → Prop} {s : MachineState} (hev : Eventually (step1 Host.exe Host.gotSlot) post s) (hs : Inv s) : Eventually step1C post s
  ```
- `not_reach_of_stuck` (KrakenRefinement/Statement/RedZone.lean)
  ```lean
  -- old
  theorem not_reach_of_stuck [Host] {t : MachineState} (h : ¬ step1 Host.exe t (fun _ => True)) (s' : MachineState) : ¬ Reach t s'
  -- new
  theorem not_reach_of_stuck [Host] {t : MachineState} (h : ¬ step1 Host.exe Host.gotSlot t (fun _ => True)) (s' : MachineState) : ¬ Reach t s'
  ```
- `Witness.pop_step_eq` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem pop_step_eq (s : MachineData) (post : MachineState → Prop) : step1 Host.exe ⟨s, 0x401001⟩ post = (s.load (s.regs.get64 .rsp) .W64 (fun v s' => .done ⟨{ s' with regs
  -- new
  theorem pop_step_eq (s : MachineData) (post : MachineState → Prop) : step1 Host.exe Host.gotSlot ⟨s, 0x401001⟩ post = (s.load (s.regs.get64 .rsp) .W64 (fun v s' => .done ⟨{ s' with regs
  ```
- `Witness.push_step_eq` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem push_step_eq (s : MachineData) (post : MachineState → Prop) : step1 Host.exe ⟨s, 0x401000⟩ post = (({ s with regs
  -- new
  theorem push_step_eq (s : MachineData) (post : MachineState → Prop) : step1 Host.exe Host.gotSlot ⟨s, 0x401000⟩ post = (({ s with regs
  ```
- `Witness.ret_step_eq` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem ret_step_eq (s : MachineData) (post : MachineState → Prop) : step1 Host.exe ⟨s, 0x401002⟩ post = (s.load (s.regs.get64 .rsp) .W64 (fun ra s' => .done ⟨{ s' with regs
  -- new
  theorem ret_step_eq (s : MachineData) (post : MachineState → Prop) : step1 Host.exe Host.gotSlot ⟨s, 0x401002⟩ post = (s.load (s.regs.get64 .rsp) .W64 (fun ra s' => .done ⟨{ s' with regs
  ```
- `Witness.rz_end_eq` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem rz_end_eq (d : MachineData) (post : MachineState → Prop) : step1 Host.exe ⟨d, 0x401002⟩ post = post ⟨d, 0x401002⟩
  -- new
  theorem rz_end_eq (d : MachineData) (post : MachineState → Prop) : step1 Host.exe Host.gotSlot ⟨d, 0x401002⟩ post = post ⟨d, 0x401002⟩
  ```
- `Witness.rz_load_eq` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem rz_load_eq (d : MachineData) (post : MachineState → Prop) : step1 Host.exe ⟨d, 0x401001⟩ post = (d.load (rzAddr d.regs D (0x401001...0x401001 + Int64.ofNat 1)) .W64 (fun v s => .done ⟨s.setReg (.low .rbx .W64) v, 0x401002⟩)).All post
  -- new
  theorem rz_load_eq (d : MachineData) (post : MachineState → Prop) : step1 Host.exe Host.gotSlot ⟨d, 0x401001⟩ post = (d.load (rzAddr d.regs D (0x401001...0x401001 + Int64.ofNat 1)) .W64 (fun v s => .done ⟨s.setReg (.low .rbx .W64) v, 0x401002⟩)).All post
  ```
- `Witness.rz_store_eq` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem rz_store_eq (d : MachineData) (post : MachineState → Prop) : step1 Host.exe ⟨d, 0x401000⟩ post = (d.store (rzAddr d.regs D (0x401000...0x401000 + Int64.ofNat 1)) (d.regs.get (.low .rax .W64)) (fun s => .done ⟨s, 0x401001⟩)).All post
  -- new
  theorem rz_store_eq (d : MachineData) (post : MachineState → Prop) : step1 Host.exe Host.gotSlot ⟨d, 0x401000⟩ post = (d.store (rzAddr d.regs D (0x401000...0x401000 + Int64.ofNat 1)) (d.regs.get (.low .rax .W64)) (fun s => .done ⟨s, 0x401001⟩)).All post
  ```
- `Witness.rz_stuck` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  theorem rz_stuck : ¬ step1 Host.exe ⟨{ rzD0 with dmem
  -- new
  theorem rz_stuck : ¬ step1 Host.exe Host.gotSlot ⟨{ rzD0 with dmem
  ```

## Appendix 3: declarations removed

- `Exec.evalT_none` (KrakenRefinement/Exec/Eval.lean)
- `Exec.host_addrDeterminesOffset` (KrakenRefinement/Exec/Eval.lean)
- `Exec.fakeLayout_addrDeterminesOffset` (KrakenRefinement/Exec/FakeLayout.lean)
- `Exec.start_le` (KrakenRefinement/Exec/FakeLayout.lean)
- `Exec.panicSlots` (KrakenRefinement/Exec/Mirror.lean)
- `Exec.avxOperand_rel` (KrakenRefinement/Exec/Param.lean)
- `Exec.bitOffset_rel` (KrakenRefinement/Exec/Param.lean)
- `Exec.AddrDeterminesOffset` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.Step1Leaf` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.Steps` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.Steps.single` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.Steps.trans` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.SubstRel` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.addrDeterminesOffset_of_lt` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.addrOf_eq_iff` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.drop_eq_take_append_drop` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.drop_fails` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.drop_leaf` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.drop_rel` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.endPc` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.endPc_take_drop` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.exists_least` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.getElem_withAddresses_addr` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.interpK` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.interpK_append` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.interpK_rel` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.interp_eq_interpK` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.length_withAddresses` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.map_toSized_withAddresses` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.sizeBefore_le_total` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.split_from` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.step_eq` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.straightline_cases` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.straightline_fails` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.straightline_leaf` (KrakenRefinement/Exec/Straightline.lean)
- `Exec.Witness.f_eval_none` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.f_from` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.w_from` (KrakenRefinement/Exec/Witness.lean)
- `Ext.addr32_noWrap` (KrakenRefinement/Ext/Addr32Witness.lean)
- `Ext.bt_noWrap` (KrakenRefinement/Ext/BtWitness.lean)
- `Ext.e1_noWrap` (KrakenRefinement/Ext/E1/Embed.lean)
- `Ext.extMisc_noWrap` (KrakenRefinement/Ext/ExtMiscWitness.lean)
- `Ext.narrowRI_noWrap` (KrakenRefinement/Ext/NarrowRIWitness.lean)
- `Ext.narrow_noWrap` (KrakenRefinement/Ext/NarrowWitness.lean)
- `Ext.joint_noWrap` (KrakenRefinement/Ext/RepJointWitness.lean)
- `Ext.mulRet_noWrap` (KrakenRefinement/Ext/RepJointWitness.lean)
- `Ext.string_noWrap` (KrakenRefinement/Ext/RepWitness.lean)
- `Ext.rot816_noWrap` (KrakenRefinement/Ext/Rot816Witness.lean)
- `Ext.shift2_noWrap` (KrakenRefinement/Ext/Shift2Witness.lean)
- `Ext.arith_noWrap` (KrakenRefinement/Ext/SseArithWitness.lean)
- `Ext.mem_noWrap` (KrakenRefinement/Ext/SseMemWitness.lean)
- `Ext.sse_noWrap` (KrakenRefinement/Ext/SseWitness.lean)
- `Ext.unary2_noWrap` (KrakenRefinement/Ext/Unary2Witness.lean)
- `Ext.vexC_noWrap` (KrakenRefinement/Ext/VexCWitness.lean)
- `Ext.vmem_noWrap` (KrakenRefinement/Ext/VexMemWitness.lean)
- `Ext.vex_noWrap` (KrakenRefinement/Ext/VexWitness.lean)
- `findSome?_eq_of_getElem?` (KrakenRefinement/Glue/Unfold.lean)
- `labelSearch_eq_none` (KrakenRefinement/Glue/Unfold.lean)
- `label_eq_neg_one` (KrakenRefinement/Glue/Unfold.lean)
- `Lift.safe_bitOffset` (KrakenRefinement/Lift/Kinds.lean)
- `Programs.finalize_noWrap` (KrakenRefinement/Programs/EncFinalize.lean)
- `Programs.keccakF_noWrap` (KrakenRefinement/Programs/EncKeccakF.lean)
- `Programs.layerRead_noWrap` (KrakenRefinement/Programs/EncLayerRead.lean)
- `Programs.memcpy_noWrap` (KrakenRefinement/Programs/EncMemcpy.lean)
- `Programs.memset_noWrap` (KrakenRefinement/Programs/EncMemset.lean)
- `Programs.update_noWrap` (KrakenRefinement/Programs/EncUpdate.lean)
- `Programs.wotsLeafDropped_noWrap` (KrakenRefinement/Programs/I2.lean)
- `Programs.wotsLeaf_noWrap` (KrakenRefinement/Programs/I2.lean)
- `Programs.xmssVerifyDropped_noWrap` (KrakenRefinement/Programs/I2.lean)
- `Programs.xmssVerify_noWrap` (KrakenRefinement/Programs/I2.lean)
- `Programs.Image.addrDeterminesOffset` (KrakenRefinement/Programs/Layout.lean)
- `Programs.Image.mapIdx_eq_sized` (KrakenRefinement/Programs/Layout.lean)
- `Programs.six_noWrap` (KrakenRefinement/Programs/Six.lean)
- `Programs3a20.finalize_noWrap` (KrakenRefinement/Programs3a20/EncFinalize.lean)
- `Programs3a20.keccakF_noWrap` (KrakenRefinement/Programs3a20/EncKeccakF.lean)
- `Programs3a20.memcpy_noWrap` (KrakenRefinement/Programs3a20/EncMemcpy.lean)
- `Programs3a20.memset_noWrap` (KrakenRefinement/Programs3a20/EncMemset.lean)
- `Programs3a20.update_noWrap` (KrakenRefinement/Programs3a20/EncUpdate.lean)
- `Programs3a20.xmssVerify_noWrap` (KrakenRefinement/Programs3a20/EncXmssVerify.lean)
- `Programs3a20.verify_noWrap` (KrakenRefinement/Programs3a20/Verify.lean)
- `Witness.leaf_sizeBefore` (KrakenRefinement/Statement/Witness.lean)
- `Witness.popLayout` (KrakenRefinement/Statement/Witness.lean)
- `Witness.rz_sizeBefore` (KrakenRefinement/Statement/Witness.lean)

## Appendix 4: declarations added

- `Exec.Step1Leaf` (KrakenRefinement/Exec/Eval.lean)
- `Exec.Steps` (KrakenRefinement/Exec/Eval.lean)
- `Exec.Steps.single` (KrakenRefinement/Exec/Eval.lean)
- `Exec.Steps.trans` (KrakenRefinement/Exec/Eval.lean)
- `Exec.fakeLayout_size_lt` (KrakenRefinement/Exec/FakeLayout.lean)
- `Exec.Witness.at_start` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.dProg` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.d_at` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.d_step` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.f_at` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.f_labels` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.sm` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.t_labels` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.w_at0` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.w_at4` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.w_step0` (KrakenRefinement/Exec/Witness.lean)
- `Exec.Witness.w_step1` (KrakenRefinement/Exec/Witness.lean)
- `Ext.addr32_wf` (KrakenRefinement/Ext/Addr32Witness.lean)
- `Ext.bt_wf` (KrakenRefinement/Ext/BtWitness.lean)
- `Ext.e1_wf` (KrakenRefinement/Ext/E1/Embed.lean)
- `Ext.extMisc_wf` (KrakenRefinement/Ext/ExtMiscWitness.lean)
- `Ext.narrowRI_wf` (KrakenRefinement/Ext/NarrowRIWitness.lean)
- `Ext.narrow_wf` (KrakenRefinement/Ext/NarrowWitness.lean)
- `Ext.joint_wf` (KrakenRefinement/Ext/RepJointWitness.lean)
- `Ext.mulRet_wf` (KrakenRefinement/Ext/RepJointWitness.lean)
- `Ext.string_wf` (KrakenRefinement/Ext/RepWitness.lean)
- `Ext.rot816_wf` (KrakenRefinement/Ext/Rot816Witness.lean)
- `Ext.shift2_wf` (KrakenRefinement/Ext/Shift2Witness.lean)
- `Ext.arith_wf` (KrakenRefinement/Ext/SseArithWitness.lean)
- `Ext.mem_wf` (KrakenRefinement/Ext/SseMemWitness.lean)
- `Ext.sse_wf` (KrakenRefinement/Ext/SseWitness.lean)
- `Ext.unary2_wf` (KrakenRefinement/Ext/Unary2Witness.lean)
- `Ext.extX_not_upstreamOp` (KrakenRefinement/Ext/UpstreamOps.lean)
- `Ext.not_extX_upstream_ops` (KrakenRefinement/Ext/UpstreamOps.lean)
- `Ext.upstreamOpB` (KrakenRefinement/Ext/UpstreamOps.lean)
- `Ext.vexC_wf` (KrakenRefinement/Ext/VexCWitness.lean)
- `Ext.vmem_wf` (KrakenRefinement/Ext/VexMemWitness.lean)
- `Ext.vex_wf` (KrakenRefinement/Ext/VexWitness.lean)
- `EncTransfer.filterMap_mapIdx_eq` (KrakenRefinement/Glue/EncTransfer.lean)
- `EncTransfer.labels_substProg` (KrakenRefinement/Glue/EncTransfer.lean)
- `EncTransfer.size_substProg` (KrakenRefinement/Glue/EncTransfer.lean)
- `EncTransfer.substLayout` (KrakenRefinement/Glue/EncTransfer.lean)
- `Host.addrOf_succ` (KrakenRefinement/Glue/Fetch.lean)
- `Host.directivesAtAddress_addrOf` (KrakenRefinement/Glue/Fetch.lean)
- `Host.exe_getElem?` (KrakenRefinement/Glue/Fetch.lean)
- `Host.exe_getElem?_of` (KrakenRefinement/Glue/Fetch.lean)
- `Host.mem_of_mem_directivesAtAddress` (KrakenRefinement/Glue/Fetch.lean)
- `Host.size_byteArray` (KrakenRefinement/Glue/Fetch.lean)
- `Host.size_instr` (KrakenRefinement/Glue/Fetch.lean)
- `Host.size_label` (KrakenRefinement/Glue/Fetch.lean)
- `Host.size_word` (KrakenRefinement/Glue/Fetch.lean)
- `label?_eq_addrOf` (KrakenRefinement/Glue/Unfold.lean)
- `label_eq_unresolved` (KrakenRefinement/Glue/Unfold.lean)
- `Programs.finalize_wf` (KrakenRefinement/Programs/EncFinalize.lean)
- `Programs.keccakF_wf` (KrakenRefinement/Programs/EncKeccakF.lean)
- `Programs.layerRead_wf` (KrakenRefinement/Programs/EncLayerRead.lean)
- `Programs.memcpy_wf` (KrakenRefinement/Programs/EncMemcpy.lean)
- `Programs.memset_wf` (KrakenRefinement/Programs/EncMemset.lean)
- `Programs.update_wf` (KrakenRefinement/Programs/EncUpdate.lean)
- `Programs.wotsLeafDropped_wf` (KrakenRefinement/Programs/I2.lean)
- `Programs.wotsLeaf_wf` (KrakenRefinement/Programs/I2.lean)
- `Programs.xmssVerifyDropped_wf` (KrakenRefinement/Programs/I2.lean)
- `Programs.xmssVerify_wf` (KrakenRefinement/Programs/I2.lean)
- `Programs.ElfFn.WF` (KrakenRefinement/Programs/Layout.lean)
- `Programs.Image.LabelsNodup` (KrakenRefinement/Programs/Layout.lean)
- `Programs.Image.WF` (KrakenRefinement/Programs/Layout.lean)
- `Programs.Image.size_eq` (KrakenRefinement/Programs/Layout.lean)
- `Programs.Image.sized_getElem?` (KrakenRefinement/Programs/Layout.lean)
- `Programs.Image.wfLayout` (KrakenRefinement/Programs/Layout.lean)
- `Programs.sizeBefore_le_total` (KrakenRefinement/Programs/Layout.lean)
- `Programs.sixHost_labels_resolved` (KrakenRefinement/Programs/Resolved.lean)
- `Programs.sixHost_step_labels_irrelevant` (KrakenRefinement/Programs/Resolved.lean)
- `Programs.step_labels_irrelevant` (KrakenRefinement/Programs/Resolved.lean)
- `Programs.usedLabels_count` (KrakenRefinement/Programs/Resolved.lean)
- `Programs.verifyHost_labels_resolved` (KrakenRefinement/Programs/Resolved.lean)
- `Programs.verifyHost_step_labels_irrelevant` (KrakenRefinement/Programs/Resolved.lean)
- `Programs.ElfFn.labels_resolved` (KrakenRefinement/Programs/ResolvedFns.lean)
- `Programs.ElfFn.step_labels_irrelevant` (KrakenRefinement/Programs/ResolvedFns.lean)
- `Programs.a3a20Hosts_labels_resolved` (KrakenRefinement/Programs/ResolvedFns.lean)
- `Programs.ae85Hosts_labels_resolved` (KrakenRefinement/Programs/ResolvedFns.lean)
- `Programs.fnHosts_usedLabels_count` (KrakenRefinement/Programs/ResolvedFns.lean)
- `Programs.six_wf` (KrakenRefinement/Programs/Six.lean)
- `Programs3a20.finalize_wf` (KrakenRefinement/Programs3a20/EncFinalize.lean)
- `Programs3a20.keccakF_wf` (KrakenRefinement/Programs3a20/EncKeccakF.lean)
- `Programs3a20.memcpy_wf` (KrakenRefinement/Programs3a20/EncMemcpy.lean)
- `Programs3a20.memset_wf` (KrakenRefinement/Programs3a20/EncMemset.lean)
- `Programs3a20.update_wf` (KrakenRefinement/Programs3a20/EncUpdate.lean)
- `Programs3a20.xmssVerify_wf` (KrakenRefinement/Programs3a20/EncXmssVerify.lean)
- `Programs3a20.verify_wf` (KrakenRefinement/Programs3a20/Verify.lean)
- `Witness.popProg` (KrakenRefinement/Statement/Witness.lean)

## Appendix 5: definitions whose body changed

Generated by `tools/bodies.py` from the full declaration text at `a9d2873` and at the port head
(whitespace collapsed): every `def`, `abbrev`, `structure`, `class`, `inductive` or `instance`
whose full text changed. Those whose header also changed (for example `Image.slots`,
`Image.labelAddr`, `Exec.fakeHost`) appear in Appendix 1 or 2 as well; here the body is shown too
(`labelAddr` returns `none` instead of `-1` for a missing label; `slots` wraps its old total
value in `some`). The changes
follow §1's rules: `step1 Host.exe` → `step1 Host.exe Host.gotSlot` (`step1C`, `Reach`, `LiftInv`,
`LiftInvX`, `RefinementStep1For`, `RefinementStep1XFor`); `interp` → `interp!` (`Enc.resolve`);
`<x>_noWrap` → `<x>_wf` in the concrete hosts; `Labels` literals with `some`; and, in the encoder
tables, explicit `none` arms for operations upstream added. `Step1ConjStatement` is discussed in §2.

- `operationForms` (KrakenRefinement/Encoder/Core.lean): 2577 characters; one new arm, `none` (no encoding), for the ten regular operations upstream added. See `git diff a9d2873 -- KrakenRefinement/Encoder/Core.lean`.
- `resolve` (KrakenRefinement/Encoder/Core.lean)
  ```lean
  -- old
  def resolve (L : Labels) (addr : Int64) (ps : List Piece) : Option (List UInt8) := let len := (ps.map Piece.len).sum let p : Std.Rco Int64 := ⟨addr, addr + Int64.ofNat len⟩ (ps.mapM fun (pc : Piece) => match pc with | .lit b => some [b] | .num e n ok => let v := (@ConstExpr.interp L e p).toInt if ok v then some (leBytes v n) else none).map List.flatten
  -- new
  def resolve (L : Labels) (addr : Int64) (ps : List Piece) : Option (List UInt8) := let len := (ps.map Piece.len).sum let p : Std.Rco Int64 := ⟨addr, addr + Int64.ofNat len⟩ (ps.mapM fun (pc : Piece) => match pc with | .lit b => some [b] | .num e n ok => let v := (@ConstExpr.interp! L e p).toInt if ok v then some (leBytes v n) else none).map List.flatten
  ```
- `avxForms` (KrakenRefinement/Encoder/Vex.lean): 1343 characters; its catch-all `_ => none` is replaced by explicit `none` arms naming every uncovered constructor, including upstream's new `vmovaps`/`vmovdqa`. See `git diff a9d2873 -- KrakenRefinement/Encoder/Vex.lean`.
- `fakeHost` (KrakenRefinement/Exec/FakeLayout.lean)
  ```lean
  -- old
  @[instance_reducible] def fakeHost (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) : Host where prog := prog layout := fakeLayoutOf prog gotSlot := panicSlots addr_determines_offset := fakeLayout_addrDeterminesOffset prog hsize
  -- new
  @[instance_reducible] def fakeHost (prog : Program) (hsize : (prog.map fakeSizeBound).sum < 2 ^ 16) (hlab : (Kraken.Program.labels prog).Nodup) : Host where prog := prog layout := { fakeLayoutOf prog with no_overflow := Nat.lt_trans (fakeLayout_size_lt prog hsize) (by decide) unique_labels := hlab }
  ```
- `fakeLayoutOf` (KrakenRefinement/Exec/FakeLayout.lean)
  ```lean
  -- old
  @[instance_reducible] def fakeLayoutOf (prog : Program) : Layout := let h := hash prog { start := h.toInt64 <<< 16 instrSize i := match prog[i]? with | some (.instr instr) => instr.fakeSize h | _ => 1 instrSize_pos i := by split · unfold Instr.fakeSize; split <;> omega · omega }
  -- new
  @[instance_reducible] def fakeLayoutOf (prog : Program) : Kraken.Layout prog := let h := hash prog { start := h.toInt64 <<< 16 instrSize i := match prog[i]? with | some (.instr instr) => instr.fakeSize h | _ => 1 instrSize_pos i := by split · unfold Instr.fakeSize; split <;> omega · omega }
  ```
- `evalT` (KrakenRefinement/Exec/Mirror.lean)
  ```lean
  -- old
  def evalT : Nat → (e : Executable) → (s : MachineState) → (until_ : MachineState → Bool) → (labels : Option Labels) → Except String MachineState | 0, _, _, _, _ => .error outOfFuel | fuel + 1, e, s, until_, labels => match labels with | some labels' => if until_ s then .ok s else handleEffectsT (hashResolver s) (fun s => evalT fuel e s until_ labels) (Executable.straightline e s .done labels') | none => if e.program.any (fun d => match d.directive with | .instr i => i.hasSlot | .word _ e => e.hasSlot | _ => false) then .error "No GOT slot address mapping supplied" else evalT fuel e s until_ (some (e.labels panicSlots))
  -- new
  def evalT : Nat → (e : Executable) → (s : MachineState) → (until_ : MachineState → Bool) → (labels : Labels) → Except String MachineState | 0, _, _, _, _ => .error outOfFuel | fuel + 1, e, s, until_, labels => if until_ s then .ok s else handleEffectsT (hashResolver s) (fun s => evalT fuel e s until_ labels) (Executable.step e s .done labels)
  ```
- `dHost` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def dHost : Host where prog := [.byteArray ⟨#[0x90]⟩] layout := dLayout gotSlot := panicSlots addr_determines_offset := addrDeterminesOffset_of_lt _ (by decide)
  -- new
  @[instance_reducible] def dHost : Host where prog := dProg layout := { dLayout with no_overflow := by decide, unique_labels := by decide }
  ```
- `dLayout` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def dLayout : Layout where start := 0x401000 instrSize _ := 1 instrSize_pos _ := by decide
  -- new
  @[instance_reducible] def dLayout : Kraken.Layout dProg where start := 0x401000 instrSize _ := 1 instrSize_pos _ := by decide
  ```
- `fHost` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def fHost : Host := fakeHost fProg f_size
  -- new
  @[instance_reducible] def fHost : Host := fakeHost fProg f_size f_labels
  ```
- `fSz` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  def fSz : Nat := (fakeLayoutOf fProg).size (.instr leaInstr) 1
  -- new
  def fSz : Nat := @Kraken.Layout.size _ _ fProg (fakeLayoutOf fProg) 1
  ```
- `tHost` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def tHost : Host := fakeHost tProg t_size
  -- new
  @[instance_reducible] def tHost : Host := fakeHost tProg t_size t_labels
  ```
- `tSz` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  def tSz : Nat := (fakeLayoutOf tProg).size (.instr testInstr) 0
  -- new
  def tSz : Nat := @Kraken.Layout.size _ _ tProg (fakeLayoutOf tProg) 0
  ```
- `wHost` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def wHost : Host where prog := wProg layout := wLayout gotSlot := panicSlots addr_determines_offset := addrDeterminesOffset_of_lt _ (by rw [w_apply]; decide)
  -- new
  @[instance_reducible] def wHost : Host where prog := wProg layout := { wLayout with no_overflow := by decide, unique_labels := by decide } gotSlot _ := none
  ```
- `wLabels` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def wLabels : Labels := wExe.labels panicSlots
  -- new
  @[instance_reducible] def wLabels : Labels := wExe.labels
  ```
- `wLayout` (KrakenRefinement/Exec/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def wLayout : Layout where start := 0x401000 instrSize _ := 4 instrSize_pos _ := by decide
  -- new
  @[instance_reducible] def wLayout : Kraken.Layout wProg where start := 0x401000 instrSize _ := 4 instrSize_pos _ := by decide
  ```
- `addr32Host` (KrakenRefinement/Ext/Addr32Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def addr32Host : Host := addr32Image.host addr32_noWrap
  -- new
  @[instance_reducible] def addr32Host : Host := addr32Image.host addr32_wf
  ```
- `btHost` (KrakenRefinement/Ext/BtWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def btHost : Host := btImage.host bt_noWrap
  -- new
  @[instance_reducible] def btHost : Host := btImage.host bt_wf
  ```
- `e1Host` (KrakenRefinement/Ext/E1/Embed.lean)
  ```lean
  -- old
  @[instance_reducible] def e1Host : Host := e1Image.host e1_noWrap
  -- new
  @[instance_reducible] def e1Host : Host := e1Image.host e1_wf
  ```
- `extMiscHost` (KrakenRefinement/Ext/ExtMiscWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def extMiscHost : Host := extMiscImage.host extMisc_noWrap
  -- new
  @[instance_reducible] def extMiscHost : Host := extMiscImage.host extMisc_wf
  ```
- `RefinementStep1XFor` (KrakenRefinement/Ext/Lift/Headline.lean)
  ```lean
  -- old
  def RefinementStep1XFor (E : Encoder) (S : Instr → Prop) : Prop := ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState) (post : MachineState → Prop), ProgIn S Host.prog → Encodable E hints → StackDisciplineX Host.prog → (∀ s', post s' → CanonSucc s') → DomMargin s.data.dmem → StackNear s.data → R E hints s σ → Eventually (step1 Host.exe) post s → ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  -- new
  def RefinementStep1XFor (E : Encoder) (S : Instr → Prop) : Prop := ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState) (post : MachineState → Prop), ProgIn S Host.prog → Encodable E hints → StackDisciplineX Host.prog → (∀ s', post s' → CanonSucc s') → DomMargin s.data.dmem → StackNear s.data → R E hints s σ → Eventually (step1 Host.exe Host.gotSlot) post s → ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  ```
- `LiftInvX` (KrakenRefinement/Ext/Lift/Step1.lean)
  ```lean
  -- old
  def LiftInvX (post : MachineState → Prop) (m₀ : DataMem) (s : MachineState) : Prop := Eventually (step1 Host.exe) post s ∧ (∀ a, a ∈ s.data.dmem ↔ a ∈ m₀) ∧ (post s ∨ (StackTop s.data ∧ (AtNeed s → StackNear s.data)))
  -- new
  def LiftInvX (post : MachineState → Prop) (m₀ : DataMem) (s : MachineState) : Prop := Eventually (step1 Host.exe Host.gotSlot) post s ∧ (∀ a, a ∈ s.data.dmem ↔ a ∈ m₀) ∧ (post s ∨ (StackTop s.data ∧ (AtNeed s → StackNear s.data)))
  ```
- `narrowRIHost` (KrakenRefinement/Ext/NarrowRIWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def narrowRIHost : Host := narrowRIImage.host narrowRI_noWrap
  -- new
  @[instance_reducible] def narrowRIHost : Host := narrowRIImage.host narrowRI_wf
  ```
- `narrowHost` (KrakenRefinement/Ext/NarrowWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def narrowHost : Host := narrowImage.host narrow_noWrap
  -- new
  @[instance_reducible] def narrowHost : Host := narrowImage.host narrow_wf
  ```
- `jointHost` (KrakenRefinement/Ext/RepJointWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def jointHost : Host := jointImage.host joint_noWrap
  -- new
  @[instance_reducible] def jointHost : Host := jointImage.host joint_wf
  ```
- `mulRetHost` (KrakenRefinement/Ext/RepJointWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def mulRetHost : Host := mulRetImage.host mulRet_noWrap
  -- new
  @[instance_reducible] def mulRetHost : Host := mulRetImage.host mulRet_wf
  ```
- `stringHost` (KrakenRefinement/Ext/RepWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def stringHost : Host := stringImage.host string_noWrap
  -- new
  @[instance_reducible] def stringHost : Host := stringImage.host string_wf
  ```
- `rot816Host` (KrakenRefinement/Ext/Rot816Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def rot816Host : Host := rot816Image.host rot816_noWrap
  -- new
  @[instance_reducible] def rot816Host : Host := rot816Image.host rot816_wf
  ```
- `shift2Host` (KrakenRefinement/Ext/Shift2Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def shift2Host : Host := shift2Image.host shift2_noWrap
  -- new
  @[instance_reducible] def shift2Host : Host := shift2Image.host shift2_wf
  ```
- `arithHost` (KrakenRefinement/Ext/SseArithWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def arithHost : Host := arithImage.host arith_noWrap
  -- new
  @[instance_reducible] def arithHost : Host := arithImage.host arith_wf
  ```
- `memHost` (KrakenRefinement/Ext/SseMemWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def memHost : Host := memImage.host mem_noWrap
  -- new
  @[instance_reducible] def memHost : Host := memImage.host mem_wf
  ```
- `sseHost` (KrakenRefinement/Ext/SseWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def sseHost : Host := sseImage.host sse_noWrap
  -- new
  @[instance_reducible] def sseHost : Host := sseImage.host sse_wf
  ```
- `unary2Host` (KrakenRefinement/Ext/Unary2Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def unary2Host : Host := unary2Image.host unary2_noWrap
  -- new
  @[instance_reducible] def unary2Host : Host := unary2Image.host unary2_wf
  ```
- `vexCHost` (KrakenRefinement/Ext/VexCWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def vexCHost : Host := vexCImage.host vexC_noWrap
  -- new
  @[instance_reducible] def vexCHost : Host := vexCImage.host vexC_wf
  ```
- `vmemHost` (KrakenRefinement/Ext/VexMemWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def vmemHost : Host := vmemImage.host vmem_noWrap
  -- new
  @[instance_reducible] def vmemHost : Host := vmemImage.host vmem_wf
  ```
- `vexHost` (KrakenRefinement/Ext/VexWitness.lean)
  ```lean
  -- old
  @[instance_reducible] def vexHost : Host := vexImage.host vex_noWrap
  -- new
  @[instance_reducible] def vexHost : Host := vexImage.host vex_wf
  ```
- `substHost` (KrakenRefinement/Glue/EncTransfer.lean)
  ```lean
  -- old
  private def substHost (he : Encodable E' hints) : Host where prog := substProg E' hints k layout := Host.layout gotSlot := Host.gotSlot addr_determines_offset j j' h := by rw [addrOf_substProg k he, addrOf_substProg k he] at h rw [sizeBefore_substProg k he, sizeBefore_substProg k he] exact Host.addr_determines_offset j j' h
  -- new
  private def substHost (he : Encodable E' hints) : Host where prog := substProg E' hints k layout := { substLayout E' hints k with no_overflow := by rw [size_substProg k he]; exact Host.layout.no_overflow unique_labels := by rw [labels_substProg]; exact Host.layout.unique_labels } gotSlot := Host.gotSlot
  ```
- `RefinementStep1For` (KrakenRefinement/Headline/Step1.lean)
  ```lean
  -- old
  def RefinementStep1For (E : Encoder) (S : Instr → Prop) : Prop := ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState) (post : MachineState → Prop), ProgIn S Host.prog → Encodable E hints → StackDiscipline Host.prog → (∀ s', post s' → CanonSucc s') → DomMargin s.data.dmem → StackNear s.data → R E hints s σ → Eventually (step1 Host.exe) post s → ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  -- new
  def RefinementStep1For (E : Encoder) (S : Instr → Prop) : Prop := ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState) (post : MachineState → Prop), ProgIn S Host.prog → Encodable E hints → StackDiscipline Host.prog → (∀ s', post s' → CanonSucc s') → DomMargin s.data.dmem → StackNear s.data → R E hints s σ → Eventually (step1 Host.exe Host.gotSlot) post s → ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
  ```
- `KindPost` (KrakenRefinement/Lift/Kinds.lean)
  ```lean
  -- old
  def KindPost (k : Nat) (d : MachineData) : RspKind → MachineState → Prop | .keep, s' => s'.pc = fallOf k ∧ Keep d s'.data | .branch l, s' => (s'.pc = fallOf k ∨ s'.pc = Labels.label l) ∧ Keep d s'.data | .jmp l, s' => s'.pc = Labels.label l ∧ Keep d s'.data | .push, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem | .pop, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8 | .call, s' => DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem | .ret, s' => DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8 | .subRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - n.toBitVec | .addRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d + n.toBitVec | .access j, s' => s'.pc = fallOf k ∧ Keep d s'.data ∧ rspOf d + j.toBitVec ∈ d.dmem | .other, _ => True
  -- new
  def KindPost (k : Nat) (d : MachineData) : RspKind → MachineState → Prop | .keep, s' => s'.pc = fallOf k ∧ Keep d s'.data | .branch l, s' => (s'.pc = fallOf k ∨ s'.pc = label! l) ∧ Keep d s'.data | .jmp l, s' => s'.pc = label! l ∧ Keep d s'.data | .push, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem | .pop, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8 | .call, s' => DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem | .ret, s' => DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8 | .subRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - n.toBitVec | .addRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d + n.toBitVec | .access j, s' => s'.pc = fallOf k ∧ Keep d s'.data ∧ rspOf d + j.toBitVec ∈ d.dmem | .other, _ => True
  ```
- `LiftInv` (KrakenRefinement/Lift/Step1.lean)
  ```lean
  -- old
  def LiftInv (post : MachineState → Prop) (m₀ : DataMem) (s : MachineState) : Prop := Eventually (step1 Host.exe) post s ∧ (∀ a, a ∈ s.data.dmem ↔ a ∈ m₀) ∧ (post s ∨ (StackTop s.data ∧ (AtSub s → StackNear s.data)))
  -- new
  def LiftInv (post : MachineState → Prop) (m₀ : DataMem) (s : MachineState) : Prop := Eventually (step1 Host.exe Host.gotSlot) post s ∧ (∀ a, a ∈ s.data.dmem ↔ a ∈ m₀) ∧ (post s ∨ (StackTop s.data ∧ (AtSub s → StackNear s.data)))
  ```
- `finalizeHost` (KrakenRefinement/Programs/EncFinalize.lean)
  ```lean
  -- old
  @[instance_reducible] def finalizeHost : Host := finalizeFn.host finalize_noWrap
  -- new
  @[instance_reducible] def finalizeHost : Host := finalizeFn.host finalize_wf
  ```
- `keccakFHost` (KrakenRefinement/Programs/EncKeccakF.lean)
  ```lean
  -- old
  @[instance_reducible] def keccakFHost : Host := keccakFFn.host keccakF_noWrap
  -- new
  @[instance_reducible] def keccakFHost : Host := keccakFFn.host keccakF_wf
  ```
- `layerReadHost` (KrakenRefinement/Programs/EncLayerRead.lean)
  ```lean
  -- old
  @[instance_reducible] def layerReadHost : Host := layerReadFn.host layerRead_noWrap
  -- new
  @[instance_reducible] def layerReadHost : Host := layerReadFn.host layerRead_wf
  ```
- `memcpyHost` (KrakenRefinement/Programs/EncMemcpy.lean)
  ```lean
  -- old
  @[instance_reducible] def memcpyHost : Host := memcpyFn.host memcpy_noWrap
  -- new
  @[instance_reducible] def memcpyHost : Host := memcpyFn.host memcpy_wf
  ```
- `memsetHost` (KrakenRefinement/Programs/EncMemset.lean)
  ```lean
  -- old
  @[instance_reducible] def memsetHost : Host := memsetFn.host memset_noWrap
  -- new
  @[instance_reducible] def memsetHost : Host := memsetFn.host memset_wf
  ```
- `updateHost` (KrakenRefinement/Programs/EncUpdate.lean)
  ```lean
  -- old
  @[instance_reducible] def updateHost : Host := updateFn.host update_noWrap
  -- new
  @[instance_reducible] def updateHost : Host := updateFn.host update_wf
  ```
- `instance : Decidable f.WF` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  instance : Decidable f.NoWrap := inferInstanceAs (Decidable (_ < _))
  -- new
  instance : Decidable f.WF := inferInstanceAs (Decidable (_ ∧ _))
  ```
- `host` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  abbrev host (h : f.NoWrap) : Host := f.toImage.host h
  -- new
  abbrev host (h : f.WF) : Host := f.toImage.host h
  ```
- `labelAddr` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  def labelAddr (l : Label) : Int64 → List (Kraken.Sized Directive) → Int64 | _, [] => -1 | a, c :: cs => match c.directive with | .label l' => if l' = l then a else labelAddr l (a + .ofNat c.size) cs | _ => labelAddr l (a + .ofNat c.size) cs
  -- new
  def labelAddr (l : Label) : Int64 → List (Kraken.Sized Directive) → Option Int64 | _, [] => none | a, c :: cs => match c.directive with | .label l' => if l' = l then some a else labelAddr l (a + .ofNat c.size) cs | _ => labelAddr l (a + .ofNat c.size) cs
  ```
- `layout` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  abbrev layout : Layout := f.toImage.layout
  -- new
  abbrev layout : Kraken.Layout f.toImage.prog := f.toImage.layout
  ```
- `slots` (KrakenRefinement/Programs/Layout.lean)
  ```lean
  -- old
  def slots (l : Label) : Int64 := .ofNat ((f.got.lookup l).getD 0)
  -- new
  def slots (l : Label) : Option Int64 := some (.ofNat ((f.got.lookup l).getD 0))
  ```
- `sixHost` (KrakenRefinement/Programs/Six.lean)
  ```lean
  -- old
  @[instance_reducible] def sixHost : Host := sixImage.host six_noWrap
  -- new
  @[instance_reducible] def sixHost : Host := sixImage.host six_wf
  ```
- `finalizeHost` (KrakenRefinement/Programs3a20/EncFinalize.lean)
  ```lean
  -- old
  @[instance_reducible] def finalizeHost : Host := finalizeFn.host finalize_noWrap
  -- new
  @[instance_reducible] def finalizeHost : Host := finalizeFn.host finalize_wf
  ```
- `keccakFHost` (KrakenRefinement/Programs3a20/EncKeccakF.lean)
  ```lean
  -- old
  @[instance_reducible] def keccakFHost : Host := keccakFFn.host keccakF_noWrap
  -- new
  @[instance_reducible] def keccakFHost : Host := keccakFFn.host keccakF_wf
  ```
- `memcpyHost` (KrakenRefinement/Programs3a20/EncMemcpy.lean)
  ```lean
  -- old
  @[instance_reducible] def memcpyHost : Host := memcpyFn.host memcpy_noWrap
  -- new
  @[instance_reducible] def memcpyHost : Host := memcpyFn.host memcpy_wf
  ```
- `memsetHost` (KrakenRefinement/Programs3a20/EncMemset.lean)
  ```lean
  -- old
  @[instance_reducible] def memsetHost : Host := memsetFn.host memset_noWrap
  -- new
  @[instance_reducible] def memsetHost : Host := memsetFn.host memset_wf
  ```
- `updateHost` (KrakenRefinement/Programs3a20/EncUpdate.lean)
  ```lean
  -- old
  @[instance_reducible] def updateHost : Host := updateFn.host update_noWrap
  -- new
  @[instance_reducible] def updateHost : Host := updateFn.host update_wf
  ```
- `xmssVerifyHost` (KrakenRefinement/Programs3a20/EncXmssVerify.lean)
  ```lean
  -- old
  @[instance_reducible] def xmssVerifyHost : Host := xmssVerifyFn.host xmssVerify_noWrap
  -- new
  @[instance_reducible] def xmssVerifyHost : Host := xmssVerifyFn.host xmssVerify_wf
  ```
- `verifyHost` (KrakenRefinement/Programs3a20/Verify.lean)
  ```lean
  -- old
  @[instance_reducible] def verifyHost : Host := verifyImage.host verify_noWrap
  -- new
  @[instance_reducible] def verifyHost : Host := verifyImage.host verify_wf
  ```
- `MemShape` (KrakenRefinement/Sim/Bridge/Mov.lean)
  ```lean
  -- old
  def MemShape (L : Labels) (a : Int64) (pre : List UInt8) (r b : Reg64) (e : ConstExpr) (bs : List UInt8) : Prop := let v := (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt (bs = pre ++ Enc.modrm 0 (Enc.regNum r) (rmOf b) :: sibOf b ∧ v = 0 ∧ Enc.regNum b % 8 ≠ 5) ∨ (bs = pre ++ Enc.modrm 1 (Enc.regNum r) (rmOf b) :: (sibOf b ++ Enc.leBytes v 1) ∧ Enc.inS 8 v) ∨ (bs = pre ++ Enc.modrm 2 (Enc.regNum r) (rmOf b) :: (sibOf b ++ Enc.leBytes v 4) ∧ Enc.inS 32 v)
  -- new
  def MemShape (L : Labels) (a : Int64) (pre : List UInt8) (r b : Reg64) (e : ConstExpr) (bs : List UInt8) : Prop := let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt (bs = pre ++ Enc.modrm 0 (Enc.regNum r) (rmOf b) :: sibOf b ∧ v = 0 ∧ Enc.regNum b % 8 ≠ 5) ∨ (bs = pre ++ Enc.modrm 1 (Enc.regNum r) (rmOf b) :: (sibOf b ++ Enc.leBytes v 1) ∧ Enc.inS 8 v) ∨ (bs = pre ++ Enc.modrm 2 (Enc.regNum r) (rmOf b) :: (sibOf b ++ Enc.leBytes v 4) ∧ Enc.inS 32 v)
  ```
- `MemShapeIdx` (KrakenRefinement/Sim/Bridge/MovIdx.lean)
  ```lean
  -- old
  def MemShapeIdx (L : Labels) (a : Int64) (pre : List UInt8) (r b x : Reg64) (s : Width) (e : ConstExpr) (bs : List UInt8) : Prop := let v := (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt (bs = pre ++ [Enc.modrm 0 (Enc.regNum r) 4, sibIdx s x b] ∧ v = 0 ∧ Enc.regNum b % 8 ≠ 5) ∨ (bs = pre ++ Enc.modrm 1 (Enc.regNum r) 4 :: sibIdx s x b :: Enc.leBytes v 1 ∧ Enc.inS 8 v) ∨ (bs = pre ++ Enc.modrm 2 (Enc.regNum r) 4 :: sibIdx s x b :: Enc.leBytes v 4 ∧ Enc.inS 32 v)
  -- new
  def MemShapeIdx (L : Labels) (a : Int64) (pre : List UInt8) (r b x : Reg64) (s : Width) (e : ConstExpr) (bs : List UInt8) : Prop := let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt (bs = pre ++ [Enc.modrm 0 (Enc.regNum r) 4, sibIdx s x b] ∧ v = 0 ∧ Enc.regNum b % 8 ≠ 5) ∨ (bs = pre ++ Enc.modrm 1 (Enc.regNum r) 4 :: sibIdx s x b :: Enc.leBytes v 1 ∧ Enc.inS 8 v) ∨ (bs = pre ++ Enc.modrm 2 (Enc.regNum r) 4 :: sibIdx s x b :: Enc.leBytes v 4 ∧ Enc.inS 32 v)
  ```
- `cvOf` (KrakenRefinement/Sim/Forms/Addr32/MovMI.lean)
  ```lean
  -- old
  abbrev cvOf [Host] (c : ConstExpr) (k n : Nat) : Int64 := c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat n⟩
  -- new
  abbrev cvOf [Host] (c : ConstExpr) (k n : Nat) : Int64 := c.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat n⟩
  ```
- `immK32` (KrakenRefinement/Sim/Forms/AluImm/AluRI32.lean)
  ```lean
  -- old
  abbrev immK32 (e : ConstExpr) : BitVec 32 := (e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 32
  -- new
  abbrev immK32 (e : ConstExpr) : BitVec 32 := (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 32
  ```
- `immK` (KrakenRefinement/Sim/Forms/AluImm/AluRI64.lean)
  ```lean
  -- old
  abbrev immK (e : ConstExpr) : BitVec 64 := (e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64
  -- new
  abbrev immK (e : ConstExpr) : BitVec 64 := (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64
  ```
- `immK8` (KrakenRefinement/Sim/Forms/AluImm/AluRI8.lean)
  ```lean
  -- old
  abbrev immK8 (e : ConstExpr) : BitVec 8 := (e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 8
  -- new
  abbrev immK8 (e : ConstExpr) : BitVec 8 := (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 8
  ```
- `immBit` (KrakenRefinement/Sim/Forms/Bt/Forms.lean)
  ```lean
  -- old
  abbrev immBit (e : ConstExpr) (n : Nat) : Nat := ((e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.setWidth 8).toNat % n
  -- new
  abbrev immBit (e : ConstExpr) (n : Nat) : Nat := ((e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.setWidth 8).toNat % n
  ```
- `CShape` (KrakenRefinement/Sim/Forms/NarrowMem/Enc.lean)
  ```lean
  -- old
  def CShape (L : Labels) (a : Int64) (P : List UInt8) (rg rm : Nat) (S : List UInt8) (z : Prop) (e : ConstExpr) (T : List UInt8) (bs : List UInt8) : Prop := let v := (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt (bs = P ++ Enc.modrm 0 rg rm :: (S ++ T) ∧ v = 0 ∧ z) ∨ (bs = P ++ Enc.modrm 1 rg rm :: (S ++ (Enc.leBytes v 1 ++ T)) ∧ Enc.inS 8 v) ∨ (bs = P ++ Enc.modrm 2 rg rm :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ Enc.inS 32 v)
  -- new
  def CShape (L : Labels) (a : Int64) (P : List UInt8) (rg rm : Nat) (S : List UInt8) (z : Prop) (e : ConstExpr) (T : List UInt8) (bs : List UInt8) : Prop := let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt (bs = P ++ Enc.modrm 0 rg rm :: (S ++ T) ∧ v = 0 ∧ z) ∨ (bs = P ++ Enc.modrm 1 rg rm :: (S ++ (Enc.leBytes v 1 ++ T)) ∧ Enc.inS 8 v) ∨ (bs = P ++ Enc.modrm 2 rg rm :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ Enc.inS 32 v)
  ```
- `pieceRes` (KrakenRefinement/Sim/Forms/NarrowMem/Enc.lean)
  ```lean
  -- old
  def pieceRes (L : Labels) (p : Std.Rco Int64) : Enc.Piece → Option (List UInt8) | .lit b => some [b] | .num e n ok => let v := (@ConstExpr.interp L e p).toInt if ok v then some (Enc.leBytes v n) else none
  -- new
  def pieceRes (L : Labels) (p : Std.Rco Int64) : Enc.Piece → Option (List UInt8) | .lit b => some [b] | .num e n ok => let v := (@ConstExpr.interp! L e p).toInt if ok v then some (Enc.leBytes v n) else none
  ```
- `immV` (KrakenRefinement/Sim/Forms/NarrowRI/Enc.lean)
  ```lean
  -- old
  abbrev immV (L : Labels) (a : Int64) (bs : List UInt8) (e : ConstExpr) : Int := (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
  -- new
  abbrev immV (L : Labels) (a : Int64) (bs : List UInt8) (e : ConstExpr) : Int := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
  ```
- `immK` (KrakenRefinement/Sim/Forms/NarrowRI/Kraken.lean)
  ```lean
  -- old
  abbrev immK (k : Nat) (n : Nat) (e : ConstExpr) : BitVec n := (e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate n
  -- new
  abbrev immK (k : Nat) (n : Nat) (e : ConstExpr) : BitVec n := (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate n
  ```
- `immByte` (KrakenRefinement/Sim/Forms/Sse/Arith.lean)
  ```lean
  -- old
  abbrev immByte (e : ConstExpr) : BitVec 8 := (e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.take 8
  -- new
  abbrev immByte (e : ConstExpr) : BitVec 8 := (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.take 8
  ```
- `pilotHost` (KrakenRefinement/Sim/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def pilotHost : Host where prog := pilotProg layout := pilotLayout gotSlot _ := 0 addr_determines_offset j k h := by simp only [Kraken.Executable.addrOf, pilot_sizeBefore] at h ⊢ have : (pilotLayout.apply pilotProg).startAddr = 0x401000 := rfl rw [this] at h have c6 : ∀ x, min x 6 = 0 ∨ min x 6 = 1 ∨ min x 6 = 2 ∨ min x 6 = 3 ∨ min x 6 = 4 ∨ min x 6 = 5 ∨ min x 6 = 6 := by omega obtain h1 | h1 | h1 | h1 | h1 | h1 | h1 := c6 j all_goals obtain h2 | h2 | h2 | h2 | h2 | h2 | h2 := c6 k all_goals rw [h1, h2] at h ⊢ all_goals first | rfl | (revert h; decide)
  -- new
  @[instance_reducible] def pilotHost : Host where prog := pilotProg layout := { pilotLayout with no_overflow := by decide, unique_labels := by decide } gotSlot _ := some 0
  ```
- `pilotLabels` (KrakenRefinement/Sim/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def pilotLabels : Labels := ⟨fun l => if l = "l" then 0x401015 else -1, fun _ => 0⟩
  -- new
  @[instance_reducible] def pilotLabels : Labels := ⟨fun l => if l = "l" then some 0x401015 else none, fun _ => some 0⟩
  ```
- `pilotLayout` (KrakenRefinement/Sim/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def pilotLayout : Layout where start := 0x401000 instrSize := pilotSize instrSize_pos i := by unfold pilotSize; split <;> decide
  -- new
  @[instance_reducible] def pilotLayout : Kraken.Layout pilotProg where start := 0x401000 instrSize := pilotSize instrSize_pos i := by unfold pilotSize; split <;> decide
  ```
- `bothMentioned` (KrakenRefinement/Smoke.lean)
  ```lean
  -- old
  def bothMentioned [Layout] [Labels] (e : Executable) (post : MachineState → Prop) (s : MachineState) : Prop := Eventually (step1 e) post s → ∀ (cs : ChoiceSource) (σ : SequentialState RegisterType cs), modelStepOk cs σ
  -- new
  def bothMentioned (e : Executable) (gotSlot : Label → Option Int64) (post : MachineState → Prop) (s : MachineState) : Prop := Eventually (step1 e gotSlot) post s → ∀ (cs : ChoiceSource) (σ : SequentialState RegisterType cs), modelStepOk cs σ
  ```
- `step1C` (KrakenRefinement/Statement/Defs.lean)
  ```lean
  -- old
  def step1C (s : MachineState) (Q : MachineState → Prop) : Prop := step1 Host.exe s (fun s' => Q s' ∧ CanonSucc s')
  -- new
  def step1C (s : MachineState) (Q : MachineState → Prop) : Prop := step1 Host.exe Host.gotSlot s (fun s' => Q s' ∧ CanonSucc s')
  ```
- `Step1ConjStatement` (KrakenRefinement/Statement/Main.lean)
  ```lean
  -- old
  def Step1ConjStatement : Prop := ∀ [Layout] [Labels] (e : Executable) (s : MachineState) (Q Q' : MachineState → Prop), step1 e s Q → step1 e s Q' → step1 e s (fun x => Q x ∧ Q' x)
  -- new
  def Step1ConjStatement : Prop := ∀ (e : Executable) (gotSlot : Label → Option Int64) (s : MachineState) (Q Q' : MachineState → Prop), step1 e gotSlot s Q → step1 e gotSlot s Q' → step1 e gotSlot s (fun x => Q x ∧ Q' x)
  ```
- `Reach` (KrakenRefinement/Statement/RedZone.lean)
  ```lean
  -- old
  def Reach (t s' : MachineState) : Prop := step1 Host.exe t (fun _ => True) ∧ ¬ step1 Host.exe t (· ≠ s')
  -- new
  def Reach (t s' : MachineState) : Prop := step1 Host.exe Host.gotSlot t (fun _ => True) ∧ ¬ step1 Host.exe Host.gotSlot t (· ≠ s')
  ```
- `leafHost` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def leafHost : Host where prog := leafProg layout := leafLayout gotSlot _ := 0 addr_determines_offset j k h := by simp only [Kraken.Executable.addrOf, leaf_sizeBefore] at h ⊢ have : (leafLayout.apply leafProg).startAddr = 0x401000 := rfl rw [this] at h obtain h1 | h1 | h1 | h1 : min j 3 = 0 ∨ min j 3 = 1 ∨ min j 3 = 2 ∨ min j 3 = 3 := by omega all_goals obtain h2 | h2 | h2 | h2 : min k 3 = 0 ∨ min k 3 = 1 ∨ min k 3 = 2 ∨ min k 3 = 3 := by omega all_goals rw [h1, h2] at h ⊢ all_goals first | rfl | (revert h; decide)
  -- new
  @[instance_reducible] def leafHost : Host where prog := leafProg layout := { leafLayout leafProg with no_overflow := by decide, unique_labels := by decide } gotSlot _ := some 0
  ```
- `leafLayout` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def leafLayout : Layout where start := 0x401000 instrSize _ := 1 instrSize_pos _ := Nat.one_pos
  -- new
  @[instance_reducible] def leafLayout (p : Program) : Layout p where start := 0x401000 instrSize _ := 1 instrSize_pos _ := Nat.one_pos
  ```
- `popHost` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def popHost : Host where prog := [.instr (.regular .W64 .W64 (.pop (.reg (.low .rsp .W64))))] layout := popLayout gotSlot _ := 0 addr_determines_offset j k h := by have hs : ∀ j, (popLayout.apply [.instr (.regular .W64 .W64 (.pop (.reg (.low .rsp .W64))))]).sizeBefore j = min j 1 := by intro j match j with | 0 => rfl | n + 1 => simp [Kraken.Executable.sizeBefore, Kraken.Layout.apply, List.take_of_length_le, Kraken.Layout.size]; rfl simp only [Kraken.Executable.addrOf, hs] at h ⊢ obtain h1 | h1 : min j 1 = 0 ∨ min j 1 = 1 := by omega all_goals obtain h2 | h2 : min k 1 = 0 ∨ min k 1 = 1 := by omega all_goals rw [h1, h2] at h ⊢ all_goals first | rfl | (revert h; decide)
  -- new
  @[instance_reducible] def popHost : Host where prog := popProg layout := { leafLayout popProg with no_overflow := by decide, unique_labels := by decide } gotSlot _ := some 0
  ```
- `rzHost` (KrakenRefinement/Statement/Witness.lean)
  ```lean
  -- old
  @[instance_reducible] def rzHost (D : Int64) : Host where prog := rzProg D layout := leafLayout gotSlot _ := 0 addr_determines_offset j k h := by simp only [Kraken.Executable.addrOf, rz_sizeBefore] at h ⊢ have : (leafLayout.apply (rzProg D)).startAddr = 0x401000 := rfl rw [this] at h obtain h1 | h1 | h1 : min j 2 = 0 ∨ min j 2 = 1 ∨ min j 2 = 2 := by omega all_goals obtain h2 | h2 | h2 : min k 2 = 0 ∨ min k 2 = 1 ∨ min k 2 = 2 := by omega all_goals rw [h1, h2] at h ⊢ all_goals first | rfl | (revert h; decide)
  -- new
  @[instance_reducible] def rzHost (D : Int64) : Host where prog := rzProg D layout := { leafLayout (rzProg D) with no_overflow := by simp only [Kraken.Program.size, rzProg, Kraken.Layout.size] exact (by decide : 1 + 1 < 2 ^ 64) unique_labels := by simp [rzProg, Kraken.Program.labels] } gotSlot _ := some 0
  ```
