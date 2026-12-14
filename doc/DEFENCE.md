# Defence: design document for the Kraken ↔ x86isa refinement (round 0)

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../README.md).

**Historical record.** This is the reviewer-facing defence of the first version of
[DESIGN.md](DESIGN.md), with the amendments of its three review rounds. Paths below are those of
the machine it was written on. DESIGN.md states the design as it now stands; its decision log
(§8.1) lists every change made after it.

Artifact: `/home/devops/riscv-fuzz/kraken-refinement/doc/DESIGN.md` (new, uncommitted). No Lean
was compiled; every Lean block in the design is marked "sketch, not compiled". Nothing outside
`doc/` and this file was edited (the fork files in `doc/evidence/fork/` are read-only copies fetched with
`gh api repos/kevaundray/kraken/contents/<f>?ref=6930e39c…`).

## Decisions

### D1. The encoder is out of the TCB of `step_sim` and of the end-to-end claim; it is in the TCB only of claims about assembly *text* (DESIGN §4.3).
- **Why**: R names `encode(p)`; `step_sim` is then a theorem about those bytes, so a wrong
  encoder makes `step_sim` unprovable, not false. A wrong encoder that matches a wrong Kraken
  semantics masks the bug *for the text*, but the per-binary byte check against the ELF makes
  the theorem apply to the shipped bytes regardless.
- **Rejected**: (B) R over raw bytes + decoder relation (proof must cover every admitted
  pattern; a restrictive decoder is an encoder); (C) trust the assembler (no general theorem,
  three more trusted tools).
- **Claims**: (i) no definition in R other than `encode`, `Hint`, and the image loader concerns
  bytes; (ii) under (A) parser, rustc, assembler, linker, `compare.py`, `elf_witness.py` are not
  in the end-to-end TCB; (iii) the encoder *is* in the TCB for "Kraken's semantics of the
  syntax `add` is right".
- **Evidence**: reasoning in §4.3 steps 1-5; leanVM's current chain trusts printer, clang and
  `compare.py` (leanVM's `formal/lean_sig_asm/rustc/ingest/faithful.sh` header, lines 1-11).
- **Refutable by**: exhibiting an encoder bug that makes `step_sim` *provable and false w.r.t.
  the shipped ELF* despite the byte check.

### D2. Encoder with per-instruction `Hint`s, theorem `∀ hints` (§4.3).
- **Why**: byte equality with LLVM MC output requires reproducing its choices (ModRM direction,
  imm width, rel8/rel32, NOP padding); hints make those a free parameter, supplied by an
  untrusted tool and checked by equality.
- **Rejected**: a single canonical encoding (would fail on real binaries whenever LLVM picks
  another form).
- **Claims**: hints cannot weaken the theorem, because it is universally quantified over them.
- **Evidence**: none run; design reasoning.

### D3. `univChoice` (one-line edit of `SailM`) instead of making `SailM` generic over `ChoiceSource` (§4.1 E1).
- **Why**: same strength (R leaves `choiceState` free, so every oracle = every resolution of
  every undefined value), one-line edit instead of changing signatures across 112,217 lines.
- **Rejected**: generic `c` (settled decision 3) — large edit, slower elaboration.
- **Claims**: `SailM`/`SailME` abbreviations are at `lean/Out/Defs.lean:351-352`; `SpecializationV1.lean`
  re-exports `undefined_*` via `PreSail` (`:14-22`), so they follow the abbreviation; undefined
  flags go through `choose .nat` (`RegisterReadersAndWriters.lean:352-360`).
- **Evidence**: `grep -n "abbrev SailM" lean/Out/*.lean` → `Defs.lean:351`; read `undef_flg` chain.
- **Not done**: transfer lemma from `univChoice` to arbitrary `c`; no build with the edit.
- **This deviates from a settled decision; flagged as Q2 for the user.**

### D4. Add `Frame s σ σ'` to the conclusion of `step_sim`/`refinement` (§3.6).
- **Why**: R is pointwise, so an x86 write outside `dom dmem` is invisible; a Kraken bug that
  under-reports a store footprint (or an extra register write) would go undetected, and leanVM's
  confinement theorems would not transfer.
- **Rejected**: R alone (accepted sketch).
- **Claims**: provable whenever Kraken is right, because Kraken stores only into `dom dmem`
  (`Semantics.lean:451-456`, store requires `loadInt` success).
- **Evidence**: code reading only.
- **Deviation from the accepted sketch; flagged as Q1/R9.**

### D5. `UserMode64` pins control state (ctrs, EFER = `msrs[0]`, segment attrs/selectors) to a fixed harness state `userInit`; requires every register present (§3.5).
- **Why**: per-bit pins risk missing dependencies (CR0.EM/TS, CR4.OSXSAVE, CS.D/L); `readReg`
  throws `Unreachable` on an absent register (`ConcurrencyInterfaceV1.lean:173-176`); EFER is
  `msrs[0]` (`Out/Main.lean:41-45`), so "MSRs free" must exclude it.
- **Claims**: a general "every `.ok` step preserves UserMode64" lemma is false (POPF:
  `Out/PushAndPop.lean:285`); Kraken has no `popf` (`Kraken/X64/Syntax.lean:189-246`).
- **Evidence**: `grep -nE "popf|..." Kraken/X64/Syntax.lean` (no popf); the Operation list printed.
- **Deviation**: the context said "CR4 0x600; 64-bit mode"; this pins more. Flagged Q4.

### D6. R's code clause requires the address *one past* each instruction to be canonical (§3.4).
- **Why**: `add_to_iptr` model-errors on a non-canonical next RIP (`DecodingAndSpecUtils.lean:63-70`),
  while Kraken succeeds.
- **Refutable by**: showing the final next-RIP is not computed via `add_to_iptr`.

### D7. `memKey a = a.toNat % 2^48`; canonical dmem keys (§1.2, §3.4).
- **Evidence**: `rb`/`wb` at `Prelude.lean:1057-1106`; key `zeroExtend lin_addr 52` with
  `lin_addr = mask_signed 48 addr + offset`; `memi` → `read_ram … addr.toNat`
  (`ConcurrencyInterfaceV1.lean:280-282`); `IntRange` is inclusive (`IntRange.lean:1,11`), so the
  loop covers all `n` bytes.
- **Claim (inferred, not proved)**: wrap at `2^64` agrees on both sides for canonical bytes.

### D8. Success = `.ok`; ms/fault preserved trivially (§1.2).
- **Evidence**: `grep -rn "ms_reg\|fault_reg" lean/Out/*.lean | grep -v readReg` → only
  `Defs.lean:294-295,338-339`; all model errors/faults are `sailThrow` (`Prelude.lean:48-56`);
  `grep -n sailThrow lean/Out/*.lean` lists 8 sites, all throws. `x86_fetch_decode_execute`
  is a no-op when ms/fault are set (`Step.lean:12552-12553`), hence they stay pinned in R.

### D9. Statements frozen as `Prop` definitions in `Statement/` (§2.2).
- **Why**: lands statements with no `sorry`, makes later edits visible diffs.

### D10. `Supported` frozen as the target intersection; progress via per-family lemmas (§2.3).
- **Why**: a `Supported` that grows with proofs makes the frozen statement a moving target.

### D11. Toolchain leaning: fork `6930e39c` + Lean v4.36.0 (§6.2), PENDING TOOLCHAIN.
- **Evidence**: fork `Layout` not program-indexed (`doc/evidence/fork/Layout-fork.lean:40-43`), total
  `Labels` with `gotSlot`, unresolved = `-1` (`Semantics-fork.lean:467-470, 1078-1081`), no
  `resolve_label` in the fork's `Effects.All`; leanVM requires the fork
  (`formal/lean_sig_asm/lakefile.toml`, `[[require]] Kraken … rev = "6930e39c…"`).

### D12. No `bv_decide`/`native_decide` (§6.3).
- **Why**: both depend on `Lean.ofReduceBool` (extra axiom). leanVM PR #989 body: "bv_decide
  blocking in escape-scan.py".

## Findings made while designing (for the reviewers to check)
- **F1 (unverified, R5)**: possible layout drift in leanVM's ELF witness after zero-byte `.align`
  (`elf_witness.py:42-70` merges NOP runs; `instrSizeList`/`instrByteLen` use `max 1 s`;
  PR #992 body mentions zero-byte `.align 16` in `xmss_verify` and `wots_leaf`). Needs a run.
- **F2**: the regenerated model's translator is uncommitted (`git -C sail-x86-from-acl2 status`
  shows modified translator files) — not reproducible from a pin (R10).
- **F3**: upstream Kraken's `.nopalign` cannot have size 0 (`instrSize_pos`, `Layout.lean:47-50`).

## Not done
- No Lean compiled; no `lake build`. Names like `gpr`, `RegMm.ofFin`, `userInit`, `toX`,
  `ctxAt`, `codeBytes` are proposed, not existing.
- Did not re-read the model's string (`rep`) code; the one-iteration-per-step claim is from CONTEXT.md.
- Did not check which `ctrs` index is XCR0, nor x86isa's CPL handling in app-view.
- Did not verify decoder look-ahead behaviour (R8).
- §5 results and §6.2 decision are placeholders for CORPUS / SATISFIABILITY / TOOLCHAIN.

## Known risks (where to look hardest)
- D3 and D4 depart from settled/accepted choices.
- §3.4 wrap-around agreement is inferred from code reading only.
- §4.3 step 3-4: is there any path by which a byte-equal ELF still differs from what the theorem
  is about (e.g. load-time relocations in `.text`, PIE bias)? I claim the image loader must model
  load-time relocations and that leanVM's checker rejects text relocations, but I did not verify
  the latter in `check-linked-elf.py`.

---

# Amendments, round 1

DESIGN.md has been rewritten as round 1. The round-0 text is kept at `doc/evidence/fix-r1/DESIGN-r0.md`.
The sections above are left as written. Where round 1 supersedes them, the list at the end of
this section says so. "§" refers to round-1 DESIGN.md.

**Counts:**
- fixed: 32;
- rebutted: 1 (A-6, moot);
- deferred: 7. Six of them are user decisions on which the design takes my recommendation as
  provisional (A-1, C-1, A-4, B-1, B-5, D-6). One is outside my edit scope (B-3, remainder).

## Review A (statements and R)
- **A-1: deferred, DECISION NEEDED (user), D-A.** The finding is accepted: step_sim is false as
  written for non-canonical ret, call, jmp, push and pop targets. Provisionally, the statement
  uses `step1C`, which adds `CanonSucc` to the Kraken postcondition (§2.1, §2.5). The design
  recommends (c), fixing Kraken, as the end state, with (a) as the interim. This is issue I-1
  (§7). SATISFIABILITY exercised no non-canonical target, so this is still not shown by
  execution, and §5.5 proposes a test.
- **A-2: fixed.** `SameDom s s'` is now in the conclusions of `StepSimFor`/`RefinementFor`
  (§2.2). Frame composes through it. `R_determines` takes it as a hypothesis.
- **A-3: fixed.** The statements are now fork-shaped (`[Host]`, `step1 Host.exe`, total
  `Labels`, unknown label = -1) (§2.1–2.2, §1.1).
- **A-4: deferred, DECISION NEEDED (user), D-B** (together with B-1). Accepted: a zero-byte
  align makes `Encodable` unsatisfiable. Options, cost and a recommendation, (i), are in §8. The
  erase-and-transfer option is shown to be infeasible, because label and return addresses
  shift. CORPUS counts 32 aligns in the signatures and about 1,058 in the verifier (§5.4).
- **A-5: fixed.** `Supported`/`SupportedTarget`/`Form` (§3.8), `Frame` (§3.1), `FlagsAgree`
  (§3.1), `CodeFits` (§3.1), and the literal `userInit` with CPL 3 (§3.3).
- **A-6: rebutted (moot).** There is no `univChoice` abbreviation any more. T2 makes the model
  generic over `[SailChoice]`, and the theorem is ∀ choice source (§1.2, §2.1; TOOLCHAIN.md
  §2). The `rfl` recovery at the trivial source is tested.
- **A-7: fixed.** The extra hypotheses (canonical `dmem`, code disjoint from data, the stack not
  ending at 2^47, canonical `retAddr`, `Eventually step1C`) are listed in §3.6, and guard G2
  witnesses each of them.
- **A-8: fixed.** The `rep` code has been read: count + 1 steps (§1.2, §2.4,
  `String0.lean:50-56, 88-94`). This agrees with SATISFIABILITY: `rep movsb` with rcx = 5 took
  6 steps (§5.5). The address-size-32 case cannot be encoded, because Kraken's `AddrExpr` has
  no address-size override. That is *inferred* from `Syntax.lean:134-138`.

## Review B (trust chain and encoder)
- **B-1: deferred, DECISION NEEDED (user), D-B.** The finding is recorded as issue I-2 (§7),
  with what is confirmed (by code reading and an assembler listing) and what is not (no LLVM
  run).
- **B-2: fixed (inventory); re-check deferred to M1.** §4.4 has the full hand-written Sail
  inventory, the Python-side semantics, and the semantic assumptions. Each item is re-checked
  in the T1/T2 gates.
- **B-3: partly fixed, rest deferred (outside scope).**
  - Fixed by TOOLCHAIN: the vendored post-processed model is committed (`fc9cfe4`),
    `PROVENANCE` records hashes, and a fresh import is byte-identical.
  - Still open: the translator edits in `sail-x86-from-acl2` are uncommitted. I may not edit
    that repository. This is in the §4.4 "missing" list and in M1.
  - The risk was re-ranked (§8).
- **B-4: fixed.** The Claim E TCB is in §4.2: ELF transcription, loader, process idealisation,
  data check, composition glue, the leanVM statement. §0 and §4.2 say that the tools leave the
  TCB only once M7 exists.
- **B-5: deferred, DECISION NEEDED (user), D-C** (load bias). Recommendation: check at the
  leanVM `--load-bias` first (b), then do the bias-generic check (a) (§4.5, §8).
- **B-6: fixed.** Claim G and Claim E are split. The encoder is outside the TCB of both, but in
  the TCB of "text meaning". Gate G-enc tests the encoder against assemblers (§4.3).
- **B-7: fixed.** `size` is checked and is never used to choose a form. The "LLVM MC default"
  claim is folded into G-enc (§4.3).
- **B-8: fixed.** The byte check covers `.instr` directives. Trap `.byteArray` entries, rodata
  and GOT are covered by the data check, not by `CodeAt` (§3.2, §4.5).
- **B-9: fixed.** The only catch, `Main.lean:106`, is cited. It is outside the cone of
  `x86_fetch_decode_execute`, which is what the statement uses (§1.2, §2.1).
- **B-10: fixed.** (a) The label changed from US to FA. (b) Moot via T2. (c) The T1/T2 gates
  now have pass criteria (§4.4).

## Review C (fidelity)
- **C-1: deferred, DECISION NEEDED (user), D-A.** Same finding as A-1, with the same
  disposition.
- **C-2: fixed.** `Effects.All` is at `X64/OmniSemantics.lean:15-27` and `step1` at `:74-76`.
  The cause was two files catted together.
- **C-3: fixed.** count + 1 (see A-8). Confirmed by execution (§5.5).
- **C-4: fixed.** `userInit` is now a literal table (CR0, CR4, EFER, segment selectors with
  CPL 3, CS.L, rflags 0x202, the 8 Booleans) (§3.3).
- **C-5: fixed.** Reworded: `ms`/`fault` are written only in `Out.lean:45-46`
  (initialisation) (§1.2). There are 11 `sailThrow` lines, and one catch.
- **C-6: fixed** (see A-3).
- **C-7: fixed.** The fork's `OmniSemantics`, `WP/Host` and core `OmniSemantics` are saved in
  `doc/evidence/fork/`. §1.1 states that `Placed` is a leanVM definition.
- **C-8: fixed.** The memory path is spelled out: `ea_to_la` (canonical check of the start), then
  `rml*` (48-bit truncation, check of the last byte), then `rb` (§1.2).
- **C-9: fixed.** All 8 Booleans, including `implicit_supervisor_access` and `marking_view`, are
  pinned in `userInit` (§3.3).
- **C-10: fixed.** It is now labelled *inferred*. Per-family lockstep is the check (§3.2, §5.3).
  SATISFIABILITY ran `win64_spill`'s `movaps` with an aligned rsp only.

## Review D (feasibility and plan)
- **D-1: fixed.** The cost model comes from the probes. Pilot go/no-go thresholds
  (≤ 2 CPU-min, ≤ 8 GB per form, ≤ 300 lines) are decision D-G (§6.3, §8).
- **D-2: fixed.** The case split over registers is withdrawn. Register fields stay symbolic, and
  generic lemmas cover them (§6.3).
- **D-3: fixed.** Lemmas are in two layers: model facts behind a stable interface, and
  refinement on top (§6.3). Model churn is now risk 2.
- **D-4: fixed (plan); measurement in M2.** Bool checkers, `Array` images, prefix sums, no
  hashing in the kernel (§5.2). CORPUS's 64 MiB `.bss` means `dmem` must be region-based
  (§5.4).
- **D-5: fixed.** Lockstep rules (§5.3): compiled; `undefined` resolved by a search walker;
  several choice sources; coverage; a mutation self-test. SATISFIABILITY's 3-oracle mask is a
  first approximation, and its `xor`→`add` miss shows why random states are needed (§5.5).
- **D-6: deferred, DECISION NEEDED (user), D-D.** Recommendation: a statement parametric in
  `S`, frozen after the pilot (M5). The design is already written parametric (§2.2, §6.4).
- **D-7: fixed.** The guards now target leanVM's actual hypotheses on the real programs (G2/G3,
  §5.1). The `R_total` tautology is no longer counted as non-vacuity evidence.
  SATISFIABILITY adds concrete evidence (§5.5).
- **D-8: fixed.** Risks are re-ranked, each with a trigger, milestone and mitigation. Proof cost
  is first, churn second (§8).
- **D-9: fixed.** `univChoice` is superseded by T2 everywhere (§1.2, §4.1, §8: Q2 dropped).
- **D-10: fixed.** TOOLCHAIN measured a cold build of 55.5 s wall, 190 s CPU, 2.40 GB, and a warm
  leaf rebuild of 0.95 s (§6.2). A CI cache keyed on `PROVENANCE` and the patch is planned
  (§6.3 item 7).
- **D-11: fixed.** There is now one decisions table, D-A..D-G, with options, cost,
  recommendation and default. Q2 and Q3 are dropped with reasons (§8).
- **D-12: fixed.** "No `bv_decide`" is confirmed. On v4.36.0, a `bv_decide` proof depends on
  `t2._native.bv_decide.ax_1_5` (`doc/evidence/fix-r1/bv2.lean`; `#print axioms` output). §6.3 plans a hand
  BitVec/flag library instead.

## Evidence agents integrated in this pass
- **CORPUS** (§5.4, §3.5, §3.8, risk 5):
  - Supported counts per program;
  - the verifier's misses (bsr/div/TZCNT/ud2/syntax);
  - flags are load-bearing;
  - witness conditions (rodata, GOT, `.bss`, jump tables and vtables, stack including the red
    zone);
  - align counts.
- **TOOLCHAIN** (§6.2, §4.1, §4.4, M1):
  - the fork decision with evidence and build numbers;
  - T1–T4 in the Claim G TCB, with the lean-sail patch outside it;
  - versioning done.
  - I give a **partial rebuttal** of TOOLCHAIN's "R needs a GOT clause" (§3.2). For soundness
    it does not: the slot address comes from the shared `Labels`, and the contents are covered
    by the `dmem` clause. For non-vacuity and Claim E, the slots must be in `dmem` with the
    callee addresses (`GotAt`), and G2 and the data check include that.
- **SATISFIABILITY** (§5.5, §0, I-1, risk 5a):
  - 22 programs, R held at every step, 0 mismatches, 27/27 mutations caught;
  - caveats stated (upstream Kraken `566929d1`, GNU as bytes, trivial source only, wildcard
    `undefined`, lower half only, no non-canonical return);
  - next steps (port to the fork, random states, a test for I-1).
  - The agent's remark about `memKey` aliasing is answered in §5.5: `memKey` is injective on
    canonical addresses.

## Round-0 claims superseded
- **D3 (`univChoice`)**: superseded by T2 / `∀ [SailChoice]`.
- **D5 (userInit "as in Smoke")**: replaced by the literal table (§3.3).
- **D8 grep counts**: replaced by the corrected counts and the catch (§1.2).
- **"83 modules"**: the correct count is 76.
- **"max 1 count" rep steps**: the correct count is count + 1.
- **"case-split 16 registers"**: withdrawn.
- **F1**: now issue I-2, confirmed by code reading and an assembler listing, not executed with
  LLVM.
- **F3**: folded into I-2 / D-B.
- **"Not done" list**:
  - the rep item and the CPL item are now done;
  - the §5/§6.2 placeholders are filled;
  - XCR0 indexing and decoder look-ahead remain unchecked. Look-ahead was not observed in
    SATISFIABILITY: x86isa did not fetch past the last byte.

---

# Amendments, round 2

The round-1 DESIGN.md is saved as `doc/evidence/fix-r1/DESIGN-r1.md`. Round-1 amendments above are not
rewritten. Where round 2 corrects them, it says so here. "§" refers to round-2 DESIGN.md.

## Review E
- **E-1 (executed R is not the specified R): fixed (wording); evidence PENDING: SATISFIABILITY-2.**
  §0 now says "a round-0 form of R". §5.5 has a "Which R was checked" paragraph and caveat 8.
  §3.3 says no run has used the literal `userInit`. The rerun is SATISFIABILITY-2's job.
- **E-2 (D-A hypothesis unwitnessed before the freeze; cost understated): fixed.**
  - §2.5 and D-A now give the real cost: about 304 leanVM `Eventually (step1 …)` statements and
    the fork's step tactics, new hypotheses for leanVM, and the same cost for option (c).
  - Added the conjunctivity lemma and guard G4a (M3, before the freeze).
  - §3.6 now says that G2 covers hypotheses 1–4 only.
  - A first `step1C` witness is PENDING: STATEMENT-DRAFT.
- **C-10 (carried over; my inference was wrong): fixed.** The round-1 "inferred" alignment
  sentence is withdrawn and replaced by the fact. The model checks alignment only under AC, and R
  pins AC = 0 (§3.2). I added a "missed" row to §2.6, an item to §4.4's stronger-than-hardware
  list, and unaligned operands to GT-hw. This round-1 amendment C-10 ("fixed") is superseded.
- **A-1 residual (`pop %rsp`): fixed.** `pop %rsp` is excluded from `targetForms`, and
  sufficiency of `CanonSucc` is now a per-form obligation (§2.5, §3.8). The Lean check of the
  residual is PENDING: STATEMENT-DRAFT. The deferral of D-A itself stands.
- **E-4 (addr32): fixed; my round-1 A-8 sentence was false and is withdrawn.**
  - Every fork instruction carries `address_size`.
  - `formOf` returns `none` for anything except W64 (§3.8). This explicitly narrows settled
    decision 5, which kept addr32 in scope.
  - I grepped the corpus asm and found 0 addr32 or 32-bit-register memory operands.
  - Is narrowing decision 5 a user call? It removes nothing the corpus uses, so I record it as a
    provisional narrowing for the user to confirm, not as a new DECISION NEEDED.
- **E-5 (2^64 wrap overlap): fixed.** `R_total` gains a hypothesis that code bytes agree where
  two instructions share an address, and a Bool check `codeNoOverlap` joins G1 (§3.7, §5.1).
- **E-6 (sketches do not elaborate): fixed in plan, in progress.**
  - M0's exit criterion now requires that the `Statement/` draft elaborates (§6.4).
  - The `R.regs` typing and the double-instance binding are named in §2.1 as known defects.
  - The vacuous progress sketch is corrected to `step1 … (fun _ => True)` (§2.7).
  - Syncing to the compiled code is PENDING: STATEMENT-DRAFT.
- **E-7 (I-1 status stale): fixed.** I-1 is now CONFIRMED, by Lean proofs on both Kraken targets
  and by model runs on v4.29 and v4.36 (§0, §7). The limits are stated: trivial source,
  round-0 mode state, `call`/`push`/`pop` not proved on the Kraken side. `issues/` is committed
  (`29c11ba`, by the issue agent).
- **E-8 (drift): fixed.**
  - (a) Cross-references corrected: CodeFits is in §3.1, the canonical successor in §2.1/§2.5,
    the inventory in §4.4.
  - (b) The test gates are renamed GT-acl2 and GT-hw, so T1–T4 now mean only the
    post-processing steps.
  - (c) `haltAddrReg = 0` is added to `userInit`.
  - (d) G-enc has the `nop n` → `.nops n` exception.
  - (e) The `rfl` recovery is cited as `KrakenRefinement/Smoke.lean:35`.
- **E's notes on prior findings:**
  - A-4: G1 now starts on `sphincs_verify`, and XMSS is marked gated on D-B (external) (§5.1,
    §6.4).
  - B-2: the reader note on the un-rechecked `canonical_address_p`, `read_rip`/`write_rip` and
    `x86_operation_mode` is added to §4.1.

## Review F
- **F-1 (region-based memory not designed): fixed.** §5.2 adds `Region`/`MemSpec`, the
  `toDMem`/`toXMem` folds, and `get?` lemmas proved once. The leanVM side is stated via
  `Mapped`/`BytesAt`/`restrictMemory_inside`, `userInit` gets the same treatment, and it is used
  for every program in M2. The round-1 rationale ("a concrete ExtHashMap would be too large for
  the verifier") is withdrawn: no `ExtHashMap` is evaluated in the kernel for any program.
- **F-2 (G2 not groundable; no budget): fixed.**
  - G2 is split into G2a (synthetic Host built by us; `XmssPre` defined by us from
    `verify_correct`'s inline hypotheses; M2; independent of I-2) and G2b (real ELF layout,
    after D-B).
  - Budget: ≤ 10 CPU-min and ≤ 16 GB for the XMSS guard module. If it is missed, the exit
    criterion becomes "measured and recorded" (§5.2).
  - In M2, XMSS is gated on D-B, which is external (§6.4).
- **F-3: fixed (wording), evidence PENDING: SATISFIABILITY-2.** Same as E-1.
- **F-4: fixed.** Same as E-7. The old next step 3 (non-canonical-return test) is marked done.
- **F-5: fixed.** Same as E-4.
- **F-6 (`rep bsf` = TZCNT in the model, BSF on baseline hardware): fixed.**
  - Listed under stronger-than-hardware (§4.4) and as a missed row in §2.6.
  - Treatment, decided by me because it only narrows scope: `rep bsf` stays out of
    `targetForms` until Kraken's `rep bsf` is the BSF∩TZCNT intersection (`undefined` where they
    differ). The alternative, a BMI1 assumption in Claim E, is not recommended (§3.8).
  - Round-1 §4.4's "harmless for `target-cpu=x86-64`" is withdrawn.
- **F-7 (pilot thresholds ambiguous): fixed.**
  - Per-form cost means the marginal modules, with the shared libraries reported separately.
  - Lines are measured on the last two pilot forms.
  - The first pilot step re-runs probes C1/C2 on the v4.36 model (§6.3).
- **F-8 (v4.29 line numbers): fixed.** §1.2 states the convention, and the key vendor lines are
  re-cited: SailM :358, RET :206, CALL :123, jumps :103/232/375, `add_to_sptr` :150-158,
  catch `Main.lean:107`. The frozen `Statement/` will cite vendor lines only. I did not re-cite
  every line in the document.
- **F-9 (`.nopalign` max-skip): fixed.** `nopalign a (some m)` is excluded by `formOf`. The corpus
  has no three-argument `.p2align` (grep: 0 in every corpus file) (§3.8, §4.3).
- **F-10: fixed.** (a) `haltAddrReg = 0`. (b) The 141 s is now described as the model's share
  of the summed per-module times, not CPU time. (c) The `Smoke.lean:35` citation is corrected.

## Coordinator items
- **I-2 updated from `issues/2-elf-witness-align-drift/` and ISSUES.md: CONFIRMED by execution
  with LLVM 23.1.1 and GNU 2.42.** The details are 214 vs 213 and 570 vs 569 sizes, first
  divergence `.LBB4_2` at `0x204b48` vs `0x204b40`, and 166/219 and 140/588 directives
  misplaced. `flatSecsOk`-still-passes is INFERRED. The NOP-spelling fragility is noted (§7).
- **D-B:** added option (iv) `-C llvm-args=-align-loops=1`, with its cost (re-pin, re-check).
  ISSUES.md's "erase plus transfer" option is explained as working only if leanVM's proofs are
  redone at the erased layout, i.e. option (i) (§8).

## Counts (round 2)
- Fixed: 21 (E-2, C-10, A-1 residual, E-4, E-5, E-6, E-7, E-8, F-1, F-2, F-4, F-5, F-6, F-7,
  F-8, F-9, F-10, plus E's notes on A-4 and B-2, plus the I-1 and I-2 status updates).
- Fixed in wording, with evidence PENDING: SATISFIABILITY-2: E-1 and F-3.
- Rebutted: 0.
- Deferred: the user decisions D-A..D-D are unchanged. D-A has a corrected cost and D-B a new
  option (iv).

## Round 2, STATEMENT-DRAFT sync (code is authoritative)
- §2.1, §2.2, §3.1 and §3.3 now quote `KrakenRefinement/Statement/{Defs,Main}.lean` (commit
  `e3f4c08`) verbatim. The header says which blocks are compiled and which are still sketches
  (§3.8, §4.3). §2.2 has a table of the proved theorems with file:line, and names
  `StepSimFor`/`RTotalStatement` as open.
- The round-1 sketch names `R_total`/`R_determines` are replaced by `RTotalStatement`/`rDetermines`.
- **A-1 residual:** I adopt STATEMENT-DRAFT's decision. `PopToRsp` is excluded inside `ProgIn`
  for every `S`, rather than only in `targetForms` as my first round-2 edit said. It is confirmed
  false in Lean (`popRsp_step1C`) and by the model (`XPopRsp.out`).
- **E-2, restated cost:** `eventually_step1C_of_inv` (proved) lets leanVM keep its ~300
  `Eventually step1` lemmas and supply one per-step canonicity invariant. My round-2 text
  ("~300 statements change") is superseded within this round.
  - **D-A recommendation changed:** from "(c) end state, (a) interim" to "(a) via the lifting
    lemma, and report I-1 to Kraken anyway". Under (c), the canonicity facts must be discharged
    inside leanVM's existing proofs, so (c) is now the more expensive route for leanVM.
  - Still DECISION NEEDED (user).
  - "Inferred" is marked where I assume that leanVM's invariant can be stated per instruction.
- **New finding recorded (§3.7):** `RTotalStatement` needs `Nonempty SailChoice.src.α`.
  `CodeConsistent` is the E-5 fix, as I had proposed (named `codeNoOverlap` for its Bool form).
- **addr32:** the compiled `ProgIn` keeps addr32, following settled decision 5. My exclusion
  lives in `formOf`/`targetForms` (so in `S`), not in `ProgIn`. §3.8 says so. Moving it into
  `ProgIn` waits on the user confirming the narrowing.
- **M0:** the draft part is done. **M4:** `refinement_of_stepSim` is proved early.
- **§5.2:** the `MemSpec` sketch is replaced by the compiled definitions and lemmas. The "kernel
  gets stuck on maps" measurement is cited as why closed-form lemmas are forced.
- **userInit:** compiled as `userInitVal`, including `haltAddrReg = 0` and `csAttr = 0x2FA`
  (proved), and `userMode64_userState` is proved.

## Round 2, SATISFIABILITY-2 integration
- **E-1 and F-3: now fixed with evidence** (previously fixed in wording only). The round-1 R,
  including the literal CPL-3 `userInit`, `Frame`, `SameDom`, `CanonSucc` and one-past-end
  `CodeFits`, was checked on the fork and the v4.36 model:
  - 28 programs, 533 runs, three choice sources, random start states;
  - 138,042 Kraken steps, 0 violations, 533/533 postconditions;
  - details in §5.6.

  §0, §3.3 and §5.5 were reworded. The new §5.6 holds the results, findings and limits.
- **Correction of my own text:** round-1 §5.5's "6,473/6,478 steps" was an arithmetic slip, and
  is now 6,457/6,462. SATISFIABILITY-2 found it against `results/summary.json`.
- **New in the design from SATISFIABILITY-2:**
  - CS attributes 0x2FA are load-bearing, and M2 gets an `n64_bit_modep` lemma (§3.3);
  - test choice sources must vary `undefined_nat` (§5.3);
  - `∀ [SailChoice]` is shown to be load-bearing by a fix-undef mutation (§5.6);
  - C-10 is confirmed by execution (§3.2);
  - I-1 is reproduced at `userInit` under all sources (§7);
  - the GOT/rodata G2 shape works on `Hasher::update`/`finalize`.
- The round-1 §5.5 "next steps" 1–4 are marked done. Risk 5a is restated.

---

# Amendments, round 3 (close-out)

Reviews G (Fable) and H (Opus). Earlier sections stand as written. Where round 3 corrects
them, this section says so. The cited evidence is now in the repository under `doc/evidence/`.
The final copy of this file is `doc/DEFENCE.md`.

## Review G
- **G-1 (the lifting lemma is unusable for a callee): fixed in Lean.**
  - Added `eventually_step1C_of_inv_until` to `KrakenRefinement/Statement/Main.lean:107`, reusing
    the reviewer's proof from `doc/evidence/revG-work/Lift.lean`. Its invariant need hold only while `¬ post`.
  - The old lemma is kept; §2.2 says why it is not the route.
  - `timeout 900 lake build KrakenRefinement`: success (195 jobs).
  - Axiom audit over every theorem constant of `Statement/*`
    (`doc/evidence/stmt-work/AxiomsAll.lean`, `axioms-all.out`): 209 constants, none outside the
    standard three.
  - **Not done:** re-deriving `leaf_eventually_step1C` through the new lemma. It is listed as the
    first step of G4a (§2.5).
- **E-2 (carried; the cost of D-A was stated as fact): fixed.** My round-2 sentences "This cost is
  now much smaller" and "(c) is now the more expensive option" are **withdrawn**.
  - §2.5's table, its prose, §8 D-A and risk 3 now give one text. The cost is not measured.
    - Lower bound: one inductive canonicity invariant per function (return-address slots, frame
      offsets, no overwriting stores), with the ~300 lemmas untouched.
    - Upper bound: about 300 statements and the step tactics.
    - G4a measures it.
  - (a) stays the provisional default, which is sound on either cost.
  - The (a)/(c) choice is stated to rest on timing and ownership, not cost.
  - The recommendation text is no longer "cheaper route".
- **G-2 (checker re-implements R; harness uncommitted; σ₀ loads data bytes): partly fixed.**
  - (a) Fixed in the text: §0 and §5.6 now say "executable re-implementation / hand
    transcription". §5.3 adds the M2/M3 task to make the checker decide the compiled clauses, with
    Bool checkers and soundness lemmas. **The code change itself is not done**, because the harness
    belongs to SATISFIABILITY-2.
  - (b) **Not closed:** the round-2 harness and results are still untracked in git. I was told
    not to commit. §5.6 says the evidence is unpinned until they are committed.
  - (c) Fixed in the text: §5.3 records that σ₀ loads data-directive bytes, and the M3 harness
    drops them.
- **G-3 (hypotheses never witnessed jointly): fixed in the plan.**
  - Added guard G0 to §5.1 (M0/M2-early): the leaf Host plus a three-entry table encoder, with
    `ProgIn ∧ Encodable ∧ R ∧ Eventually step1C` on one state.
  - Added the hypothesis × kernel-proved / tested / missing table to §5.1.
  - G0 itself is **not proved** in this pass.
- **G-4 (decisions missing from the table): fixed.** In §8, D-G is now marked DECISION NEEDED,
  D-H (addr32 → W64, narrow in S only) is new, and D-I (fork `6930e39c` on v4.36.0, confirm only)
  replaces "Dropped: Q3".
- **G-5 (drift): fixed.**
  - (a) Header rewritten.
  - (b) The "35 theorems" claim is replaced by the full audit described above.
  - (c) The counts are split (see H-1).
  - (d) §4.3's interface now quotes the compiled `Encoder`; the length fact is a conjunct of
    `Encodable`.
  - (e) M2 no longer lists `R_total`/`R_determines`.
  - (f) `Defs.lean:34` now cites vendor `Out/Main.lean:107`, and the §2.1 quote is updated.
- **F-1 (carried nit): fixed.** §5.4's "too large" sentence is replaced (see H-8). The arena is
  now described as being in both the verifier and DA (CORPUS.md:273).

## Review H
- **H-1 (mixed populations in the counts): fixed.**
  - §0 and §5.6 now give the 25 real programs: 524 runs, 138,033 Kraken and 138,148 model steps,
    with all checks holding and 524/524 postconditions.
  - The 3 deliberate tests (9 runs) are reported separately, and §5.6 says that the harness's
    "0 violations" excludes them.
  - My round-2 sentence "CanonSucc held at every one of 138,042 Kraken steps" was false as
    written, and is withdrawn.
- **H-2: fixed in the text, code change planned.** Same as G-2(a).
- **H-3 (three different D-A costs): fixed.** Same as E-2; the table, prose, §8 and risk 3 agree.
- **H-4 (Claim E glue used the broken witness): fixed.**
  - The glue row now says: a Host built from the ELF, with `verify_correct` instantiated at it
    and its hypotheses discharged by our checks; `elf_witness.py`'s Host is not used.
  - Added: Claim E for `xmss_verify`/`wots_leaf` is blocked until D-B.
- **H-5 (incomplete TCB list): fixed.** The Claim G TCB row now names every definition in
  `Defs.lean`, with `PopToRsp`, `Encodable` and `CodeFits` highlighted. The `main` edit of T2 is
  added.
- **H-6 (evidence in /tmp): fixed, except the commit.**
  - The cited reports, reviews, diffs, fork copies, probe sources, the regenerated `bv_decide`
    output (`doc/evidence/fix-r1/bv2.out`), the axiom audits and `XPopRsp.{lean,out}` are copied to
    `doc/evidence/` (720 KB, no traces).
  - DESIGN.md has no `/tmp` or `<run>` path left. DEFENCE.md's run-directory and `fix-r1/` citations
    are repointed to `doc/evidence/`. The `Witness.lean` docstring now cites
    `doc/evidence/stmt-work/XPopRsp.out`.
  - Probe-D *outputs* were never saved as files. Their numbers live in
    `doc/evidence/REVIEW-r1-D.md`, and the probe sources are in `doc/evidence/probe-D/`.
  - **Not closed:** committing the round-2 satisfiability files (see G-2(b)).
- **H-7 (plan does not match what is done): fixed.**
  - M2 now lists only the remaining work, and states that the definitions and `rDetermines` are
    done.
  - M3 credits what SATISFIABILITY-2 delivered, and lists what is left.
  - §5.3 gives a numeric coverage minimum: ≥ 100 steps per form × size × flag class, ≥ 10
    random states, all three sources.
  - §6.1 points `refinement_of_stepSim` at `Statement/Main.lean:158`.
  - `R_of_project` stays as the name of a planned lemma (G3).
- **H-8: fixed.** Same as F-1.
- **H-9: fixed.** Row D-H.
- **H-10: fixed.**
  - Header rewritten.
  - Theorem audit as above.
  - "189 changed lines (file: 1,318)".
  - Asm tests 1081/1166, with the CORPUS.md:156 discrepancy noted.
  - `Defs.lean:34` re-cited to vendor `Main.lean:107`.
- **H-11 ((c) cost asymmetric and not marked inferred): fixed.** The (c) comparison is now
  marked *inferred*, and adds that if the old `step1` is kept alongside the fixed one, the same
  lifting lemma applies and the costs are equal.

## Counts (round 3)
- Fixed: 17 of 19 (G-1, E-2, G-3 (plan), G-4, G-5, F-1, H-1, H-3, H-4, H-5, H-7, H-8, H-9, H-10,
  H-11, plus G-2/H-2 in the text).
- Not closed: committing the round-2 satisfiability harness and results (G-2(b), H-6), which is
  outside my scope. The checker refactor (G-2(a)/H-2), G0 and G4a are plan items with
  milestones, not done.
- Rebutted: 0.
- User decisions: D-A (default (a); cost unmeasured), D-B, D-C, D-D, D-G, D-H, and D-I (confirm
  only).
