# Defence: design document for the Kraken ↔ x86isa refinement (round 0)

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../README.md).

**Historical record.** This is the reviewer-facing defence of the first version of
[DESIGN.md](DESIGN.md), with the amendments of its three review rounds. Paths below are those of
the machine it was written on. DESIGN.md states the design as it now stands; its decision log
(§8.1) lists every change made after it.

The amendments below are condensed to one disposition per finding and the claims they withdrew;
DESIGN.md states each outcome. The full text the reviewers read (reviews in
`doc/evidence/REVIEW-*.md` quote it) is `git show 36d7519:doc/DEFENCE.md`.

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

DESIGN.md was rewritten as round 1; the round-0 text is `doc/evidence/fix-r1/DESIGN-r0.md`. "§"
below refers to the current DESIGN.md, which states each outcome in full.

**Counts:**
- fixed: 32;
- rebutted: 1 (A-6, moot);
- deferred: 7. Six of them are user decisions on which the design takes my recommendation as
  provisional (A-1, C-1, A-4, B-1, B-5, D-6). One is outside my edit scope (B-3, remainder).

## Review A (statements and R)
- **A-1: deferred, DECISION NEEDED (user), D-A.** Accepted: step_sim is false as written for
  non-canonical ret, call, jmp, push and pop targets. The statement uses `step1C` (§2.1, §2.5);
  issue I-1 (§7).
- **A-2: fixed.** `SameDom s s'` is in the conclusions (§2.2).
- **A-3: fixed.** The statements are fork-shaped (§2.1–2.2, §1.1).
- **A-4: deferred, DECISION NEEDED (user), D-B** (with B-1). Accepted: a zero-byte align makes
  `Encodable` unsatisfiable. Erase-and-transfer is infeasible because label and return addresses
  shift. CORPUS counts 32 aligns in the signatures and about 1,058 in the verifier (§5.4).
- **A-5: fixed.** `Supported`/`SupportedTarget`/`Form` (§3.8), `Frame`, `FlagsAgree`, `CodeFits`
  (§3.1), the literal `userInit` with CPL 3 (§3.3).
- **A-6: rebutted (moot).** No `univChoice` any more: T2 makes the model generic over
  `[SailChoice]` and the theorem is ∀ choice source (§1.2, §2.1).
- **A-7: fixed.** The extra hypotheses are listed in §3.6, with guard G2.
- **A-8: fixed** for the step count: `rep` takes count + 1 steps (§1.2, §2.4); SATISFIABILITY's
  `rep movsb` with rcx = 5 took 6 steps. The address-size-32 sentence was false; see E-4.

## Review B (trust chain and encoder)
- **B-1: deferred, DECISION NEEDED (user), D-B.** Recorded as issue I-2 (§7).
- **B-2: fixed (inventory); re-check deferred to M1.** The hand-written Sail inventory is §4.4.
- **B-3: partly fixed, rest deferred (outside scope).** The vendored model is committed (`fc9cfe4`)
  with `PROVENANCE`; the translator edits stayed uncommitted until round 4 stage U1 (I-3, §4.4).
- **B-4: fixed.** The Claim E TCB is §4.2.
- **B-5: deferred, DECISION NEEDED (user), D-C** (load bias; §4.5, §8).
- **B-6: fixed.** Claim G and Claim E are split; gate G-enc tests the encoder (§4.3).
- **B-7: fixed.** `size` is checked, never used to choose a form (§4.3).
- **B-8: fixed.** `.instr` directives are byte-checked; trap entries, rodata and GOT go to the
  data check (§3.2, §4.5).
- **B-9: fixed.** The one catch (`Main.lean:106`) is outside the step's cone (§1.2, §2.1).
- **B-10: fixed.** The label changed from US to FA; the T1/T2 gates have pass criteria (§4.4).

## Review C (fidelity)
- **C-1: deferred, DECISION NEEDED (user), D-A.** As A-1.
- **C-2, C-3, C-5, C-6, C-8: fixed** (line citations, count + 1, the `ms`/`fault` wording, the
  memory path; §1.1, §1.2).
- **C-4, C-9: fixed.** `userInit` is a literal table with all 8 Booleans pinned (§3.3).
- **C-7: fixed.** The fork files are saved in `doc/evidence/fork/` (§1.1).
- **C-10: fixed** as "inferred"; superseded in round 2 (below).

## Review D (feasibility and plan)
- **D-1, D-2, D-3: fixed.** Cost model from the probes, pilot thresholds as decision D-G; no case
  split over registers; two lemma layers (§6.3, §8).
- **D-4: fixed (plan).** Bool checkers, region-based `dmem` (§5.2, §5.4).
- **D-5: fixed.** Lockstep rules with a mutation self-test (§5.3).
- **D-6: deferred, DECISION NEEDED (user), D-D.** A statement parametric in `S` (§2.2, §6.4).
- **D-7, D-8: fixed.** Guards target leanVM's hypotheses (§5.1); risks re-ranked (§8).
- **D-9, D-11: fixed.** `univChoice` superseded by T2; one decisions table, Q2 and Q3 dropped (§8).
- **D-10: fixed.** TOOLCHAIN measured the build (§6.2).
- **D-12: fixed.** `bv_decide` depends on an extra axiom (`doc/evidence/fix-r1/bv2.lean`, §6.3).

## Evidence agents integrated in this pass
CORPUS (§5.4, §3.5, §3.8), TOOLCHAIN (§6.2, §4.1, §4.4) and SATISFIABILITY (§5.5). I gave a
**partial rebuttal** of TOOLCHAIN's "R needs a GOT clause" (§3.2): for soundness it does not,
because the slot address comes from the shared `Labels` and the contents are covered by the
`dmem` clause; for non-vacuity and Claim E the slots must be in `dmem` (`GotAt`).

## Round-0 claims superseded
- **D3 (`univChoice`)**: superseded by T2 / `∀ [SailChoice]`.
- **D5 (userInit "as in Smoke")**: replaced by the literal table (§3.3).
- **D8 grep counts**: replaced by the corrected counts and the catch (§1.2).
- **"83 modules"**: the correct count is 76.
- **"max 1 count" rep steps**: the correct count is count + 1.
- **"case-split 16 registers"**: withdrawn.
- **F1**: now issue I-2, confirmed by code reading and an assembler listing, not executed with
  LLVM; **F3**: folded into I-2 / D-B.
- **"Not done" list**: the rep and CPL items are done; the §5/§6.2 placeholders are filled; XCR0
  indexing and decoder look-ahead remained unchecked (look-ahead was not observed in
  SATISFIABILITY: x86isa did not fetch past the last byte).

---

# Amendments, round 2

The round-1 DESIGN.md is `doc/evidence/fix-r1/DESIGN-r1.md`.

## Review E
- **E-1, F-3 (executed R is not the specified R): fixed**, first in wording, then with evidence
  from SATISFIABILITY-2 (§5.5, §5.6).
- **E-2 (D-A cost understated): fixed**, with guard G4a; the cost text was corrected twice more
  (below, and round 3).
- **C-10 (my inference was wrong): fixed.** The model checks alignment only under AC, and R pins
  AC = 0 (§3.2, §2.6, §4.4). The round-1 C-10 "fixed" is superseded.
- **A-1 residual (`pop %rsp`): fixed.** Excluded (`PopToRsp`, §2.5).
- **E-4, F-5 (addr32): fixed; my round-1 A-8 sentence was false and is withdrawn.** Every fork
  instruction carries `address_size` (§3.8; later decision D-H).
- **E-5 (2^64 wrap overlap): fixed** (`CodeConsistent`, §3.7, §5.1).
- **E-6, E-8, F-10: fixed** (sketches elaborate, test gates renamed GT-acl2/GT-hw,
  `haltAddrReg = 0`, `Smoke.lean:35`; §2.1, §2.7, §4.4).
- **E-7, F-4 (I-1 status): fixed.** I-1 CONFIRMED (§7).

## Review F
F-3, F-4, F-5 and F-10 share a disposition with a finding of review E and are listed there.

- **F-1 (region-based memory): fixed** (§5.2). The round-1 rationale "a concrete ExtHashMap would
  be too large" is withdrawn.
- **F-2 (G2 not groundable): fixed.** G2a/G2b split, with a budget (§5.1, §5.2).
- **F-6 (`rep bsf`): fixed.** Kept out of `S_xmss` (§3.8, §4.4); round 1's "harmless for
  `target-cpu=x86-64`" is withdrawn.
- **F-7, F-8, F-9: fixed** (pilot thresholds §6.3; v4.29 line convention §1.2; `.nopalign`
  §3.8, §4.3).

## Coordinator items
- I-2 CONFIRMED by execution with LLVM 23.1.1 and GNU 2.42 (§7); D-B gained
  option (iv) (§8).

## Counts (round 2)
- Fixed: 21 (E-2, C-10, A-1 residual, E-4, E-5, E-6, E-7, E-8, F-1, F-2, F-4, F-5, F-6, F-7,
  F-8, F-9, F-10, plus E's notes on A-4 and B-2, plus the I-1 and I-2 status updates).
- Fixed in wording, with evidence PENDING: SATISFIABILITY-2: E-1 and F-3.
- Rebutted: 0.
- Deferred: the user decisions D-A..D-D are unchanged. D-A has a corrected cost and D-B a new
  option (iv).

## Round 2, STATEMENT-DRAFT sync (code is authoritative)
- The DESIGN text was synced to the compiled `Statement/` (commit `e3f4c08`).
- **D-A recommendation changed** from "(c) end state, (a) interim" to "(a) via the lifting lemma";
  my round-2 text "~300 statements change" is superseded within the round.

## Round 2, SATISFIABILITY-2 integration
- **E-1 and F-3: now fixed with evidence** (§5.6).
- **Correction of my own text:** round-1 §5.5's "6,473/6,478 steps" was an arithmetic slip, and
  is now 6,457/6,462.

---

# Amendments, round 3 (close-out)

Reviews G (Fable) and H (Opus). The cited evidence is in `doc/evidence/`.

## Review G
- **G-1 (lifting lemma unusable for a callee): fixed in Lean** (`eventually_step1C_of_inv_until`,
  from the reviewer's `doc/evidence/revG-work/Lift.lean`).
  `timeout 900 lake build KrakenRefinement`: 195 jobs; axiom audit of 209 constants of
  `Statement/*`, none outside the standard three (`doc/evidence/stmt-work/axioms-all.out`).
  Not done: re-deriving `leaf_eventually_step1C` through the new lemma (first step of G4a).
- **E-2, H-3, H-11 (cost of D-A stated as fact): fixed.** My round-2 sentences "This cost is now
  much smaller" and "(c) is now the more expensive option" are **withdrawn**; the choice rests on
  timing and ownership, not cost (§2.5).
- **G-2, H-2 (checker re-implements R; harness uncommitted): partly fixed** in the text (§5.3,
  §5.6). The harness was later committed (`1e2022c`, §5.6).
- **G-3: fixed in the plan** (guard G0 and the hypothesis table, §5.1); G0 itself was not
  proved in this pass.
- **G-4, H-9: fixed.** D-G marked DECISION NEEDED; D-H and D-I added (§8).
- **G-5, H-10, F-1, H-8: fixed** (drift and stale counts; H-10's "189 changed lines (file: 1,318)"
  and asm tests 1081/1166, with the CORPUS.md:156 discrepancy noted).

## Review H
- **H-1 (mixed populations in the counts): fixed.** The 25 real programs and the 3 deliberate tests
  are reported separately (§5.6). My round-2 sentence "CanonSucc held at every one of 138,042
  Kraken steps" was false as written, and is withdrawn.
- **H-4 (Claim E glue used the broken witness): fixed** (§4.2).
- **H-5 (incomplete TCB list): fixed** (§4.1).
- **H-6 (evidence in /tmp): fixed, except the commit** of the round-2 satisfiability files
  (made later, `1e2022c`). The evidence was copied to `doc/evidence/` (720 KB, no traces).
- **H-7 (plan does not match what is done): fixed** (milestones, §5.3 coverage minimum, §6.1).

## Counts (round 3)
- Fixed: 17 of 19 (G-1, E-2, G-3 (plan), G-4, G-5, F-1, H-1, H-3, H-4, H-5, H-7, H-8, H-9, H-10,
  H-11, plus G-2/H-2 in the text).
- Not closed: committing the round-2 satisfiability harness and results (G-2(b), H-6), which is
  outside my scope. The checker refactor (G-2(a)/H-2), G0 and G4a are plan items with
  milestones, not done.
- Rebutted: 0.
- User decisions: D-A (default (a); cost unmeasured), D-B, D-C, D-D, D-G, D-H, and D-I (confirm
  only).
