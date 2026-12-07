# Review r3-G: final re-review (DESIGN.md round 2 at a6ffb1c, Statement/ at e3f4c08)

Reviewer G, round 3. Read-only; this file and `<run>/revG-work/` (two Lean probes) are all I wrote.
`D` = `kraken-refinement/doc/DESIGN.md` (working tree = a6ffb1c, checked with `git diff`),
`KR` = `/home/devops/riscv-fuzz/kraken-refinement`, `<run>` = this directory.

What I ran:
- A script that extracts every ```lean block of D and tests it as a substring of
  `KR/KrakenRefinement/Statement/*.lean` (working tree = e3f4c08).
- `timeout 600 lake env lean <run>/revG-work/Probe.lean` (0.8 s): `#check` and `#print axioms` for
  every theorem in D §2.2's table.
- `timeout 600 lake env lean <run>/revG-work/Lift.lean`: a weaker-hypothesis variant of the lifting
  lemma (finding G-1).
- grep/sed on the vendored model, the fork in `.lake/packages/Kraken`, `satisfiability/Lockstep.lean`,
  `results/summary2.json`, leanVM `Xmss.lean`.

```json
{
  "clean": false,
  "verdict": "Not clean, but nothing blocks putting the four decisions to the user once G-1/E-2 are corrected in the D-A text. The DESIGN-to-code sync is good: all six blocks that D calls compiled are byte-identical to the code, every theorem in the 'Proved' table exists at the cited line with the stated type, and all depend on the standard three axioms only. All r2 findings are closed except E-2 (carried: the D-A cost claim is again stated more firmly than the evidence allows) and F-1 (carried as a nit: withdrawn text still in §5.4). New: the lifting lemma that D-A's recommendation now rests on has a hypothesis that cannot be met for the leanVM use it is meant for (G-1; a corrected lemma compiles); the 'relation as now written' was tested through an independent re-implementation of R, not the compiled R, and that evidence is uncommitted (G-2); no kernel-checked joint witness of the theorem's hypotheses exists yet for any program (G-3).",
  "prior_findings": [
    {"id": "E-1", "disposition": "fixed with evidence (SATISFIABILITY-2)", "verdict": "closed; residual moved to G-2", "note": "results/summary2.json totals: runs 533, kraken_steps 138042, x86_steps 138151, violating_runs 0, neg_total 5376, neg_failed 0. Lockstep.lean:186-229 builds the literal CPL-3 state without sail_model_init; its values match Defs.lean userInitVal by reading (CR0 0x80050033, CR4 0x620, EFER 0xD01, 0x33/0x2B, csAttr, rflags 0x202, haltAddrReg 0). Frame, SameDom, CanonSucc, one-past-end CodeFits are checked. §0, §3.3, §5.5 caveat 8 and §5.6 say which R and which stack."},
    {"id": "E-2", "disposition": "fixed, then restated ('cost now much smaller')", "verdict": "carried over (important)", "note": "Parts (1) G4a, (3) step1_conj and (4) the G2/hypothesis-5 wording are done and verified. Part (2), the cost of D-A, was corrected and then replaced inside round 2 by a new claim that is not supported. See E-2 and G-1 below."},
    {"id": "C-10", "disposition": "fixed", "verdict": "closed", "note": "§3.2 states the fact; §2.6 has the missed row; §4.4 lists it; GT-hw gets unaligned operands. Vendor check: MoveSse.lean:288 `inst_ac? := true`; TopLevelMemory.lean:85/103/125 raise :UNALIGNED-LINEAR-ADDRESS. Executed in SATISFIABILITY-2 (c10_movaps_unaligned, 3 runs)."},
    {"id": "A-1", "disposition": "fixed (PopToRsp excluded in ProgIn); D-A deferred", "verdict": "closed", "note": "Defs.lean has PopToRsp and ProgIn as quoted. Probe: `Witness.popRsp_step1C : step1C ⟨dP, 4198400⟩ (fun s' => s'.pc = 4198401 ∧ rspOf s'.data = 4096)` and `popRsp_intermediate_not_canonical`, standard axioms. <run>/stmt-work/XPopRsp.out shows the model error and the passing control. I re-read fork Semantics.lean:636-644, 934-941: push, call and ret leave the checked rsp as the final rsp, so `pop` into rsp is the only form where intermediate and final differ. The model run used the round-0 mode state; D says so."},
    {"id": "E-4", "disposition": "fixed", "verdict": "closed; one process nit moved to G-4", "note": "§3.8 states the representability, the formOf exclusion and that compiled ProgIn keeps addr32. The DEFENCE sentence is withdrawn."},
    {"id": "E-5", "disposition": "fixed", "verdict": "closed", "note": "CodeConsistent is compiled and is a hypothesis of RTotalStatement. I re-did the existence argument for RTotalStatement by hand with it and found no further gap (code addresses are canonical by CodeFits, so memKey separates them from dmem)."},
    {"id": "E-6", "disposition": "fixed", "verdict": "closed", "note": "See sync section. §2.7's progress sketch is corrected."},
    {"id": "E-7", "disposition": "fixed", "verdict": "closed"},
    {"id": "E-8", "disposition": "fixed", "verdict": "closed", "note": "(a)-(e) all present in D."},
    {"id": "F-1", "disposition": "fixed", "verdict": "carried over as a nit", "note": "The design exists and is compiled (MemSpec.lean; `memAgree`, `getElem?_toDMem`, `getElem?_toXMem` checked by probe). But §5.4 still ends 'The 64 MiB .bss means the verifier's G2 needs a region-based dmem … Its concrete ExtHashMap would be too large', which the DEFENCE says is withdrawn and which §5.2 contradicts; and F-1(e) (the arena is in the verifier and in DA, CORPUS.md:273) is not reflected: §5.4 still says 'the verifier's 64 MiB arena'."},
    {"id": "F-2", "disposition": "fixed", "verdict": "closed", "note": "G2a/G2b split, numeric budget, XMSS gated on D-B in §5.1 and §6.4."},
    {"id": "F-3", "disposition": "fixed with evidence", "verdict": "closed (as E-1)"},
    {"id": "F-4", "disposition": "fixed", "verdict": "closed"},
    {"id": "F-5", "disposition": "fixed", "verdict": "closed (as E-4)"},
    {"id": "F-6", "disposition": "fixed", "verdict": "closed", "note": "§2.6 row, §3.8 exclusion, §4.4 item. Keeping the form out of targetForms narrows scope only; I agree it needs no user decision."},
    {"id": "F-7", "disposition": "fixed", "verdict": "closed"},
    {"id": "F-8", "disposition": "fixed", "verdict": "closed, nit in G-5", "note": "Vendor lines verified: Defs.lean:358 SailM, Subroutine.lean:206 and :123, Main.lean:107 sailTryCatchE, JumpAndLoop.lean:103/232/375, DecodingAndSpecUtils.lean:150-158."},
    {"id": "F-9", "disposition": "fixed", "verdict": "closed"},
    {"id": "F-10", "disposition": "fixed", "verdict": "closed"}
  ],
  "sync_check": {
    "quoted_blocks": "D has 8 ```lean blocks. The 6 in §2.1 (line 282), §2.2 (353), §3.1 (553, 612, 652) and §3.3 (783) are exact substrings of Defs.lean / Main.lean. The 2 in §3.8 (919) and §4.3 (1043) are not in the code and the header calls them sketches.",
    "proved_claims": "Every row of §2.2's table exists at the cited file:line with the described statement: refinement_of_stepSim (Main:138), rDetermines (:211), step1_conj (:84), eventually_step1C_of_inv (:90), leaf_eventually_step1C (Witness:165), popRsp_step1C (:219), popRsp_intermediate_not_canonical (:236), userMode64_userState (UserInit:54), csAttr_eq (= 762 = 0x2FA), memKey_inj, getElem?_toDMem, getElem?_toXMem, memAgree. `#print axioms` on eight of them, plus gprs_eq and flags_eq: [propext, Classical.choice, Quot.sound] or fewer. No sorry/axiom/native_decide in Statement/ (grep).",
    "open_claims": "StepSimFor and RTotalStatement are correctly listed as open; they are Prop-valued defs, not theorems."
  },
  "findings": [
    {
      "id": "G-1",
      "severity": "important",
      "kind": "spec",
      "location": "KR/KrakenRefinement/Statement/Main.lean:90-103 (eventually_step1C_of_inv); D §2.5 'This cost is now much smaller, by a proved lemma'; D §8 D-A",
      "claim": "From leanVM's existing `Eventually (step1 Host.exe) post s` plus an invariant re-established by every step, conclude `Eventually step1C post s`; so under (a) leanVM's ~300 lemmas stay as they are.",
      "issue": "The lemma is true but its hypothesis is stronger than it needs to be, in a way that makes it unusable where D wants to use it. `hinv : ∀ s Q, Inv s → step1 Host.exe s Q → step1 Host.exe s (fun s' => Inv s' ∧ CanonSucc s')` has no reference to `post`, so `Inv` must be closed under every step forever, including after the run has reached `post`. For a leanVM lemma about a callee, `post` holds at `pc = retAddr` inside the caller, which is program text under the same `Host`; `Inv` would then have to be preserved by the caller's code from states the lemma knows nothing about. The same holds for the top theorem: `verify_correct` takes `retAddr : Int64` with no constraint (Xmss.lean:155-157), so `retAddr` may be a directive address. In both cases no `Inv` that is true at the start can satisfy `hinv`, unless extra hypotheses are added that leanVM does not have.",
      "evidence": "Probe printout: `eventually_step1C_of_inv : ∀ [Host] (Inv), (∀ s Q, Inv s → step1 Host.exe s Q → step1 Host.exe s fun s' => Inv s' ∧ CanonSucc s') → ∀ {post s}, Eventually (step1 Host.exe) post s → Inv s → Eventually step1C post s`. The fix compiles: <run>/revG-work/Lift.lean proves `eventually_step1C_of_inv_until` with `hinv : ∀ s Q, Inv s → ¬ post s → step1 Host.exe s Q → step1 … (Inv ∧ CanonSucc)` by the same induction plus `by_cases hp : post s` (use `.done` when post already holds); `#print axioms` gives [propext, Classical.choice, Quot.sound]. The unusability argument is by reading the statements; I did not try it against a leanVM lemma.",
      "suggested_fix": "Replace the lemma by the `¬ post s` variant (the stronger one is a corollary) before D-A is put to the user, and re-derive `leaf_eventually_step1C` through it from a plain `Eventually (step1 Host.exe)` proof, so that the lemma's hypothesis has a witness (see E-2). Reason: D-A's recommendation was changed in round 2 on the strength of this lemma."
    },
    {
      "id": "E-2",
      "severity": "important",
      "kind": "claim-not-in-code",
      "location": "D §2.5 ('So under (a), leanVM's ~300 lemmas and the step tactics stay as they are … proved once per form, not once per lemma … (c) is now the more expensive option'), D §8 D-A row and recommendation, D §8 risk 3",
      "claim": "With the lifting lemma, option (a) costs leanVM one per-step canonicity invariant (per form); (c) is the more expensive route.",
      "issue": "Carried over: the cost of D-A is again stated as a fact where it is an inference, and the inference is weak. (1) `Inv` is a predicate on states, with no access to leanVM's proof context. To give `CanonSucc` after `ret`, after `jmp`/`call` through a register or GOT slot, and after any arithmetic on rsp, it must say which stack slots hold canonical return addresses, what the frame offset is at each pc, and that no store in the program overwrites a return-address slot. That is an inductive safety invariant per program point, including memory safety of every store through a pointer, not a fact 'per instruction form'. It is a second proof about each function, of the kind leanVM's lemmas already do along their path. (2) Nothing uses the lemma: `leaf_eventually_step1C` is proved by three direct `.step`s (Witness.lean:165-167), so `hinv` has no witness for any program, and by G-1 it has none for a callee. (3) D marks the key assumption 'Inferred … G4a tests this' in §2.5, but the §8 table, which is what the user reads, states the cost without that mark and flips the recommendation from '(c) end state' to '(a)'. (4) The comparison with (c) is not symmetric: a fixed Kraken could keep the unchecked step and ship the same lifting lemma, which would make (c) cost the same as (a). (5) Risk 3 in §8 still says 'about 300 leanVM statements affected', and the (a) cell of the §2.5 option table still says 're-running its proofs with the extra conjunct'; both contradict the new text.",
      "evidence": "Main.lean:90-103; Witness.lean:142-167; D §2.5 and §8 as quoted; leanVM Xmss.lean:136-169 (no canonicity or stack-discipline facts to build Inv from).",
      "suggested_fix": "In §8 D-A give the cost of (a) as a range with its status: lower bound 'one invariant per function, re-established per program point' if G4a succeeds via the (corrected) lifting lemma; upper bound 'about 300 statements and the step tactics' if it does not; mark both 'not measured, G4a (M3)'. State that the choice between (a) and (c) does not depend on this cost (the same facts are needed either way) and rests on timing and on who owns the fix. Keep (a) as the default, which is sound on either cost. Fix risk 3 and the §2.5 table cell. Reason: the user is asked to decide D-A now; the recommendation should not lean on a cost that the document's own next guard is meant to measure."
    },
    {
      "id": "G-2",
      "severity": "important",
      "kind": "evidence-does-not-reproduce",
      "location": "D §0 'The relation as now written is satisfiable for real code', D §5.6; KR/satisfiability/Lockstep.lean",
      "claim": "The checker covers all of R as written (§3.1, §3.3), Frame, SameDom, CanonSucc.",
      "issue": "Three gaps between that sentence and the artefacts. (a) Lockstep.lean does not import `KrakenRefinement.Statement`. It re-implements `memKey`, `tracked`, `pinned`, `flagMask`, `userInit`, `canonical`, `checkR`, `checkFrame` by hand (Lockstep.lean:23-28 imports; :54, :141-150, :186-229, :387). I compared the constants by reading and they agree today, but nothing ties the tested relation to the compiled one, and Defs.lean can now drift without any test failing. D does not say the checker is a separate implementation. (b) The harness and its results are not in git: `git status` shows Lockstep.lean, extract_fns.py, postcheck2.py, corpus-fns/corpus_hasher_*.s and results/*2.json, run2.log, i1-and-c10.json untracked, and README.md modified. D says 'Not committed by that agent', but the pinned-inputs table cites only e231762 (round 1), so the headline evidence of the round is unpinned. (c) `build` loads the data-directive bytes into σ as well as instruction bytes and dmem (Lockstep.lean:464, `c.instrBytes ++ c.dataBytes`), although R does not name data-directive bytes; §5.3 says 'σ loads only the bytes R names, so decoder look-ahead shows up'. For programs whose rodata is also in dmem this makes no difference; I did not check that this holds for all 25.",
      "evidence": "As cited; `git -C KR status --short`.",
      "suggested_fix": "(a) Make Lockstep.lean import Statement.Defs and use `tracked`, `flagMask`, `memKey`, `userInitVal` (start from `userState c`), and the Decidable instances of `Canonical`/`CanonSucc` directly; where a Bool re-implementation is unavoidable (R over hash maps), add `example`s that tie its constants to the compiled ones. Until then say in §0/§5.6 'checked by an executable re-implementation of R'. (b) Commit the harness and results and cite the commit in the pinned table. (c) Either drop dataBytes from σ₀ when they are not in dmem or correct §5.3. Reason: this is the only evidence that R holds for leanVM code, and the user's first priority."
    },
    {
      "id": "G-3",
      "severity": "minor",
      "kind": "spec",
      "location": "D §0, §2.2 'Proved' table, §2.5 evidence item 1, §5.1",
      "claim": "The draft statements compile, and the cheap theorems are proved; R is satisfiable for real code.",
      "issue": "For the user's vacuity question the precise state is: the hypotheses of `StepSimFor`/`RefinementFor` are witnessed one at a time and never together, and two of them not at all in Lean. Kernel-checked: `UserMode64 (userState c)` for every choice source; `MemAgree` for region-built memories; `Eventually step1C` for a three-instruction hand-made Host. Not kernel-checked for any instance: `R E hints s σ` (no `∃ σ, R …` theorem exists, and `RTotalStatement` is open), `Encodable E hints` (no `Encoder` value exists), `ProgIn S` for a fixed S, and their conjunction. Tested only: R on 25 programs through the harness of G-2 (leanVM callees keccak_f, memcpy, memset, Hasher::update/finalize; not xmss_verify, sphincs_verify or verify_cell themselves; GNU as bytes; lower-half addresses). D says each of these things in different places (§2.5 limits, §5.6 limits) and I found no false statement, but there is no single place that lists them, and the pieces now exist to close the smallest joint case cheaply.",
      "evidence": "grep of Statement/*.lean for theorems (list in my notes above); Witness.lean has no R or Encodable statement.",
      "suggested_fix": "Add a guard G0 to M0/M2-early: for the leaf Host of Witness.lean and a three-entry table `Encoder` (53, 5b, c3), prove `ProgIn (fun _ => True) Host.prog ∧ Encodable E hints ∧ R E hints ⟨d0, 0x401000⟩ σ ∧ Eventually step1C leafPost ⟨d0, 0x401000⟩` with σ built from `userState` and `MemSpec.toXMem`. Add to §5 one table 'hypothesis × (Lean-proved for which instance | tested on which programs, which stack | missing)'. Reason: it turns the non-vacuity of the whole hypothesis set from prose into a theorem before sign-off, and exercises `MemSpec`/`userState` against the real R."
    },
    {
      "id": "G-4",
      "severity": "minor",
      "kind": "process",
      "location": "D §8 decisions table; §3.8 'Address size'; §6.3 'DECISION NEEDED (user), D-G'; §8 'Dropped: Q3'",
      "claim": "Items the user must decide are marked DECISION NEEDED (user) and collected in one table.",
      "issue": "D-A to D-D are well posed (options, costs, recommendation, default), subject to E-2 for D-A. Three items are user decisions by the document's own words and are not posed as such in the table. (1) Excluding addr32 narrows settled decision 5; §3.8 says 'if the user confirms the narrowing' but §8 has no row, and the compiled `ProgIn` and the sketched `formOf` currently disagree on it. (2) D-G is marked DECISION NEEDED in §6.3 but not in §8. (3) Fork versus upstream (CONTEXT settled item 10 leaves it open) is under 'Dropped' with the words 'remains subject to the user's confirmation'. The rest of the document is consistent with the provisional choices: step1C/CanonSucc for D-A(a), G1 starting on SPHINCS for D-B(i), fixed bias for D-C(b), parametric `StepSimFor E S` for D-D(2), `Frame` for D-E, literal `userInitVal` for D-F.",
      "evidence": "As cited.",
      "suggested_fix": "Add rows: D-H 'addr32 out of S (narrows decision 5): confirm / keep, cost of keeping = encoder 0x67 path + W32 rep count-0 case; default: out of targetForms, ProgIn unchanged'; mark D-G in the table; move Q3 into the table as 'confirm fork 6930e39c on v4.36.0'."
    },
    {
      "id": "G-5",
      "severity": "nit",
      "kind": "drift",
      "location": "D header; §0; §2.1; §2.5; §4.3; §6.4; Defs.lean docstrings",
      "claim": "",
      "issue": "Small drift, none affecting a statement. (a) Header: 'Nothing here is compiled.' stands next to 'quoted from compiled code', and the sentence 'Results still being produced are All evidence agents have reported' is garbled. (b) §2.1 'all 35 theorems': Statement/ has 48 theorems (grep); axioms.out prints 35 and omits the 5 private ones and e.g. gprs_eq, zmms_eq, flags_eq, loadP (I printed gprs_eq and flags_eq: standard axioms). (c) §0 '25 programs … 533 runs … CanonSucc held at every one of 138,042 Kraken steps': 533 runs and the step total include the 9 deliberate I-1/C-10 runs (summary2.json: i1_runs 6, x86_errors 6, kraken_errors 3), in which CanonSucc fails by design; the 25 programs have 524 runs. (d) §4.3's interface sketch contradicts the compiled `Encoder` (Hint is a type field, encode takes Labels explicitly, and the length fact is a conjunct of `Encodable`, not a theorem `encode_length`). (e) §6.4 M2 still lists `R_total`, `R_determines` (now `RTotalStatement`, open, and `rDetermines`, proved). (f) §1.2 says 'the frozen Statement/ cites vendor lines only', but Defs.lean's `xstep` docstring cites `Out/Main.lean:106` (vendor: 107) and `memKey` cites the v4.29 Prelude range. (g) §4.1's statement-definitions row omits `Encoder`/`Encodable`/`CodeFits` and `PopToRsp`, which are part of what is claimed. (h) F-1 residue in §5.4 (see prior findings).",
      "evidence": "As cited; `grep -c '^theorem\\|^private theorem'` gives 11+5+16+16 = 48.",
      "suggested_fix": "Edit the lines; regenerate axioms.out over every theorem (or say '35 public theorems checked')."
    }
  ]
}
```

## Prose

**Sync.** This is the strongest part of round 2. The compiled blocks are verbatim, the theorem table
is accurate, and the round-1 statement defects that a compiler finds are gone. The two remaining
sketches are labelled.

**D-A.** `step1C` with `PopToRsp` excluded is, as far as I can tell by reading every stack and
transfer form of the fork against the model's checks, a sound interim statement. The problem is on
the leanVM side of it: the route by which leanVM is supposed to obtain `Eventually step1C` cheaply
does not work as proved (G-1), has no witness (E-2), and its cost is unmeasured. Option (a) remains
the right default; the text should stop saying it is cheap.

**Vacuity.** Honest in the details, and the lockstep evidence for the literal CPL-3 state is real
(I checked the totals file and the state construction). What is still missing is stated in G-3: a
joint, kernel-checked inhabitant of the hypotheses for any program, a tie between the tested checker
and the compiled `R` (G-2), and runs of the top-level verifier functions.

**Not checked.** I did not rerun the lockstep harness, the issue reproductions or the corpus
analysis. I did not re-verify I-2's numbers beyond matching D against ISSUES.md:147-161. I did not
review MemSpec's proofs, only its statements. The G-1 unusability argument is from the statements
of the lemma and of `verify_correct`, not from an attempt in leanVM.
