# REVIEW r3-H: final re-review (closure of E/F findings, fidelity, TCB, plan)

Reviewer H, round 3. Read-only; this file is the only thing written. No Lean was built.
`D` = `kraken-refinement/doc/DESIGN.md` at `a6ffb1c` (identical to the working tree: `git diff a6ffb1c -- doc/` is empty).
`KR` = `/home/devops/riscv-fuzz/kraken-refinement`, `<run>` = this directory.

What I recomputed or re-read (commands run by me):
- `satisfiability/results/summary2.json` (totals and the 28 per-program entries) and `postcheck2.json`, `i1-and-c10.json`.
- The Lean blocks quoted in D §2.1, §2.2, §3.1 and §3.3, checked line by line against `Statement/Defs.lean` + `Main.lean`. All 242 non-blank lines occur verbatim. Only the §3.8 and §4.3 blocks are absent, and both are labelled sketches.
- Every theorem file:line in D's §2.2 table: Main.lean:84/90/138/211, Witness.lean:165/219/236, UserInit.lean:54. All correct. I compared the axiom list in `<run>/stmt-work/axioms.out` against `grep theorem`.
- `Witness.lean` values: rsp 0x7FFF00001000, ret address 0x401100, `dP`. `XPopRsp.out`. `issues/1-…/repro.out` (fork and upstream axioms; model faults).
- `scripts/postprocess_model.py` T1–T4 against D §4.1, `PROVENANCE`, `lean-sail-v4.36.diff`, `lakefile.toml`.
- Vendored model: `MoveSse.lean:288-290`, `DecodingAndSpecUtils.lean:506-518, 546-549`, `TopLevelMemory.lean:85/103/125`, `Prelude.lean:37-38`, `Bit.lean:624`, `Main.lean:107`, `JumpAndLoop.lean:103/232/375`.
- `corpus/analysis/results/SUMMARY.md`: verifier 59030/59096 and 139/161, DA, oldvm, the SSE/v3/v4 percentages, test-file totals.
- The addr32 grep and the three-argument `.p2align` grep over `corpus/asm`.
- TOOLCHAIN.md build table (lines 239-250), ISSUES.md I-2 numbers, `git log`, `git status`, translator `git status`.

```json
{
  "clean": false,
  "verdict": "Every E-* and F-* finding is closed on evidence, as are the A-1 residual and C-10. No blocking or important defect remains. Ten new findings: four minor, six nits. One further item is an observation only. All are text fixes the author can make without new runs. The design can go to the user once the minor findings are fixed. The most visible one: the §0 headline merges the 25 real programs with the 533 runs, which include 9 deliberate fault tests in which CanonSucc fails or Kraken is False.",
  "prior_findings": [
    {"id": "E-1", "disposition": "fixed (SATISFIABILITY-2)", "verdict": "closed", "note": "summary2.json: 533 runs, R0_all true for all 28 programs, violating_runs 0, neg_total 5376 (= 64 x 84), undef_steps 55206. σ₀ is the literal userInit, and the checker includes Frame, SameDom, CanonSucc and one-past-end CodeFits (SATISFIABILITY-2 §1). Residual counting and wording problems in §0 are H-1. That the checker is a re-implementation is H-2."},
    {"id": "E-2", "disposition": "fixed", "verdict": "closed; drift left in two places (H-3)", "note": "eventually_step1C_of_inv (Main.lean:90) and step1_conj (:84) are proved, with standard axioms. G4a is in M3 before the freeze. §3.6 now says G2 covers hypotheses 1–4. leaf_eventually_step1C (Witness.lean:165) is a real, if small, witness."},
    {"id": "C-10", "disposition": "fixed", "verdict": "closed", "note": "Vendor MoveSse.lean:288 has inst_ac? := true. DecodingAndSpecUtils.lean:548 has check_alignment? ← inst_ac? && alignment_checking_enabled_p, and :506-518 is AM ∧ AC ∧ CPL=3. TopLevelMemory :85/:103/:125 raise only under check_alignment?. Executed: c10_movaps_unaligned has kraken_errors 3 and x86_errors 0. The rows in §2.6, §4.4 and GT-hw are present."},
    {"id": "A-1", "disposition": "fixed (residual pop %rsp)", "verdict": "closed", "note": "PopToRsp sits inside ProgIn, so it applies for every S (Defs.lean). popRsp_step1C and popRsp_intermediate_not_canonical are proved. XPopRsp.out: pop %rsp from 0x7FFFFFFFFFF8 gives :NON-CANONICAL-STACK-ADDRESS, and the 0x1000 control passes. The D-A deferral stands as a user decision."},
    {"id": "E-4", "disposition": "fixed", "verdict": "closed; the user-confirmation item is not in §8 (H-9)", "note": "I re-ran the corpus grep, including 32-bit base or index inside any memory operand: 0 in signatures-faithful, verifier-none and da-faithful."},
    {"id": "E-5", "disposition": "fixed", "verdict": "closed", "note": "CodeConsistent is a hypothesis of RTotalStatement (Main.lean:50). Total size < 2^64 does imply it."},
    {"id": "E-6", "disposition": "fixed", "verdict": "closed", "note": "The statements compile (195 jobs). D quotes them verbatim (all 242 lines match). The progress sketch is corrected."},
    {"id": "E-7", "disposition": "fixed", "verdict": "closed", "note": "issues/ is committed (29c11ba). repro.out holds the axioms of the fork and upstream theorems and the five model faults. Note: D's E-7 history mentions ForkRet.out etc.; the repository has repro.out, and D §7 correctly cites only the .lean files."},
    {"id": "E-8", "disposition": "fixed", "verdict": "closed", "note": "(a) cross-references, (b) GT-acl2/GT-hw, (c) haltAddrReg = 0 in userInitVal, (d) the nop exception in G-enc, (e) Smoke.lean:35: all verified."},
    {"id": "F-1", "disposition": "fixed", "verdict": "closed; one stale sentence left (H-8)", "note": "MemSpec.lean: Region/MemSpec, toDMem/toXMem, getElem?_toDMem/_toXMem, memKey_inj, memAgree. All are proved and appear in axioms.out."},
    {"id": "F-2", "disposition": "fixed", "verdict": "closed", "note": "G2a/G2b split, a budget of ≤ 10 CPU-min and ≤ 16 GB, and the XMSS gate on D-B appear in §5.1, §5.2 and §6.4."},
    {"id": "F-3", "disposition": "fixed", "verdict": "closed (as E-1)"},
    {"id": "F-4", "disposition": "fixed", "verdict": "closed"},
    {"id": "F-5", "disposition": "fixed", "verdict": "closed (as E-4)"},
    {"id": "F-6", "disposition": "fixed", "verdict": "closed", "note": "Prelude.lean:37-38 has feature_flag_fn = 1; Bit.lean:624 has x86_tzcnt. The §3.8 exclusion, the §2.6 row and the §4.4 list item are present."},
    {"id": "F-7", "disposition": "fixed", "verdict": "closed"},
    {"id": "F-8", "disposition": "fixed", "verdict": "closed, nit left", "note": "The convention is stated, and the vendor re-citations are correct (Main.lean:107 sailTryCatchE; JumpAndLoop 103/232/375). But Statement/Defs.lean:34 cites the v4.29 `Out/Main.lean:106` although §1.2 says Statement/ cites vendor lines only (H-10)."},
    {"id": "F-9", "disposition": "fixed", "verdict": "closed", "note": "0 three-argument .p2align in corpus/asm (re-grepped)."},
    {"id": "F-10", "disposition": "fixed", "verdict": "closed", "note": "TOOLCHAIN.md:240-241: sum of per-module times 161.8 s, model 141.3 s. D's wording is now correct."}
  ],
  "findings": [
    {
      "id": "H-1",
      "severity": "minor",
      "kind": "evidence-does-not-reproduce",
      "location": "D:62-69 (§0 'Evidence so far'); D:1360 (§5.6 '0 violations of … CanonSucc')",
      "claim": "On the fork and the v4.36 model, 25 programs … ran in lockstep: 533 runs …; R, Frame, SameDom and CanonSucc held at every one of 138,042 Kraken steps; every final state matched an independent Python postcondition.",
      "issue": "§0 combines two populations. The 533 runs and 138,042 steps cover all 28 programs, including the 3 deliberate tests (i1_ret_noncanonical_target, i1_ret_noncanonical_rsp, c10_movaps_unaligned; 9 runs). In those runs CanonSucc fails (6 runs, the intended I-1 exhibit) or Kraken's step1 is False (3 runs). So 'CanonSucc held at every one of 138,042 Kraken steps' is false as written. 'Every final state matched a Python postcondition' counts the 9 expected-outcome runs as matches. The '25 programs' figure is SATISFIABILITY-2's own count of real programs (its finding 1). For those 25 the figures are 524 runs, 138,033 Kraken steps and 138,148 model steps. §5.6's '0 violations of … CanonSucc' is the harness's classification, which files the I-1 runs as 'i1' and not as violations; §5.6 finding 5 then says CanonSucc fails. Substantively the satisfiability result stands: every real-program run passes.",
      "evidence": "summary2.json totals: runs 533, kraken_steps 138042, x86_steps 138151, kraken_errors 3, x86_errors 6, i1_runs 6. Per program: i1_* have kraken_steps 3 each and x86_steps 0; c10 has kraken_steps 3, x86_steps 3, kraken_errors 3. i1-and-c10.json records 'CanonSucc_of_kraken_successor: [\"CanonSucc.pc: 0x800000000000\"]'. postcheck2.json marks c10_movaps_unaligned/base-* as true.",
      "suggested_fix": "§0: '25 programs …, 524 runs, 138,033 Kraken steps: R, Frame, SameDom and CanonSucc held at every step, and every final state met the Python postcondition. Three further deliberate tests (I-1 ×2, C-10) behaved as predicted.' §5.6: split the totals the same way, or say that 'violations' excludes the expected I-1/C-10 outcomes."
    },
    {
      "id": "H-2",
      "severity": "minor",
      "kind": "claim-not-in-code",
      "location": "D:62 ('The relation as now written is satisfiable'), D:1347 (§5.6 'The checker covers all of R …')",
      "claim": "The relation as now written is satisfiable for real code.",
      "issue": "The lockstep checker does not use the compiled relation. `satisfiability/Lockstep.lean` imports only `Out.Main` and Kraken, not `KrakenRefinement.Statement`. It re-defines `csAttr` (Lockstep.lean:174) and implements R, UserMode64, Frame, SameDom, CanonSucc and CodeFits as its own Bool checks. The mutation self-test shows that each clause of the checker is live. Nothing shows that the checker's clauses are the compiled `R`/`UserMode64`/`Frame`, and no soundness lemma `check = true → R` exists. §5.2 itself requires such lemmas for every Bool checker. One divergence is visible and harmless: the checker demands that all 40 registers are present, which compiled UserMode64 dropped. A transcription slip in the other direction would go unnoticed. So the evidence is for 'a hand transcription of R as of round 1'. D does not say this.",
      "evidence": "`grep -n 'import\\|KrakenRefinement' satisfiability/Lockstep.lean`: imports Out.Main, Kraken.X64.{Parser,PrintATT,OmniSemantics,WP.Host}, Lean.Data.Json; no KrakenRefinement. Lockstep.lean:174 `def csAttr`.",
      "suggested_fix": "Say in §5.6 that the checker is an independent transcription, checked by mutation and not linked to Statement/. In M2/M3, make the lockstep checker import Statement.Defs and decide the compiled clauses (they are decidable on concrete states once the register map has closed-form lookups), or give it the §5.2-style soundness lemma. That turns the satisfiability evidence into evidence for the frozen R."
    },
    {
      "id": "H-3",
      "severity": "minor",
      "kind": "drift",
      "location": "D:461 (§2.5 option table, row (a) 'Cost'); D:1626-1627 (Risk 3); D:1605 (§8 D-A, option (c))",
      "claim": "(a) … That means re-running its proofs with the extra conjunct, which its symbolic executor discharges from hypotheses. / Risk 3: about 300 leanVM statements affected.",
      "issue": "D gives three different costs for the user's open decision D-A. The §2.5 table still has the round-1 cost ('re-running its proofs with the extra conjunct'), which reviewer E showed was understated. §2.5's 'The real cost' paragraph and §8 D-A give the round-2 cost: leanVM's ~300 lemmas stay unchanged under eventually_step1C_of_inv, plus one per-step invariant. Risk 3 still says 'about 300 leanVM statements affected', which is the round-2 cost that the lifting lemma superseded (DEFENCE 'E-2, restated cost'). A user who reads only the table or the risk list decides on the wrong number.",
      "evidence": "D:461, D:496-507, D:1605, D:1626-1627; DEFENCE 'Round 2, STATEMENT-DRAFT sync': 'My round-2 text (\"~300 statements change\") is superseded within this round.'",
      "suggested_fix": "Replace the cost cell of row (a) with the §8 text, and restate Risk 3 as 'D-A unresolved; per-step invariant unmeasured → M3 → G4a'. See also observation H-11 on option (c)."
    },
    {
      "id": "H-4",
      "severity": "minor",
      "kind": "spec",
      "location": "D:1005 (§4.2 Claim E TCB, row 'Composition glue'); compare D:1161 (G2a) and D:1593-1595 (I-2 consequence)",
      "claim": "Composition glue: The same Host instance (prog, layout, gotSlot) as leanVM's verify_correct instance.",
      "issue": "This contradicts D's own findings. verify_correct is stated for every `[Host]` (Xmss.lean:136-177), and G2a records that leanVM has no Lean Host instance. The only concrete Host leanVM produces comes from elf_witness.py, and I-2 shows its layout is wrong for xmss_verify and wots_leaf. Claim E must instead instantiate verify_correct at our ELF-derived Host and re-discharge its Placed/GotAt/BytesAt hypotheses there. That is the reason elf_witness.py can leave the TCB at all (§4.2 last paragraph). As written, the row puts the broken witness into the glue. The section also never says that Claim E for xmss_verify/wots_leaf is impossible until D-B, because Encodable fails at the true layout (§7). The reader learns this only from §4.5 and §7.",
      "evidence": "D:1161 'leanVM has no Lean Host instance and no Lean KAT state'; D:1593 'Encodable is unsatisfiable at the true layout for these two functions'; ISSUES.md:147-161.",
      "suggested_fix": "Glue row: 'Host built from the ELF (layout = ELF sizes, gotSlot = ELF GOT); verify_correct instantiated at it, with its Placed/GotAt hypotheses discharged by the per-binary checks; elf_witness.py's Host is not used.' Add a line under Claim E: 'For xmss_verify and wots_leaf, Claim E is blocked until D-B (I-2).'"
    },
    {
      "id": "H-5",
      "severity": "nit",
      "kind": "quality",
      "location": "D:987 (§4.1 row 'Statement definitions'); D:985 (row 'Post-processing T1–T4')",
      "claim": "Statement definitions: xstep, runN, memKey, Canonical, CanonSucc/step1C, SameDom, ProgIn, R and its parts, Frame, UserMode64, userInit, SupportedTarget.",
      "issue": "The list leaves out compiled definitions that bound what is claimed: `PopToRsp` (excluded in every statement), `Encodable`/`CodeFits`/`ctxAt`/`codeBytes`/`byteAddr` (a hypothesis that is too strong narrows Claim G silently), `Pinned`, `csAttr`, `userInitVal` (the actual name), `tracked`/`flagMask`/`gpr`/`gprGet?`/`zmmVec` (which register is which), and `CodeConsistent`/`CodeDisjoint`. 'R and its parts' covers some of them, but not PopToRsp, Encodable or CodeFits. The T2 description also omits the script's third T2 edit, the `letI : SailChoice := ⟨trivialChoiceSource⟩` inserted into `Out.lean`'s `main` (postprocess_model.py, OLD_MAIN/NEW_MAIN). That edit is harmless and off the step path, but the row presents itself as the complete edit list.",
      "evidence": "Defs.lean; scripts/postprocess_model.py lines 92-100.",
      "suggested_fix": "List the definitions by name, or write 'every definition in Statement/Defs.lean', and name PopToRsp and Encodable explicitly. Add the `main` edit to T2."
    },
    {
      "id": "H-6",
      "severity": "minor",
      "kind": "process",
      "location": "D:6-15, D:268, D:478, D:985, D:1109, D:1338-1340 (§5.6 'Not committed'), D:1450, D:1490; Witness.lean docstring of popRsp_step1C",
      "claim": "Evidence paths under <run>/ (stmt-work/axioms.out, stmt-work/XPopRsp.out, probe-D/, fix-r1/bv2.lean, model-postprocess.diff, SATISFIABILITY*.md, ISSUES.md, CORPUS.md, TOOLCHAIN.md, STATEMENT-DRAFT.md); SATISFIABILITY-2 harness and results 'Not committed by that agent'.",
      "issue": "The committed design (a6ffb1c) and a committed Lean docstring rest on files in a session scratch directory under /tmp, which a reboot or cleanup removes. Among them: the axiom audit of the 35 theorems, the pop %rsp model run, the bv_decide axiom probe, the kernel-cost probes and all the agent reports. The headline evidence of §0/§5.6 (Lockstep.lean, run2.py, summary2.json, postcheck2.json, fault-injection2.json, i1-and-c10.json, satisfiability/README.md) is untracked in KR (`git status`). Settled decision 9 (pinned and re-checkable) and decision 11 (commit at milestones) are therefore not met for the evidence the user is asked to sign off on.",
      "evidence": "`git status --short` in KR: `M satisfiability/README.md`, `?? satisfiability/Lockstep.lean`, `?? satisfiability/results/{summary2,postcheck2,fault-injection2,i1-and-c10}.json`, etc.",
      "suggested_fix": "Commit the round-2 satisfiability files. Copy the cited <run> artefacts (axioms.out, XPopRsp.{lean,out}, bv*.lean, probe-D outputs, the agent reports) into KR, for example `doc/evidence/`, and re-point D's citations and the Witness.lean docstring to repository paths."
    },
    {
      "id": "H-7",
      "severity": "nit",
      "kind": "drift",
      "location": "D:1516 (M2 row), D:1424 (§6.1 'Proof/ refinement_of_stepSim'), D:1517 (M3 exit), D:915 and §5.1 G1",
      "claim": "M2: R, userInit, Frame, MemSpec (§5.2), …, R_total, R_determines.",
      "issue": "The plan does not match what is done. R, userInitVal/UserMode64, Frame and MemSpec are compiled, and R_determines is proved as `rDetermines` (Main.lean:211). Only RTotalStatement and the remaining work remain in M2. The names R_total/R_determines/R_of_project are the round-1 names that DEFENCE says were replaced. §6.1 places refinement_of_stepSim under Proof/, but it is in Statement/Main.lean:138. M3's exit 'pass criteria of §4.4 / §5.3' has a number for GT-acl2 (≥ 10,000 cases per form), but §5.3 gives none for lockstep ('a minimum count'). M3 also does not credit what SATISFIABILITY-2 already delivered (the fork + v4.36 harness, search walker, three sources, mutation self-test).",
      "evidence": "Main.lean:138, :211; MemSpec.lean; UserInit.lean:54; D:1220.",
      "suggested_fix": "M2: 'RTotalStatement; encoder; Bool checkers; G-enc; G1; G2a' (definitions done in e3f4c08). Rename to RTotalStatement/rDetermines throughout. Move refinement_of_stepSim in §6.1. Give §5.3 a numeric per-form coverage minimum, and mark in M3 which lockstep items are already met."
    },
    {
      "id": "H-8",
      "severity": "nit",
      "kind": "drift",
      "location": "D:1255-1257 (§5.4 last paragraph)",
      "claim": "The 64 MiB .bss means the verifier's G2 needs a region-based dmem representation in the kernel (§5.2). Its concrete ExtHashMap would be too large.",
      "issue": "This is the round-1 rationale that DEFENCE F-1 says was withdrawn. §5.2 now says every program needs MemSpec, because no ExtHashMap is ever evaluated in the kernel. Size is not the reason.",
      "evidence": "DEFENCE 'F-1 … The round-1 rationale … is withdrawn'; D:1187-1191.",
      "suggested_fix": "Replace with: 'The 64 MiB .bss is one zero region of the MemSpec (§5.2); like every witness, it is never evaluated as a map.'"
    },
    {
      "id": "H-9",
      "severity": "nit",
      "kind": "process",
      "location": "D:941-948 (§3.8 address size); §8 decisions table",
      "claim": "If the user confirms the narrowing, address_size = .W64 joins PopToRsp in ProgIn. This narrows settled decision 5.",
      "issue": "A change to a settled user decision waits on user confirmation, but §8's table, which is meant to list every decision, does not contain it. The user will not see it among the D-* items.",
      "evidence": "D:1601-1611 (D-A…D-G only).",
      "suggested_fix": "Add a row D-H: 'Narrow decision 5 to address size W64 (corpus uses none); default: narrow in S only (current), not in ProgIn.'"
    },
    {
      "id": "H-10",
      "severity": "nit",
      "kind": "quality",
      "location": "D:3-11 (status header), D:267, D:1109, D:1240, Statement/Defs.lean:34",
      "claim": "",
      "issue": "Small fidelity slips. (a) D:3 says 'Nothing here is compiled.', and the next sentence says that four sections are quoted from compiled code. D:8-9 is a broken sentence ('Results still being produced are All evidence agents have reported …'). (b) D:267 says 'all 35 theorems depend only on the standard axioms'. Statement/ has 48 theorem declarations, and axioms.out lists 35. The 13 others (e.g. gprs_eq, zmms_eq, flags_eq, mem_allRegisters, exe_eq, loadP, region_find?, getElem?_foldr_insert_aux) are helpers that are mostly covered transitively. (c) D:1109 calls `model-postprocess.diff` '189 lines'. That is TOOLCHAIN's count of changed lines; the file has 1,318 lines. (d) D:1240 gives the Kraken asm tests as 1081/1167. SUMMARY.md's 67 test rows sum to 1,166 instructions, of which 1,081 are supported. CORPUS.md:156 says 1167. (e) Statement/Defs.lean:34 cites `Out/Main.lean:106` (v4.29); the vendor line is 107, and §1.2 says Statement/ cites vendor lines only.",
      "evidence": "grep counts as stated; `wc -l <run>/model-postprocess.diff`; SUMMARY.md rows 1-103; `grep -n sailTryCatch vendor/x86isa/Out/Main.lean` gives 107.",
      "suggested_fix": "Fix the header. Say 'the 35 audited theorems (helpers covered transitively)', or extend Axioms.lean to all 48. Write '189 changed lines'. Reconcile 1166 and 1167. Re-cite Defs.lean:34 to vendor :107."
    },
    {
      "id": "H-11",
      "severity": "observation",
      "kind": "spec",
      "location": "D:505-507, D:1605 (D-A option (c): 'where the lifting lemma does not help')",
      "claim": "Under (c), a fixed Kraken would need the same invariant inside leanVM's existing proofs, so (c) is now the more expensive option for leanVM.",
      "issue": "This holds only if the fixed Kraken replaces step1 in place and leanVM keeps no copy of the old relation. If the fix makes non-canonical successors False, then step1_fixed s Q is (per form) step1_old s (Q ∧ canonical-condition). The same induction as eventually_step1C_of_inv then lifts leanVM's old proofs, provided the old relation stays available (in the fork, or as a leanVM definition). The comparison is reasoned, not shown. D labels the per-instruction invariant as inferred, but not this cost ranking. It does not change the recommendation, since (a) is the default either way.",
      "evidence": "Main.lean:90-104 (the proof uses only step1_conj/all_imp, which hold for any Effects-based step).",
      "suggested_fix": "Mark the (c)-is-costlier sentence 'inferred'. Add: 'unless the old step1 is kept alongside the fixed one, in which case the same lifting lemma applies'."
    }
  ]
}
```

## Prose

**Closure.** I checked each E/F finding against the code, the results files or the vendored model, not
against the defence. All are closed. The A-1 residual is closed in Lean (`popRsp_step1C`,
`PopToRsp` inside `ProgIn`) and by the model run. C-10 is closed by the vendor source and by the executed
`c10_movaps_unaligned` run.

**Fidelity.** The compiled-code quotes in §2–§3 are exact. Every theorem file:line in §2.2 is correct.
The witness values, TOOLCHAIN build numbers, CORPUS mnemonic numbers, ISSUES I-2 numbers, commits and
vendor line re-citations check out. The defects are of two kinds:
- counting and wording: §0's mixed populations (H-1), the 35/48 theorems, 1166/1167, '189 lines' (H-10);
- one unstated gap in what the satisfiability evidence covers. The checker is a transcription of R, not
  the compiled R (H-2).

**TCB (§4).** T1–T4 are described accurately against `postprocess_model.py`. Only the `main` letI is
missing, and it is harmless (H-5). I checked that T4's `Out.Logging` is imported only by `Out.Main`,
not by the step cone. I checked that lean-sail's `match_bv` (which would emit `bv_decide`) is never
used by the model (0 occurrences), so no `bv_decide` axiom can enter through the vendored library.
SailChoice/`@[nospecialize]`, the lean-sail patch, the encoder analysis, G-enc, and the Claim G vs
Claim E split are all correct. The Claim E glue row is the one place where the I-2 and G2a findings
were not carried through (H-4).

**Plan.** The decisions table and the milestones agree on the freeze timing (D-D: after M3 and the M5
pilot). M0's draft part and M4 are correctly marked done. The M2 work list and the package layout lag
behind what e3f4c08 already contains (H-7). The D-A cost is stated three different ways (H-3).

**Not checked.** I ran no Lean, and I did not rebuild the satisfiability runs. I relied on reviewers
E and F, without re-checking, for the hand-written Sail inventory and for leanVM line numbers beyond
those listed above.
