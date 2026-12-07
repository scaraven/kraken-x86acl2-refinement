# Review r2-E: statements, relation, vacuity and trust chain (re-review of round 1)

Reviewer E, round 2. Read-only; this file is the only thing written. No Lean was built or run by me.
Paths: `D` = `/home/devops/riscv-fuzz/kraken-refinement/doc/DESIGN.md` (round 1, mtime 13:07),
`KR` = `/home/devops/riscv-fuzz/kraken-refinement`, `X` = `KR/vendor/x86isa/Out`,
`<run>` = this directory, `LV` = `/home/devops/leanEthereum/leanVM/formal`.

```json
{
  "clean": false,
  "summary": "Round 1 repaired the statement shape: SameDom makes refinement follow from step_sim (A-2 closed, I re-did the induction), the statements use real fork names (A-3/C-6 closed; Host.prog, Host.exe, Host.addrOf, Host.layout.instrSize k, step1 Host.exe, Eventually all exist with the shapes used), userInit is a literal at CPL 3 (C-4/C-9 closed), and the TCB is split into Claim G / Claim E (B-4/B-6 closed). The three user-decision deferrals on my scope (D-A, D-B, D-C) are fairly written and I accept them, with corrections to D-A. Not clean, for four reasons: (1) the headline non-vacuity evidence was run against a different relation than the one now specified, and the new mode clause has never been executed; (2) the central provisional hypothesis `Eventually step1C` has no witness before the freeze, and its cost to leanVM is understated; (3) the alignment claim carried from C-10 is refuted by the model source, which removes a class of Kraken bugs from what the theorem catches; (4) the interim `step1C` statement is still false for `pop %rsp`.",
  "prior_findings": [
    {"id": "A-1", "disposition": "deferred (D-A)", "verdict": "deferral accepted; carried over for one residual defect and a cost correction", "note": "See findings A-1 and E-2 below. The canonicity gap itself is now also shown by execution (KR/issues/1-noncanonical-control-transfer), which D does not yet say (E-7)."},
    {"id": "A-2", "disposition": "fixed", "verdict": "closed", "note": "D §2.2 (StepSimFor/RefinementFor, near D:280-295) put SameDom in both conclusions. I re-did the induction on Eventually (fork Kraken_OmniSemantics.lean:13-21): the done case needs rflags present, which R.flags gives; the step case composes Frame through SameDom. R_determines takes SameDom as a hypothesis."},
    {"id": "A-3", "disposition": "fixed", "verdict": "closed", "note": "Checked every fork name used in D §2.1-§3.1 against <run>/fork: class Host {prog, layout, gotSlot, addr_determines_offset} (Kraken_X64_WP_Host.lean:24-30), Host.exe :34, Host.addrOf :36, Labels instance :38, Layout.instrSize : Nat → Nat indexed by directive index (Layout-fork.lean:40-43, 47-51), step1 [Layout] [Labels] (Kraken_X64_OmniSemantics.lean:36-38). The sketches are still uncompiled (E-6)."},
    {"id": "A-4", "disposition": "deferred (D-B)", "verdict": "deferral accepted", "note": "The write-up is fair. Option (iii) is correctly ruled out: any transfer between leanVM's layout and the ELF layout moves label and return addresses. One gap: the default (i) is work in leanVM, so M2's exit criterion 'G1 at the real ELF layout' for xmss_verify depends on another repository; D names no fallback program. Reviewer B's listing covers the signatures file, so sphincs_verify has no empty align under GNU as; say that G1 starts there."},
    {"id": "A-5", "disposition": "fixed", "verdict": "closed, with nits", "note": "Frame (D:460-464), FlagsAgree, CodeFits, Encodable, SupportedTarget/Form, literal userInit are all given. flagMask 0xCD5 and the CR0/CR4/EFER literals are arithmetically right. Remaining gaps are in E-4 (Form has no address-size component) and E-8 (haltAddrReg has no userInit value)."},
    {"id": "A-6", "disposition": "rebutted (moot)", "verdict": "closed; rebuttal is good", "note": "X/Defs.lean:16-19 has `@[nospecialize] class SailChoice where src : ChoiceSource` and `variable [SailChoice]`; :358-359 define SailM/SailME over SailChoice.src. KR/KrakenRefinement/Smoke.lean:35 has the rfl example. No univChoice remains in D."},
    {"id": "A-7", "disposition": "fixed", "verdict": "closed, except that hypothesis 5 has no early witness", "note": "D §3.6 (D:571 ff.) lists the five extra hypotheses. D says G2 witnesses 'each of these', but hypothesis 5 (Eventually step1C) is G4 at M7. Folded into E-2."},
    {"id": "A-8", "disposition": "fixed", "verdict": "closed for the step count; the DEFENCE's address-size remark is wrong", "note": "count+1 is right (X/String0.lean) and matches the 6-step run. The DEFENCE sentence 'the address-size-32 case cannot be encoded' is false on the fork: see E-4."},
    {"id": "B-1", "disposition": "deferred (D-B)", "verdict": "deferral accepted", "note": "I-2 states what is confirmed and what is not. I re-read LV/lean_sig_asm/run/elf_witness.py:40-70: sizes come only from disassembly lines and the only check is sum(sizes) = rsize, which a missing zero-byte entry does not violate. Still not executed with LLVM tools; D says so."},
    {"id": "B-2", "disposition": "fixed (inventory)", "verdict": "closed", "note": "I listed the functions of translator/handwrittenSupport/*.sail and compared with the §4.4 inventory table. Complete apart from trivia (b_not, b_xor, in_list, isEven, bits_to_bool, observe_mem_write). Note for the reader: canonical_address_p, read_rip/write_rip and x86_operation_mode are in the not-re-checked set, and issue I-1 and R's Canonical rest on them."},
    {"id": "B-3", "disposition": "partly fixed, rest deferred", "verdict": "deferral accepted", "note": "`git -C KR log` shows fc9cfe4 with the vendored model; KR/vendor/x86isa/PROVENANCE has the input hash 68e4d98b…. The translator is still uncommitted; §4.4 'Missing, and required before the freeze' lists it as required before the freeze and M1's exit criterion says 'translator committed'. The user can act on it."},
    {"id": "B-4", "disposition": "fixed", "verdict": "closed", "note": "§4.2 lists transcription, loader, process idealisation, data check, composition glue, leanVM's statement; §0 and §4.2 say the tools leave the TCB only once M7 exists."},
    {"id": "B-5", "disposition": "deferred (D-C)", "verdict": "deferral accepted", "note": "Options and costs are right. (b) first is sound as long as Claim E's statement names the bias; §4.2 does ('loaded at bias b')."},
    {"id": "B-6", "disposition": "fixed", "verdict": "closed, one nit", "note": "Gate G-enc exists with a logging rule for encoder changes. leanVM's ingest does use Kraken.X64.Parser.parse (LV/elf/RustcIngest/X64.lean:19), so the round trip tests the right parser. Nit: the gate as written ('bytes GNU as produces for the text Kraken's printer emits') fails for `nop n`, by D's own §5.5; the exception is not in the gate's definition (E-8)."},
    {"id": "B-7", "disposition": "fixed", "verdict": "closed"},
    {"id": "B-8", "disposition": "fixed", "verdict": "closed"},
    {"id": "B-9", "disposition": "fixed", "verdict": "closed", "note": "xstep's docstring and §6.5's build check cover it."},
    {"id": "B-10", "disposition": "fixed", "verdict": "closed, one nit", "note": "The gates now have criteria, but the names T1/T2 collide with post-processing steps T1-T4 (E-8)."},
    {"id": "C-1", "disposition": "deferred (D-A)", "verdict": "as A-1"},
    {"id": "C-3", "disposition": "fixed", "verdict": "closed"},
    {"id": "C-4", "disposition": "fixed", "verdict": "closed as a definition; untested, see E-1"},
    {"id": "C-6", "disposition": "fixed", "verdict": "closed (see A-3)"},
    {"id": "C-9", "disposition": "fixed", "verdict": "closed", "note": "All nine Bool registers of X/Defs.lean are in the userInit table."},
    {"id": "C-10", "disposition": "fixed (relabelled 'inferred')", "verdict": "carried over: the inference is wrong", "note": "See finding C-10 below."}
  ],
  "findings": [
    {
      "id": "E-1",
      "severity": "important",
      "kind": "evidence-does-not-reproduce",
      "location": "D:51-53 (§0 'R is satisfiable for real code … with R holding at every step'), D:509-535 (§3.3), D:901 ff. (§5.5 caveats), DEFENCE 'SATISFIABILITY … R held at every step'",
      "claim": "R is satisfiable for real code. 22 programs ran in both models in lockstep, with R holding at every step.",
      "issue": "The relation that was executed is not the relation the design now specifies, and the list of seven caveats does not say so. The harness checked the round-0 mode clause on Smoke.lean's state; round 1 replaced that clause with a literal `userInit` that differs in every control register, and that state has never been run through the model. The user's first priority (the start relation is satisfiable by real programs, and the model then runs them) therefore has no evidence for the mode half of R as written. The same holds for the three clauses that did not exist in the harness: Frame, SameDom and the one-past-the-end part of CodeFits.",
      "evidence": "<run>/SATISFIABILITY.md 'σ construction': 'Smoke.lean's app-view, 64-bit setup: sail_model_init, …, initialise_64_bit_mode, CR4 |= 0x600'; 'UserMode64 covers app_view, ms, fault, handle_exceptions, enable_peripherals, inhibit, n64_bit_modep, CR4&0x600, rflags bit1=1, TF=0 and AC=0'. Under the trivial source that state has CR0 = 0, CR4 = 0x600, EFER = LMA only (X/Main.lean:42-50), CS selector 0, hence CPL 0, and rflags = 0x2. The §3.3 table now requires CR0 = 0x8005_0033 (PG, WP, AM set), CR4 = 0x620, EFER = 0xD01, CS = 0x33 (CPL 3), SS = 0x2B, a full CS attribute word, rflags 0x202. D:511-512 itself says 'These are proposed values; milestone M2 tests them'. CPL is read in X/JumpAndLoop.lean (8 uses) and X/DecodingAndSpecUtils.lean:508-518. The issue-1 harness is also on the old state (KR/issues/1-noncanonical-control-transfer/XRet.lean: 'with the satisfiability harness's UserMode64 setup').",
      "suggested_fix": "Before the design is signed off, rerun the 22-program lockstep on the vendored v4.36 model with σ built from the literal userInit and with checkR extended by Frame, SameDom and the one-past-the-end canonicity; the v4.36 harness already exists (XRet.lean), so this is hours, not a milestone. Until then, change §0 to say the runs used the round-0 mode clause at CPL 0, and add that as caveat 8 in §5.5. Reason: this is the only evidence offered that R is inhabited by real code, and it currently supports a relation the document has withdrawn."
    },
    {
      "id": "E-2",
      "severity": "important",
      "kind": "spec",
      "location": "D:365 (D-A option (a) cost), D:571 ff. (§3.6), D:800-806 (§5.1 G2/G4 and 'gate for freezing'), D:1044 ff. (milestones), §8 D-A",
      "claim": "leanVM must prove `Eventually step1C …` … re-running its proofs with the extra conjunct, which its symbolic executor discharges from hypotheses. / §5 is the gate for freezing the statements.",
      "issue": "Under the provisional D-A, `Eventually step1C post s` is the hypothesis that carries all of leanVM's content, and nothing shows it can be met for a program we care about until G4 at M7, two milestones after the freeze. That contradicts §5.1's own sentence that §5 gates the freeze, and §3.6's sentence that G2 witnesses each of the five extra hypotheses (the fifth is this one). The cost in the decision table is also understated, so the user is choosing on wrong numbers: `step1C` is a different transition relation, so every intermediate `Eventually (step1 Host.exe) …` lemma in leanVM changes statement, not only the top theorem, and the fork's step tactics are keyed on `step1`. Option (c) has the same cost, since after a Kraken fix the same canonicity facts must be discharged at every stack and transfer step.",
      "evidence": "`grep -rn 'Eventually (step1' --include=*.lean LV | wc -l` gives 304; `step1` occurs in KR/.lake/packages/Kraken/Kraken/Tactics.lean and Kraken/X64/WP/Basic.lean. LV/lean_sig_asm/NativeRustcX64/Xmss.lean:154-169 has no canonicity or code-placement hypothesis from which pc and rsp canonicity could be discharged, and LV/elf/Elf/X64/Basic.lean:73-75 StackOk admits any rsp up to 2^64 − 8, so each of those lemmas also needs new hypotheses. No general lifting from `Eventually step1` to `Eventually step1C` exists, because Eventually hides the intermediate states.",
      "suggested_fix": "(1) Add a pre-freeze guard G4a at M3: prove `Eventually step1C post s` for one corpus leaf with stack traffic and a `ret` (corpus memcpy or keccak_f) in leanVM's proof style, and record the lines changed; that gives the hypothesis a witness and gives D-A a measured cost. (2) State in D-A that option (a) and (c) both touch about 300 leanVM lemma statements and the fork tactic layer, and that leanVM's theorems gain hypotheses (canonical stack range, canonical retAddr, code at canonical addresses). (3) Prove once, on our side, that step1 is conjunctive (`step1 e s Q → step1 e s Q' → step1 e s (fun x => Q x ∧ Q' x)`, immediate from Effects.All), so that leanVM can supply CanonSucc as a separate per-step fact instead of restating each post. (4) Correct §3.6 and §5.1 so that G2 claims hypotheses 1-4 only. Reason: a theorem whose main hypothesis nobody has instantiated is the vacuity the user asked to rule out, and the decision should be made on the real cost."
    },
    {
      "id": "C-10",
      "severity": "important",
      "kind": "claim-not-in-code",
      "location": "D:490-494 (§3.2 'Alignment'), D:375 ff. (§2.6 table), D:733 ff. (§4.4 'stronger than hardware')",
      "claim": "I infer … that the model's alignment checks (check_alignment? callers, TopLevelMemory.lean:278) fire at the same legacy SSE sites. … AC is pinned to 0, so #AC never fires.",
      "issue": "The two sentences contradict each other, and the first is false. In this model the only alignment check on movaps/movdqa is the #AC-gated one. R pins AC = 0, so under R the model never faults on an unaligned aligned-SSE access; real hardware raises #GP regardless of AC. Soundness of step_sim is unaffected, because Kraken is the stricter side (`gp_unaligned` is False). But the consequence for coverage is the opposite of what §3.2 suggests: a Kraken aligned-move form that lacks `checkAlign` (Kraken succeeds where hardware faults) would be proved correct by step_sim and passed by lockstep. This is a 'model stronger than hardware' false-assurance source that §4.4 does not list and §2.6 does not count as missed. AC cannot be pinned to 1 instead: with AM = 1 and CPL 3 every unaligned ordinary access would then model-error.",
      "evidence": "X/MoveSse.lean:288-290: `let inst_ac? : Bool := true` passed to x86_operand_from_modr_m_and_sib_bytes; X/DecodingAndSpecUtils.lean:548: `check_alignment? ← inst_ac? && (← alignment_checking_enabled_p ())`; :508-518: alignment_checking_enabled_p = CR0.AM ∧ rflags.AC ∧ CPL = 3; X/TopLevelMemory.lean:279-281: the :UNALIGNED-LINEAR-ADDRESS error is raised only when check_alignment? is true. D:535 pins f[18] = false. SATISFIABILITY ran movaps only with an aligned rsp, so execution says nothing here. Not run by me; this is from reading the vendored Lean.",
      "suggested_fix": "Replace the inference by the fact; add a row to §2.6 ('Kraken omits an SSE alignment check: not caught, x86isa at AC = 0 does not fault either; only hardware test T2 can catch it') and an item to §4.4's stronger-than-hardware list; add unaligned operands for every aligned-move form to the hardware gate. The corpus is built with SSE off, so this does not affect the leanVM programs, which is worth saying. Reason: the document's stated purpose includes telling the user which Kraken bugs the theorem cannot see."
    },
    {
      "id": "A-1",
      "severity": "important",
      "kind": "spec",
      "location": "D:264-271 (CanonSucc, step1C), D:370-373 ('stronger than strictly needed'), D:596 (Form)",
      "claim": "A simpler CanonSucc (canonical pc and rsp in every successor) is stronger than strictly needed.",
      "issue": "Deferral accepted, and the interim statement does repair the round-0 counterexamples: I checked ret, call, push, pop to a non-rsp destination, and direct and indirect jumps against the model's checks. It is still too weak for one form. CanonSucc looks at the final rsp; the model checks the intermediate rsp + 8. For `pop %rsp` these differ, so `StepSimFor S` is false for any S containing that form.",
      "evidence": "Fork Semantics-fork.lean:640-644: `.pop dst` sets rsp := rsp + w.bytesv and then `s.set dst val`, so with dst = rsp the final rsp is the popped value. The model's pop calls add_to_sptr on rsp + 8 (X/DecodingAndSpecUtils.lean:149-157; KR/issues/1-noncanonical-control-transfer/XRet.out: 'pop %rax, rsp=0x00007ffffffffff8: ERROR … :NON-CANONICAL-STACK-ADDRESS'). Counterexample: pc at `pop %rsp`, rsp = 0x0000_7FFF_FFFF_FFF8, the 8 bytes there in dmem holding 0x1000. Every dmem key is canonical, R is satisfiable, step1C holds (pc' canonical by CodeFits, rsp' = 0x1000), and the model throws. The model run for exactly `pop %rsp` was not done; the pop %rax run shows the check.",
      "suggested_fix": "Either exclude `pop %rsp` from targetForms with this reason recorded in Supported.lean (rustc does not emit it), or use the precise per-instruction condition. Add to the D-A text that CanonSucc's sufficiency is a per-form obligation checked when a form enters targetForms. Reason: the statement is to be frozen with SupportedTarget, and a false instance blocks M6 the same way the original gap would have."
    },
    {
      "id": "E-4",
      "severity": "nit",
      "kind": "claim-not-in-code",
      "location": "DEFENCE 'A-8: … The address-size-32 case cannot be encoded, because Kraken's AddrExpr has no address-size override'; D:596 (Form), D:147",
      "claim": "The address-size-32 case cannot be encoded.",
      "issue": "False on the fork. Every instruction carries an address size: `Instr.regular (address_size : Width) (operation_size : Width) …`, and the semantics uses it for effective addresses and string pointers. W32 is the 0x67 prefix that settled decision 5 keeps in scope; W8 and W16 are also values of the type and have no 64-bit encoding. D never says how `Form`/`formOf` treat this component, and the Form sketch has only an operand width.",
      "evidence": "<run>/fork/Syntax-fork.lean:291-293; Semantics-fork.lean:187-188, 481-489, 601-602, 622-623, 1039.",
      "suggested_fix": "Give Form an address-size field restricted to W64 and W32 (or W64 only, as an explicit narrowing of decision 5 for the user to confirm), make formOf return none otherwise, and decide the addr32 rep count-0 case that Kraken leaves undefined. Correct the DEFENCE sentence."
    },
    {
      "id": "E-5",
      "severity": "nit",
      "kind": "spec",
      "location": "D:302-304 (R_total), D:331 (the [Host] row)",
      "claim": "R_total: every reasonable Kraken state has an x86isa partner.",
      "issue": "R_total is false as stated when two instructions overlap after the layout wraps at 2^64 and their bytes disagree. `addr_determines_offset` only forbids two directives with the same start address, and a single `.word n e` directive can be arbitrarily large.",
      "evidence": "Layout-fork.lean:47-51: `.word bytes _` has size `bytes`. Take start = 0 and prog = [instr (xor eax,eax), word (2^64 − 3) e, instr (xor eax,eax)] with both instruction sizes 2. The addresses are 0, 2, −1 and 1: all distinct, so a Host exists; every code address and one-past address is canonical, so CodeFits holds; dmem is empty. CodeAt then demands address 0 to hold both 0x31 (first byte of the first instruction) and 0xC0 (second byte of the third). No σ exists. step_sim is unaffected (it is vacuous there). Reasoned from the definitions, not compiled.",
      "suggested_fix": "Add a hypothesis to R_total (code bytes agree wherever two instructions share an address, or total size < 2^64) and a Bool check for it among the G1 checks. Reason: R_total is the lemma the document cites for non-vacuity of R."
    },
    {
      "id": "E-6",
      "severity": "nit",
      "kind": "spec",
      "location": "§2.1-§2.2, §3.1, §3.3 Lean blocks; §2.7; milestone M0 at D:1048",
      "claim": "A-3: fixed. The statements are now fork-shaped.",
      "issue": "The names are right but the sketches would not elaborate, and nothing requires them to before review sign-off, although the package now builds in under a minute and already has a file that mentions both semantics. Examples: `R.regs : ∀ r : Reg64, σ.regs.get? (gpr r) = some (s.data.regs.get64 r)` is ill-typed, because `RegisterType (gpr r)` does not reduce to `BitVec 64` for a variable r (X/Defs.lean:314-355 is a match on the constructor); `variable [Host]` followed by `∀ [Host] [SailChoice]` inside the definitions binds two instances; §2.7's progress sketch `¬ step1 Host.exe s (fun _ => False)` is true for every state, since Effects.All of a False post is False on `done` and universally quantified on `undefined`, so it states nothing (it should be `step1 Host.exe s (fun _ => True)`).",
      "evidence": "KR/KrakenRefinement/Smoke.lean builds against both libraries (TOOLCHAIN.md); fork Kraken_X64_OmniSemantics.lean:15-27.",
      "suggested_fix": "Make 'Statement/ draft elaborates, with every definition of §2.1-§3.3 present and no sorry' part of M0's exit criterion, and review the elaborated file rather than the Markdown. State regs as sixteen clauses or through a cast lemma. Reason: the remaining statement defects are now of the kind the compiler finds for free."
    },
    {
      "id": "E-7",
      "severity": "nit",
      "kind": "quality",
      "location": "§0 'First result' and D:51-55, D:938 (§5.5 step 3), D:1072 (I-1 status); DEFENCE A-1",
      "claim": "I-1 status: found by reading code. It has not been exhibited by execution.",
      "issue": "Stale, in the direction of understating. The repository now holds the exhibit on both sides: Kraken proves `ret` to 0x0000_8000_0000_0000 and a `ret` that leaves rsp = 0x0000_8000_0000_0000, with the standard three axioms, on the fork and upstream; the vendored model faults on the same bytes and states.",
      "evidence": "KR/issues/1-noncanonical-control-transfer/ForkRet.out ('ret_to_noncanonical_eventually' depends on axioms: [propext, Classical.choice, Quot.sound], likewise ret_rsp_noncanonical and jmp_to_noncanonical), UpstreamRet.out, XRet.out (':BAD-RETURN-ADDRESS TOS', ':NON-CANONICAL-STACK-ADDRESS', JMP-ADDR, CALL-RIP). The files are dated 13:07-13:09, the same minutes as D. I did not rebuild them. `issues/` and `doc/` are untracked in git.",
      "suggested_fix": "Update I-1, §0 and §5.5 to cite the exhibit, state its limits (trivial choice source, old harness state, `call` not proved on the Kraken side), and commit `issues/`."
    },
    {
      "id": "E-8",
      "severity": "nit",
      "kind": "quality",
      "location": "D:333 ('CodeFits, §3.4'), §0 'First result' ('§2.2'), D:631 ('§4.3 inventory'), §4.1 table vs §4.4 gates and §9 (T1/T2), §3.3 table, D:675 (G-enc), §4.1 T2 row",
      "claim": "",
      "issue": "Small drift inside the document. (a) Wrong cross-references: CodeFits is in §3.1, the canonical-successor condition in §2.1/§2.5, the hand-written inventory in §4.4. (b) T1 and T2 name both post-processing steps and test gates; the Claim G table uses both meanings in adjacent rows ('T2 makes the model generic' and 'T2 hardware/SDE tests'). (c) `haltAddrReg` is a register (X/Defs.lean:315), is not Tracked and so is Pinned to userInit, but the userInit table gives it no value. (d) Gate G-enc compares with assembler output for the text Kraken's printer emits, which §5.5 says is wrong for `nop n`; the exception belongs in the gate. (e) The rfl recovery is in KrakenRefinement/Smoke.lean:35, not test/ModelSmoke.lean.",
      "evidence": "As cited.",
      "suggested_fix": "Fix the references; rename the gates (for example GT-acl2, GT-hw); give haltAddrReg a value or leave it free with msrs-style treatment; write the `nop` exception into G-enc."
    }
  ]
}
```

## Prose

**What I checked independently.** Fork names and shapes used in the Lean sketches, against
`<run>/fork/` (all exist as used). The composition argument for `refinement_of_stepSim` with
`SameDom`. The canonicity checks of the model for each transfer and stack form against `CanonSucc`.
The model's register list against `Tracked`/`Pinned`/`userInit`. The arithmetic of the literals.
What SATISFIABILITY actually built and checked, against what §0 and §5.5 say about it. The CORPUS
headline table against `CORPUS.md` §0 (matches). The vendored model's `SailChoice` edit and the
commits and provenance file. The hand-written Sail inventory against the files. leanVM's ingest
parser, `elf_witness.py` size logic, `verify_correct`'s hypotheses and `StackOk`.

**Deferrals.** D-A, D-B, D-C and the rest of B-3 are sound deferrals that the user can act on, and
the recommended options are reflected consistently through §2, §5, §7 and §8. D-A needs its cost
corrected and an early witness (E-2) and one excluded form (A-1). D-B's default depends on leanVM
changing its tooling; the plan should name a first program that does not wait for it.

**Satisfiability by the programs the user cares about.** At instruction level the picture is
honest: signatures and DA are covered at mnemonic level, the current verifier needs Kraken additions,
and XMSS is blocked on I-2. What is missing is evidence for the relation as now written (E-1) and
for the `step1C` hypothesis (E-2). Neither needs a new idea; both need a run or a small proof before
the statements are signed off.

**Not checked.** I ran no Lean. I did not re-verify the count+1 `rep` reading, the hand-written Sail
against ACL2, the fork's `leave`/16-bit push and pop forms against `CanonSucc`, or whether the DA
corpus has empty aligns.
