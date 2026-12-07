# REVIEW r2-F: fidelity and feasibility re-review (DESIGN.md round 1 + DEFENCE amendments)

Reviewer F, round 2. Read-only. Sources checked: `<run>/fork/*` (fork 6930e39c), upstream Kraken
566929d1, `kraken-refinement/vendor/x86isa/Out` (target) and `sail-x86-from-acl2/lean/Out` (v4.29),
leanVM at 554e31c203, `kraken-refinement/{satisfiability,issues,test,KrakenRefinement}`,
CORPUS.md, SATISFIABILITY.md, TOOLCHAIN.md, `/home/devops/riscv-fuzz/acl2`. No Lean was run;
the evidence below is code reading plus the existing `.out` files.

```json
{
  "clean": false,
  "summary": "All ten C findings and all twelve D findings are closed: fixed in the text, or deferred to a user decision with sound reasons (C-1 -> D-A, D-6 -> D-D). Most new factual claims match the sources. Four new problems matter. (1) The '64 MiB .bss needs region-based dmem' consequence has no design behind it. Its rationale, size, is also wrong: by §5.2's own rule, no concrete ExtHashMap may be evaluated in the kernel, so XMSS's ~10 KB witness needs the same treatment, and so does the model side. (2) G2 assumes a leanVM Host instance and KAT state that do not exist in Lean. The M2 exit criterion has no budget, and it depends on an external leanVM fix (I-2). (3) §0/§5.5 claim R was shown satisfiable, but SATISFIABILITY checked the round-0 R (CPL 0, per-bit UserMode64), not §3's R. (4) The I-1 status is stale: executed evidence now exists in issues/. There are also minor fidelity errors: DEFENCE A-8's 'addr32 cannot be encoded' is false; the claim that feature flags are harmless fails for `rep bsf`; and `.nopalign` has a pad field.",
  "prior_findings": [
    {"id": "C-1", "disposition": "deferred (D-A)", "verdict": "closed: deferral accepted", "how": "step1C/CanonSucc (§2.1) covers every data-dependent fault I could find. ret/call/jmp targets are covered by the canonical pc. push/pop/ret rsp is covered by the canonical rsp: add_to_sptr checks the new rsp (Out/DecodingAndSpecUtils.lean:149-157). Memory operands are covered by canonical dmem. The fall-through end is covered by CodeFits. An unresolved label = -1 = 0xFFFF…FFFF is canonical. The option table and default are actionable by the user."},
    {"id": "C-2", "disposition": "fixed", "verdict": "closed", "how": "grep: Effects.All at Kraken/X64/OmniSemantics.lean:15, step1 at :74"},
    {"id": "C-3", "disposition": "fixed", "verdict": "closed", "how": "String0.lean:54-55 (counter==0 -> write_iptr), :88-94 (counter-1 / write_iptr), v4.29 copy; SATISFIABILITY rep movsb rcx=5 -> 6 steps"},
    {"id": "C-4", "disposition": "fixed", "verdict": "closed (nit in F-10)", "how": "§3.3 literal table. CR0 0x80050033 = PE MP ET NE WP AM PG; CR4 0x620 = PAE OSFXSR OSXMMEXCPT; EFER 0xD01 = SCE LME LMA NXE; CS 0x33/SS 0x2B -> CPL 3. n64_bit_modep reads only EFER.LMA and CS.L (vendor OpcodeExt.lean:84-93). The _update_code_segment_descriptor_attributesbits_{l,d,p,dpl,…} helpers exist."},
    {"id": "C-5", "disposition": "fixed", "verdict": "closed", "how": "11 sailThrow lines; 51 asserts; Out.lean writes ms/fault"},
    {"id": "C-6", "disposition": "fixed", "verdict": "closed", "how": "Statements use [Host], step1 Host.exe, total Labels. Host fields and instances match Kraken_X64_WP_Host.lean:24-38."},
    {"id": "C-7", "disposition": "fixed", "verdict": "closed", "how": "<run>/fork has Kraken_X64_OmniSemantics.lean, Kraken_X64_WP_Host.lean, Kraken_OmniSemantics.lean; Placed at leanVM formal/elf/Elf/X64/Basic.lean:94"},
    {"id": "C-8", "disposition": "fixed", "verdict": "closed", "how": "§1.2 memory keying spells out ea_to_la -> rml -> rb"},
    {"id": "C-9", "disposition": "fixed", "verdict": "closed", "how": "Defs has 9 Bool registers: app_view is true and the other 8 are false, as listed"},
    {"id": "C-10", "disposition": "fixed", "verdict": "closed", "how": "§3.2 'Alignment' is labelled inferred, and lockstep is named as the check"},
    {"id": "D-1", "disposition": "fixed", "verdict": "closed (residual nit F-7)", "how": "§6.3 cost table plus pilot forms, with thresholds of 2 CPU-min, 8 GB and 300 lines; D-G in §8"},
    {"id": "D-2", "disposition": "fixed", "verdict": "closed", "how": "§6.3 item 2"},
    {"id": "D-3", "disposition": "fixed", "verdict": "closed", "how": "§6.3 item 1, layers (a)/(b); §6.1 Bridge/Model, Bridge/Kraken"},
    {"id": "D-4", "disposition": "fixed (plan)", "verdict": "closed; consequences raised as F-1 and F-2", "how": "§5.2 has Bool checkers, Array images, prefix sums and an M2 measurement"},
    {"id": "D-5", "disposition": "fixed", "verdict": "closed", "how": "§5.3: compiled, search walker, three sources, coverage, mutation self-test"},
    {"id": "D-6", "disposition": "deferred (D-D)", "verdict": "closed: deferral accepted", "how": "The text is already parametric (StepSimFor S). The freeze comes after M5 in both §6.4 and D-D."},
    {"id": "D-7", "disposition": "fixed", "verdict": "closed; G2 grounding raised as F-2", "how": "§5.1 G1-G4 with milestones"},
    {"id": "D-8", "disposition": "fixed", "verdict": "closed", "how": "§8: proof cost first, churn second, each risk with trigger -> milestone -> mitigation. The ranking is sensible."},
    {"id": "D-9", "disposition": "fixed", "verdict": "closed", "how": "vendor Defs.lean:16 `@[nospecialize] class SailChoice`, :358 `abbrev SailM := PreSailM RegisterType SailChoice.src exception`"},
    {"id": "D-10", "disposition": "fixed", "verdict": "closed (wording nit in F-10)", "how": "TOOLCHAIN.md:239-248"},
    {"id": "D-11", "disposition": "fixed", "verdict": "closed", "how": "§8 table D-A..D-G with options, recommendation and default"},
    {"id": "D-12", "disposition": "fixed", "verdict": "closed", "how": "fix-r1/bv2.lean and §6.3 item 6"}
  ],
  "claims_checked": [
    {"claim": "fork push/pop/jmp/call/ret have no canonicity check (Semantics-fork.lean:636-644, 931-941)", "verdict": "holds", "how": "read; call pushes p.upper"},
    {"claim": "fork Layout unindexed, instrSize_pos, no WellFormedLayout", "verdict": "holds", "how": "Layout-fork.lean:40-43"},
    {"claim": "fork step1 [Layout][labels] at OmniSemantics :36-38; Host :24-38; Labels/-1 :467-470, :1078-1081", "verdict": "holds", "how": "read"},
    {"claim": "model RET/CALL/JMP canonical checks, add_to_sptr, add_to_iptr, CPL from seg_visibles[1]", "verdict": "holds in the v4.29 copy; vendored lines shifted (F-8)", "how": "sed on both copies"},
    {"claim": "I-1 not exhibited by execution", "verdict": "stale (F-4)", "how": "issues/1-noncanonical-control-transfer/*.out"},
    {"claim": "CORPUS numbers in §5.4/§0/§3.8 (1803, 3047, 1568, 15769, 59030/59096, 38/13/4/6/5, 85.0/75.7/57.9, 32/~1058 aligns, 46/~200 GOT, 115 red-zone writes, 21,632 B)", "verdict": "holds", "how": "CORPUS.md:19-45, 148-175, 236-283"},
    {"claim": ".bss 64 MiB is the verifier's", "verdict": "partly: CORPUS.md:273 says verifier AND DA (the corpus copy's bump allocator)", "how": "F-1"},
    {"claim": "TOOLCHAIN numbers (55.5 s / 190 s / 2.40 GB / 0.95 s; bf9a5e33, 4 vs 48 commits; Labels x678, step1 x313, Host x~800, gotSlot x42; T1 50 asserts; T4 Logging only)", "verdict": "holds", "how": "TOOLCHAIN.md:15-21, 51-53, 134-157, 239-251"},
    {"claim": "SATISFIABILITY numbers (22 programs, 6,473/6,478, flags_mix 27/32, keccak 6,004, 27/27, xor->add miss)", "verdict": "holds", "how": "SATISFIABILITY.md table and text"},
    {"claim": "verify_correct under [Host], retAddr : Int64 unconstrained, StackOk allows rsp up to 2^64-8", "verdict": "holds", "how": "Xmss.lean:136-177; Elf/X64/Basic.lean:73-75"},
    {"claim": "check-linked-elf rejects TEXTREL", "verdict": "holds", "how": "check-linked-elf.py:238-239, 459-460"},
    {"claim": "Corpus aligns are plain .p2align -> .align", "verdict": "holds", "how": "signatures-x86_64.s: 46x `.p2align 4`, 2x `.p2align 3, 0x0`; RustcIngest/X64.lean:28-31"},
    {"claim": "T1 (ACL2 differential) feasible", "verdict": "plausible: /home/devops/riscv-fuzz/acl2 at 78cd95ed, saved_acl2 and books/projects/x86isa/machine/x86.cert exist; no execution harness yet", "how": "ls, git rev-parse"},
    {"claim": "T2 hardware test feasible", "verdict": "holds: host is x86_64", "how": "uname -m"}
  ],
  "findings": [
    {
      "id": "F-1",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §5.4 last paragraph ('region-based dmem … (§5.2)'), §5.2, §3.7, §4.2 loader, §6.4 M2/M7",
      "issue": "The '64 MiB .bss needs region-based dmem' consequence is asserted but not designed, and its reasoning is incoherent. (a) The pointer '(§5.2)' leads nowhere: §5.2 talks about Array images bridged to ExtHashMap and never defines a region form. No definition, lemma or milestone exists. (b) The rationale, that the concrete ExtHashMap 'would be too large', implies a concrete ExtHashMap is fine for XMSS. But §5.2's own rule ('no hashing happens in the kernel') already rules out kernel evaluation of any ExtHashMap. XMSS's G2 witness dmem is ~10 KB (xmssStackSize = 7392, Xmss.lean:98, plus 8 B return address, 192 B rodata, 2,468 B inputs and 2 GOT slots), so it needs the same lemma-based construction. (c) The model side has the same problem: σ.mem is ExtHashMap Nat (BitVec 8), and UserMode64's `∀ r, r ∈ σ.regs` / `get? = userInit.get?` ranges over an ExtDHashMap with 40 registers. (d) G3 and the loader's zero-fill: for the verifier, an Array-backed image with 64 MiB of .bss is a 64 MiB literal, which the kernel cannot check. (e) CORPUS.md:273 says the 64 MiB arena is in the verifier AND DA (the corpus copy's bump allocator), not only the verifier.",
      "evidence": "DESIGN §5.2 bullet 2 vs §5.4; leanVM Xmss.lean:62,98,136-169; vendor Defs.lean RegisterType (40 registers); CORPUS.md:114, 273",
      "suggested_fix": "Add a subsection to §5.2. Define `MemSpec := List Region` with `Region := bytes (base) (List UInt8) | zero (base) (len)`. Define `MemSpec.toDMem : DataMem` and `MemSpec.toXMem`, built by insertMany or a fold. Prove `get?_toDMem` (a = base + i, i < len → value; outside every region → none) once, by induction, so no hash is ever evaluated. State the leanVM side through leanVM's own region predicates `Mapped`/`BytesAt` (Elf/X64/Basic.lean:57-61) and `restrictMemory_inside` (Elf/ReadRegions.lean:14-22), which verify_correct's hypotheses already use. Prove G2 by these lemmas plus small decidable facts about region bounds, never by `decide` on the map. Do the same for `userInit` as a register list with a get? lemma. Put the region form in M2 for every program, not only the verifier, and use zero-regions for the loader in M7. Reason: otherwise G2 either runs into the kernel-cost wall §5.2 warns about, or is quietly proved some other way the design does not describe."
    },
    {
      "id": "F-2",
      "severity": "important",
      "kind": "process",
      "location": "DESIGN.md §5.1 G2 ('using leanVM's own precondition, Host instance and KAT state'), §6.4 M2 exit criterion, §5.4 xmss row",
      "issue": "(a) leanVM has no Lean-level Host instance and no Lean KAT state. `Host` is a class (Elf/X64 via Kraken WP/Host). A concrete instance would be generated by `run/elf_witness.py`, which is not committed, using ElfWitness.lean's `flatSecsOk`. That generator is exactly the one I-2 says gives the wrong layout. The only KAT artefact is a compiled CLI (`cli/CheckXmssBytesKat.lean`), not a MachineData. `XmssPre` is not a leanVM definition either: it would be the conjunction of verify_correct's inline hypotheses, including eight `Placed` facts (Xmss.lean:136-169). So G2 must build a Host and a state, and as written it is blocked by I-2/D-B just as G1 is. (b) The M2 exit criterion 'G1/G2 build within budget' cannot be measured, because no budget is given anywhere (§5.2 only says 'measured in M2'). (c) M2 also depends on D-B option (i), a leanVM tooling change outside this project's control, and §6.4 does not show that dependency (only §5.4's table hints at it).",
      "evidence": "grep for `Host where`/`instance … Host` in leanVM formal: only the Arm class and theorems; formal/elf/Elf/ElfWitness.lean:1-20 (generic helpers); lean_sig_asm/run/elf_witness.py; DESIGN §6.4 M2 row",
      "suggested_fix": "Split G2. (G2a, M2) A synthetic Host: layout sizes from our encoder or GNU as, with labels Nodup, addr_determines_offset via leanVM's `flatSecsOk_addr_determines_offset`, and `Placed` by construction, plus a region-built state (F-1). This shows that R ∧ XmssPre ∧ the §3.6 extras are jointly satisfiable, independently of I-2. (G2b, after D-B) The same at the real ELF layout. Give M2 a numeric guard budget, e.g. ≤ 10 CPU-min and ≤ 16 GB for the XMSS guard module, or make the exit criterion 'measured and recorded', with the budget set from that measurement. Mark G1(XMSS) as 'gated on D-B (external)' in §6.4. Reason: the milestone must have an exit the project can reach on its own."
    },
    {
      "id": "F-3",
      "severity": "minor",
      "kind": "claim-not-in-code",
      "location": "DESIGN.md §0 'R is satisfiable for real code … with R holding at every step'; §5.5 caveats",
      "issue": "SATISFIABILITY checked the round-0 R, not the R that §3 defines. Its σ came from Smoke's setup: sail_model_init under trivialChoiceSource, then CR4 |= 0x600, which runs at CPL 0 (C-4). Its UserMode64 check is the per-bit version: app_view, ms, fault, handle_exceptions, peripherals, inhibit, n64 mode, CR4&0x600, bit1, TF, AC (satisfiability/XDriver.lean:137-150). It did not check the exact pin to the §3.3 literal userInit with CPL 3, nor Frame, SameDom, or CodeFits' one-past-end canonicity. The caveat list (1-7) omits this, so §0 overstates what was shown.",
      "evidence": "SATISFIABILITY.md 'σ construction'; XDriver.lean:137-150",
      "suggested_fix": "Add caveat 8: 'checked with the round-0 UserMode64 (CPL 0, per-bit) and without Frame/SameDom'. Reword §0 as 'a round-0 form of R'. Add to M3 next steps: re-run with the literal userInit and a Frame/SameDom check. Reason: the CPL 3 risk in §3.3 is exactly what this re-run tests."
    },
    {
      "id": "F-4",
      "severity": "minor",
      "kind": "drift",
      "location": "DESIGN.md §0 last sentence of 'Evidence', §5.5 caveat 6 and next step 3, §7 I-1 'Status'/'Not done', risk 5a",
      "issue": "I-1 is now exhibited, but the design still says it is not. `issues/1-noncanonical-control-transfer/` (untracked) contains ForkRet.lean and UpstreamRet.lean, which prove that Kraken steps `ret` to 0x0000_8000_0000_0000, ret with rsp at the top of the canonical range, and `jmp` to a non-canonical target, in both revisions (`#print axioms` = the standard three). XRet.out shows the v4.36 model raising :BAD-RETURN-ADDRESS TOS / JMP-ADDR / CALL-RIP and :NON-CANONICAL-STACK-ADDRESS for ret, pop, jmp and call. The files are from 13:07-13:09, after DESIGN.md (13:07:15), so this is drift and was probably not visible to the author.",
      "evidence": "ls --full-time issues/1-…; ForkRet.out, UpstreamRet.out, XRet.out, XRet_v429.out",
      "suggested_fix": "Update the I-1 status to 'confirmed on both sides by execution and by Kraken-side proof'. Cite the files and commit them. Drop next step 3, or mark it done. Reason: this is the project's first finding, and the evidence makes it reportable upstream."
    },
    {
      "id": "F-5",
      "severity": "minor",
      "kind": "claim-not-in-code",
      "location": "DEFENCE.md Amendments A-8 ('The address-size-32 case cannot be encoded, because Kraken's AddrExpr has no address-size override'); DESIGN §3.1 Form, §3.8, §4.3",
      "issue": "This is false. Address size is a field of every Kraken instruction, `Instr.regular (address_size : Width) …` (upstream Syntax.lean:286; the comment at :108-122 says `addr32` and `(%eax)` operands set it). AddrExpr.interp computes the address in address_size bits and zero-extends it (fork Semantics-fork.lean:481-489, then `.zeroExtend` at :496). So 0x67-prefixed forms are representable, and repString's W32 count-0 `undefined` path (upstream :636-645) is reachable. The design's `Form`/`formOf`/encoder never mention address size.",
      "evidence": "as cited; issues/…/ForkRet.lean itself builds `.instr (.regular .W64 .W64 .ret)`",
      "suggested_fix": "Correct A-8. In §3.8 add: formOf returns none for address_size ≠ W64, unless the corpus needs it (check the corpus count), or the encoder emits 0x67 and G-enc covers it. Reason: the general theorem quantifies over every Instr, so the excluded case must be excluded explicitly."
    },
    {
      "id": "F-6",
      "severity": "minor",
      "kind": "claim-not-in-code",
      "location": "DESIGN.md §4.4 'Where the model is stronger than hardware: the feature flags (… harmless for -C target-cpu=x86-64)'; §3.8 verifier extension",
      "issue": "This is not harmless for `rep bsf`, which the verifier corpus has 4 times (CORPUS.md:25). feature_flag_fn = 1 (vendor Prelude.lean:37-38) makes F3 0F BC decode as TZCNT (x86_tzcnt, Bit.lean:624; dispatched from TwoByteOpcodesDispatch.lean:9541). A baseline x86-64 CPU without BMI1 executes it as BSF. The two differ on a zero source (TZCNT returns the operand size and sets CF; BSF sets ZF and leaves the destination undefined) and in the flags. The feature-flag assumption therefore changes results here, not only #UD behaviour.",
      "evidence": "as cited",
      "suggested_fix": "Record it under 'stronger than hardware'. When the verifier is added to targetForms, either Kraken's rep bsf must be the intersection (`undefined` where BSF and TZCNT differ), or Claim E must state a BMI1 assumption. Reason: a Kraken that matches TZCNT would pass Claim G and be wrong on a target-cpu=x86-64 machine."
    },
    {
      "id": "F-7",
      "severity": "nit",
      "kind": "process",
      "location": "DESIGN.md §6.3 'Pilot and go/no-go'",
      "issue": "The thresholds are concrete, but three details leave them ambiguous. (1) '≤ 300 hand-written lines per new form after the pilot' cannot be measured at the M5 decision. (2) 'Per form' does not say whether the once-proved libraries (rb/wb induction, get_prefixes equations, @[x86_simp], the BitVec library) are included. (3) The baseline probes ran on the v4.29 model, but T4 shows that v4.36 elaborates `do` differently, so the 55-58 s dispatch numbers may not carry over.",
      "evidence": "§6.3 table header 'reviewer D, v4.29 model'; TOOLCHAIN.md:145-157",
      "suggested_fix": "Define per-form cost as the marginal modules for that form, excluding the shared libraries, which are reported separately. Measure lines on the last two pilot forms as the marginal estimate. Make the first pilot step a re-run of probes C1/C2 on the vendored v4.36 model."
    },
    {
      "id": "F-8",
      "severity": "nit",
      "kind": "evidence-does-not-reproduce",
      "location": "DESIGN.md §1.2 and §7 model line citations",
      "issue": "The cited line numbers are those of the v4.29 checkout `sail-x86-from-acl2/lean/Out`. The design's model is the vendored, post-processed copy, where T2's `variable [SailChoice]` and T1's parentheses shift lines. Examples: SailM is at Defs.lean:358 in the vendored copy, against 351 in v4.29. The RET fault is one line later. JumpAndLoop.lean:102/231/374 do not hold the canonical checks in the vendored copy. Main.lean:106 is not sailTryCatchE there.",
      "evidence": "sed on both copies (see claims_checked)",
      "suggested_fix": "Say 'line numbers: v4.29 checkout', or re-cite against vendor/x86isa/Out, which is what the proofs will import."
    },
    {
      "id": "F-9",
      "severity": "nit",
      "kind": "spec",
      "location": "DESIGN.md §4.3 '.nopalign a occupies (-addr) mod a bytes'",
      "issue": "The fork's constructor is `nopalign (alignment : Nat) (pad : Option Nat)` (Syntax-fork.lean:252). Under GNU semantics, a max-skip `pad = some m` with a required padding > m emits 0 bytes, which `Encodable` cannot meet (the same issue as D-B). The corpus is unaffected: ingest maps `.p2align k` to `.align 2^k` with no max-skip (RustcIngest/X64.lean:28-31).",
      "evidence": "as cited",
      "suggested_fix": "Define the encoder for pad = some m, or exclude it in formOf, and note that the corpus only produces pad = none."
    },
    {
      "id": "F-10",
      "severity": "nit",
      "kind": "quality",
      "location": "DESIGN.md §3.3 table, §6.2 build bullet, §4.1 T1-T4 row",
      "issue": "(a) `haltAddrReg` (BitVec 48, vendor Defs) is pinned by `Pinned`, but the userInit table gives no value for it. (b) 'The model accounts for 141 s of that [190 s CPU]': 141.3 s is the model's share of the sum of per-module times (TOOLCHAIN.md:240-241), not CPU. (c) The `rfl` recovery at ⟨trivialChoiceSource⟩ is in KrakenRefinement/Smoke.lean:35, not test/ModelSmoke.lean.",
      "evidence": "as cited",
      "suggested_fix": "Add haltAddrReg = 0 to the table, and reword (b) and (c)."
    }
  ]
}
```

## Prose

**Prior findings.** I could confirm every C and D fix in the new text. Two of them I re-checked
in the code: the userInit literal (decoded CR0, CR4 and EFER bit by bit; checked n64_bit_modep)
and the fork-shaped statement (against Host.lean and OmniSemantics in `<run>/fork`). The two
deferrals, C-1→D-A and D-6→D-D, are sound user decisions with a stated default. I also checked
that the interim `step1C` really closes the counterexample: every data-dependent model fault I
found is covered, by canonical pc/rsp, by canonical dmem, or by CodeFits.

**New text, fidelity.** The CORPUS, TOOLCHAIN and SATISFIABILITY numbers quoted in the design
match their reports. The leanVM citations hold: verify_correct, StackOk, GotAt and the TEXTREL
rejection. These claims need correcting:
- The addr32 statement in DEFENCE A-8 is false (F-5).
- The claim that the feature flags are harmless fails for `rep bsf` (F-6).
- The satisfiability evidence is for the round-0 R, not §3's R (F-3).
- I-1 is already exhibited by execution, and the design still says it is not (F-4).

**Feasibility and plan.** The pilot and its go/no-go thresholds are now concrete. The milestones
agree with the decisions table: freeze after M5 per D-D, G4 in M7 per D-A. The risk ranking is
sensible. The cost of the per-binary checks is now addressed in principle (§5.2). The weak spot
is the witness side. The region-based dmem consequence is stated without a design. It is not
specific to 64 MiB: §5.2's own rule forbids any kernel-evaluated ExtHashMap, so XMSS's ~10 KB
witness needs it too. leanVM already has the region predicates to build on (F-1). G2 also needs
a Host and a state that leanVM does not provide in Lean. The M2 exit criterion has no budget,
and it depends on an external leanVM fix (F-2). Splitting G2 into a synthetic-Host part (M2) and
a real-ELF part (after D-B) makes M2 reachable by this project alone.
