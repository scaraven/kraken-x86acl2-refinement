# Review r1-A: theorem statements and the relation R (DESIGN.md §2, §3)

```json
{
  "clean": false,
  "summary": "Reviewed DESIGN.md §2-§3 (step_sim, refinement, R, UserMode64, Frame, E1) against upstream Kraken 566929d1, the fork copies, the generated x86isa model and leanVM's verify_correct. Not clean: the statements as written are false at `ret`/indirect transfers/stack-pointer updates (so `Supported` would have to exclude `ret`, or the theorem cannot be proved), `refinement` does not follow from `step_sim`, and two hypotheses (Encodable, the upstream-shaped statement) are not satisfiable by / not applicable to the leanVM corpus as designed.",
  "claims_checked": [
    { "claim": "D3: SailM/SailME abbreviations at lean/Out/Defs.lean:351-352", "verdict": "holds", "how": "grep -n 'abbrev SailM' Out/Defs.lean -> 351, 352" },
    { "claim": "D3: univChoice is as strong as 'for all ChoiceSource' because R leaves choiceState free", "verdict": "holds semantically; the 'straightforward transfer lemma' does not (see A-6)", "how": "read ChoiceSource/choose in Sail/ConcurrencyInterfaceV1.lean:8-11,128-131: choose uses only c.choose and c.nextState on choiceState, so an arbitrary oracle indexed by a counter covers every resolution" },
    { "claim": "D4: Kraken stores only into dom dmem (Semantics.lean:451-456)", "verdict": "holds", "how": "read MachineData.store :451-456 and storeAvx :458-466; grep 'dmem :=' shows no other writer; nonmem_* are False in Effects.All (X64/OmniSemantics.lean:15-28)" },
    { "claim": "D4: Frame is provable whenever Kraken is right", "verdict": "unverified", "how": "Frame is not defined precisely (A-5); and it does not compose across steps as stated (A-2)" },
    { "claim": "D5: Kraken has no popf", "verdict": "holds", "how": "read Operation list Kraken/X64/Syntax.lean:189-246" },
    { "claim": "D6: add_to_iptr model-errors on a non-canonical next RIP (DecodingAndSpecUtils.lean:63-70)", "verdict": "holds, but the design draws too narrow a conclusion from it (A-1)", "how": "read lines 63-70; the same file has add_to_sptr :149-157 with the same check for RSP, which the design does not mention" },
    { "claim": "D7: rb checks canonicity of the integer address per byte and keys by low 48 bits; inclusive loop", "verdict": "holds", "how": "read Out/Prelude.lean:1057-1075" },
    { "claim": "D8: x86_fetch_decode_execute is a no-op when ms/fault set (Step.lean:12552-12553)", "verdict": "holds", "how": "read Step.lean:12551-12555" },
    { "claim": "§2.4: R_determines shows s' in the conclusion is the unique Kraken state matching σ' (dom dmem is invariant)", "verdict": "does not hold for the statement as written", "how": "step_sim's conclusion does not relate dom s'.dmem to dom s.dmem; see A-2" },
    { "claim": "§3.3: R needs no further pc clause; `ret` to the caller is fine", "verdict": "does not hold", "how": "see A-1" },
    { "claim": "§3.8: 'jump to -1 in the fork (consistent on both sides, since the encoder uses the same Labels)'", "verdict": "unverified", "how": "fork step1 takes a free Labels (fork OmniSemantics.lean:36-38); nothing in the sketched R/Encodable makes branch targets canonical or tied to the layout (A-1, A-3)" },
    { "claim": "F3: instrSize_pos forbids a zero-size .nopalign upstream", "verdict": "holds, and also holds in the fork", "how": "Kraken/Layout.lean:47-50; fork/Layout-fork.lean:40-43 has the same instrSize_pos" }
  ],
  "findings": [
    {
      "id": "A-1",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §2.2 (step_sim, refinement), §3.3, §3.4 (CodeAt)",
      "claim": "",
      "issue": "step_sim and refinement are FALSE as stated for `ret`, indirect `jmp`/`call`, and every instruction that moves RSP through x86isa's add_to_sptr (push/pop/call/ret), because Kraken performs no canonicity check on the new pc or the new rsp while x86isa faults or model-errors. R only requires the CURRENT pc canonical. So either `Supported` excludes `ret`/`call`/`push`/`pop` (then no real function satisfies the hypotheses: vacuity), or the theorem cannot be proved. The design noticed the one-past-the-end case (D6) but not these.",
      "evidence": "(1) Kraken `ret`: Kraken/X64/Semantics.lean:941-944 `s.load rsp .W64 (fun ra s => jmp (.ofBitVec ra) {s with regs := s.regs.set64 .rsp (rsp + 8)})`: any 64-bit `ra`, no check; `.jmp tgt` :934-936 and `.call tgt` :937-940 likewise. (2) x86isa `x86_ret`: Out/Subroutine.lean:197-206 `if !(canonical_address_p (toInt tos)) then x86_fault \"…:BAD-RETURN-ADDRESS TOS\"`; call_ff/2 the same at :113-123. (3) Out/DecodingAndSpecUtils.lean:149-157 add_to_sptr: `x86_model_error \":NON-CANONICAL-STACK-ADDRESS\"` when rsp+delta is non-canonical. Counterexample 1: pc at a `ret`, rsp = 0x1000, dmem holds the 8 bytes of 0x0000_8000_0000_0000 at 0x1000 (all dmem keys canonical). R s σ is satisfiable (R_total), `step1 s Q` holds with Q := (· = s') where s'.pc = 0x8000_0000_0000; x86isa throws, so no n>0 works, and n=0 needs Q s. Conclusion false. Counterexample 2: `ret` (or `pop`) with rsp = 0x0000_7FFF_FFFF_FFF8, the 8 bytes there in dmem holding a canonical return address: Kraken sets rsp = 0x8000_0000_0000; x86isa model-errors in add_to_sptr. Counterexample 3 (the real consumer): leanVM's verify_correct takes `(retAddr : Int64)` with no canonicity hypothesis and proves `finalState.pc = retAddr` (formal/lean_sig_asm/NativeRustcX64/Xmss.lean:155-157,173-177); `refinement` applied to it would conclude `R s' σ'`, i.e. `Canonical retAddr`, for arbitrary retAddr. Counterexample 4 (minor): a direct `jmp L` where L labels a data directive or the end of the program at a non-canonical address: CodeAt only makes instruction bytes and the address after each instruction canonical; in the fork, `Labels.label` is a free total function, so no branch target is canonical by construction.",
      "suggested_fix": "Decide and write down how the canonicity gap is handled BEFORE freezing; it changes the statement. Options: (a) add an explicit, named side condition to the Kraken transition used in the theorem, e.g. `refinement` over `Eventually (fun s Q => step1 e s Q ∧ CanonStep p s)` where `CanonStep` says: target of the transfer at s.pc is canonical and, for push/pop/call/ret, the new rsp is canonical; plus a lifting lemma or a leanVM-side invariant to obtain it from an `Eventually (step1 …)` proof and hypotheses such as `Canonical retAddr` and a stack region that does not end at 2^47. (b) Weaken the conclusion to a disjunction with an explicit 'x86isa raised a canonicity fault at a control transfer/stack update' outcome (weaker; needs user agreement). (c) Report it to Kraken as an over-specification and state the theorem against a Kraken that checks. Reason: this is exactly the class the project exists to catch ('Kraken succeeds where x86isa faults', §2.6), so it must surface as a recorded finding plus a justified hypothesis with a non-vacuity witness, not be discovered at M5/M6 and patched into a frozen statement. Also make CodeAt/Encodable require every direct branch target to be canonical (the encoder can refuse otherwise)."
    },
    {
      "id": "A-2",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §2.2, §2.4, §3.6, §6.4 M4",
      "claim": "M4: `refinement` from `step_sim` (generic induction on Eventually; cheap); §2.4: s' is the unique Kraken state matching σ' (dom dmem is invariant)",
      "issue": "`refinement` does not follow from `step_sim` as stated. Induction on Eventually (Kraken/OmniSemantics.lean:13-21) gives Frame s σ σ₁ (from step_sim with Q := mid_p) and Frame s₁ σ₁ σ₂ (IH); to conclude Frame s σ σ₂ one needs memKey '' dom s₁.dmem ⊆ memKey '' dom s.dmem. step_sim's conclusion says nothing about dom s'.dmem: s' is only known to satisfy `Q s'` and `R s' σ'`, and Q = mid_p is an arbitrary predicate. For the same reason the §2.4 uniqueness claim is not a consequence of the statement: R_determines needs `hdom`, which nothing supplies.",
      "evidence": "Statement in §2.2: conclusion `∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R p hints s' σ' ∧ Frame s σ σ'`; Frame is 'no memory key outside memKey '' dom s.dmem changes' (§3.6). The only route without changing the statement is a Kraken-wide lemma `step1 e s Q → step1 e s (fun s' => Q s' ∧ dom s' = dom s)`, which must be proved by going through every Kraken instruction's interp (including unsupported ones), is described in §1.1 as 'inferred, not yet a Lean lemma', and is not planned in §6.4.",
      "suggested_fix": "Add `∀ a, a ∈ s'.data.dmem ↔ a ∈ s.data.dmem` to the conclusion of step_sim and refinement (it is proved per family anyway, composes trivially, and makes the R_determines remark a real corollary). Reason: keeps M4 generic and makes the claimed uniqueness of s' part of the statement rather than of the prose."
    },
    {
      "id": "A-3",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §2.2 ('upstream Kraken names'), §1.1, §6.2, §6.4 M0",
      "claim": "",
      "issue": "The only statements written are against upstream (`variable {p} [WellFormedLayout p]`, `step1 p.toExecutable`, label failure = False), but the theorems to be transferred are `Eventually (step1 Host.exe) …` under `[Host]` in the fork, where `step1 [Layout] [labels : Labels]` takes a free, total `Labels` (label and gotSlot), an unresolved label is -1, and Layout is not program-indexed. No fork-shaped statement, R, CodeAt or Encodable exists in the document, yet M0 freezes `Statement/`. As written the theorem does not transfer any leanVM proof (the design says so itself in §1.1) and the review cannot check non-vacuity of the statement that will actually be frozen.",
      "evidence": "leanVM Xmss.lean:138,173 (`[Host]`, `Eventually (step1 Host.exe)`); fork OmniSemantics.lean:36-38; fork/Semantics-fork.lean:467-470. In the fork, where a label's address comes from (`Labels`) is independent of where the layout puts the directive unless Host ties them, so CodeAt (bytes at addrOf k) and jump targets (labels.label L) can disagree: Kraken jumps to an address that holds no directive (no-op forever) while x86isa executes whatever bytes are there; step_sim for the jump itself still needs the target canonical (A-1).",
      "suggested_fix": "Resolve the toolchain/fork question first, then write the fork-shaped statement in full (which class supplies layout and labels, how `Host.addr_determines_offset` enters, what an unresolved label / gotSlot means for Encodable) and review THAT before freezing. If both targets are kept, give both statements. Reason: the user's stated priority is that the theorem applies to the programs they care about; those are proved in the fork."
    },
    {
      "id": "A-4",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §4.3 'Layout coupling', §4.4 R5, hypothesis `Encodable`",
      "claim": "F3 / R5",
      "issue": "`Encodable p hints` is unsatisfiable for any program containing an alignment directive whose padding is 0 bytes at the real layout, because both upstream and the fork force `instrSize ≥ 1` for every instr directive including `.nopalign`, and the encoder must emit exactly `instrSize` bytes. The design records this as a risk but keeps the hypothesis; by its own evidence the headline corpus program (`xmss_verify`, `wots_leaf`) has zero-byte `.align 16` directives. If confirmed, `refinement` is vacuous for the leanXMSS verifier (or, with leanVM's `max 1` phantom byte, the byte check against the ELF fails).",
      "evidence": "Kraken/Layout.lean:47-50 and fork/Layout-fork.lean:40-43 (`instrSize_pos`); `.nopalign` is an Operation (Syntax.lean:246) with semantics `next s` (Semantics.lean:947); DESIGN §4.3: 'if that is 0, no instrSize ≥ 1 can match, so Encodable fails'; PR #992 text quoted in §4.4. Not run by me on the ELF (unverified beyond the code reading).",
      "suggested_fix": "Settle before freezing, since every fix changes the statement: (a) state the theorem for a normalised program with zero-padding aligns removed, plus a Lean lemma transferring `Eventually` across the removal; or (b) get zero-size alignment directives into the fork (alignment as a data-like directive of size ≥ 0) and state against that revision; (c) do not paper over it with a phantom byte. Add the SATISFIABILITY agent's result for xmss_verify to §5 as the witness. Reason: a hypothesis with no inhabitant among the target programs is the vacuity the user asked to rule out."
    },
    {
      "id": "A-5",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §2.2, §2.3, §3.2, §3.5, §3.6",
      "claim": "D9/D10: statements frozen as Prop definitions; Supported frozen as the target intersection",
      "issue": "The definitions that carry the content of the statements are not given, so the statements cannot be checked for vacuity or weakness and are not ready to freeze: `Supported` (only 'the target intersection'; must be a per-instruction-form, decidable predicate, and A-1 shows it cannot simply exclude what fails), `Frame`, `FlagsAgree`, `CodeFits`, `userInit`. `Frame` is described two different ways: §2.2 'no register that R does not track, except rip and the choice/cycle/output fields' versus §3.6 'no register outside {GPRs, zmms, rip, rflags tracked bits}'. Under the first reading, untracked rflags bits and `inhibit_interrupts_one_instruction` are covered; under the second, the unit is unclear (rflags is one register; 'tracked bits' must become 'the other bits of rflags are unchanged'). Whether Frame constrains the domain of σ'.mem (new keys) is not said.",
      "evidence": "Text of §2.2 after the code block vs §3.6 bullet; §2.3 table row for Supported; no definition anywhere in §3 or §4.",
      "suggested_fix": "Give each as a Lean sketch at the same level as R: `Frame s σ σ'` as (i) ∀ k ∉ memKey '' dom s.dmem, σ'.mem[k]? = σ.mem[k]?; (ii) an explicit list of registers that are equal in σ and σ'; (iii) rflags equal under the mask of untracked bits. Define `Supported` as `∀ k i, p[k]? = some (.instr i) → SupportedInstr i` with SupportedInstr enumerated (or its enumeration deferred to a named, reviewed file that is frozen with the statement). Reason: 'statement frozen' is meaningless while the predicates in it are free to be chosen later; a later convenient `Supported` or weak `Frame` is exactly the forbidden move 'redefining the object'."
    },
    {
      "id": "A-6",
      "severity": "nit",
      "kind": "claim-not-in-code",
      "location": "DESIGN.md §4.1 E1; DEFENCE D3",
      "claim": "a transfer lemma (any c-run is a univChoice-run with the oracle that replays c's choices) is straightforward",
      "issue": "After E1, `SailM` is fixed to univChoice by an abbreviation, so a `c`-run of the generated model cannot even be stated; the lemma would need the generic model (the rejected edit) or a parametricity argument over 112k generated lines. The strength claim itself is fine (R leaves choiceState free; `choose` only applies c.choose/c.nextState to it), so nothing is lost if the doc simply says: 'the theorem is ∀ oracle; ∀ ChoiceSource is not stated and not provable in this setup'.",
      "evidence": "Sail/ConcurrencyInterfaceV1.lean:8-11 (ChoiceSource), :128-131 (choose); Out/Defs.lean:351-352.",
      "suggested_fix": "Replace the 'straightforward' sentence by the plain limitation, and present E1 to the user as a change of settled decision 3 with that limitation named."
    },
    {
      "id": "A-7",
      "severity": "nit",
      "kind": "spec",
      "location": "DESIGN.md §3.4, §3.8, §5.1",
      "claim": "",
      "issue": "R's canonicity clauses add hypotheses that leanVM's theorems do not have: verify_correct quantifies over arbitrary buffer pointers (rdi/rsi/rdx), stack and retAddr with no canonicity bound, so the end-to-end composition needs extra hypotheses (all dmem keys canonical; code disjoint from dmem; stack not ending at 2^47; retAddr canonical). §3.8/§5 do not list them or plan a witness that leanVM's precondition plus these is satisfiable (the KAT state would be one).",
      "evidence": "Xmss.lean:154-169: hypotheses are StackOk, BytesAt, ReadOnlyBuf, GotSlotsOk; `grep -rn 'anonical\\|2 ^ 47' formal/lean_sig_asm` finds no address bound.",
      "suggested_fix": "List the extra end-to-end hypotheses in §3.8 and make §5.1 step 5 a guard theorem `∃ s σ, leanVM precondition s ∧ R … s σ` on the KAT state. Reason: every hypothesis needs a witness (settled decision 12)."
    },
    {
      "id": "A-8",
      "severity": "nit",
      "kind": "spec",
      "location": "DESIGN.md §2.4, §1.2 'rep'",
      "claim": "",
      "issue": "The `∃ n` argument for `rep` rests on an unread part of the model (the defence says so): the count of steps ('max 1 count'), whether RIP advances in the same step as the last iteration, and the address-size-32, count-0 case where Kraken is `undefined` (Semantics.lean:636-644). None affects the statement's shape, but the stated n is unverified.",
      "evidence": "DEFENCE 'Not done'; Kraken repString Semantics.lean:636-644.",
      "suggested_fix": "Read the string code in Out/ and either confirm or drop the specific count from §2.4."
    }
  ]
}
```

## Prose

Passes: this is a statement review (adversarial-review pass A, lean-spec-authoring §2-§3); no Lean
exists, so hygiene and fidelity passes have nothing to check beyond the cited lines.

What holds up. The overall shape is sound: a forward simulation with `Q` universally quantified
cannot be proved by picking a convenient `s'`, because `Q` may be the strongest postcondition; the
demonic `undefined` on the Kraken side against an arbitrary oracle on the model side is the right
pairing, and leaving `choiceState` free does make the induction go through. `∃ n` with a
deterministic `runN` does not allow cheating. `memKey` injectivity on canonical addresses, the
pointwise memory clause, code/data disjointness and the one-past-the-end clause are all consistent
with the code I read. `Frame` is a real strengthening and is needed for confinement to transfer.

What does not. The most serious problem is A-1: the model enforces canonicity of every new RIP
(return address, indirect target) and every new RSP produced by push/pop/call/ret, and Kraken
enforces neither. The statements are therefore false at `ret` for some R-related states, and
leanVM's own `verify_correct` (arbitrary `retAddr : Int64`) is a concrete instance. This is a
genuine Kraken over-specification of the kind the project is meant to find; it has to become a
recorded finding and an explicit hypothesis (or a Kraken change), with the user's agreement,
before anything is frozen. A-2 is a statement bug with a one-line fix. A-3 and A-4 are about
whether the hypotheses are satisfiable by, and the theorem applicable to, the leanVM programs: the
statement is written for the wrong Kraken revision, and `Encodable` is, on the design's own
evidence, false for `xmss_verify`. A-5: the predicates inside the statements are not defined, so
"freeze at M0" would freeze names, not content.

Not checked: the `rb`/`wb` wrap-around lemma beyond reading `rb`; decoder look-ahead; which
instructions' flag-undefinedness differs between Kraken and x86isa (matters for the size of
`Supported`, not for the statement shape); §4 trust-chain claims (reviewer B's area).
