# Review r1-C (fidelity): DESIGN.md round 0 + DEFENCE.md

Reviewer C, round 1. Scope: every factual claim about Kraken (upstream 566929d1 and fork 6930e39c),
the generated x86isa model (lean/Out, lean-sail c816ea7), and leanVM, plus drift between DEFENCE and
DESIGN. Read-only. To check the fork I fetched two more files with `gh api`, read-only:
`Kraken/X64/OmniSemantics.lean` and `Kraken/X64/WP/Host.lean` at 6930e39c. Copies are in the
scratchpad as `OmniSemantics.lean.fork` and `Host.lean.fork`.

```json
{
  "clean": false,
  "summary": "Most of the section 1 facts check out against the source, including the dmem-domain invariance, which I traced through every path that writes dmem. But one fact the design misses makes step_sim false for `ret` and indirect `call` (C-1). The rep step count is wrong (C-3), userInit is ill-defined under E1 (C-4), the statement does not fit the fork the design leans towards (C-6), and two Effects.All/step1 citations point at the wrong lines (C-2).",
  "claims_checked": [
    {"claim": "§1.1 MachineState/MachineData/StatusFlags/DataMem lines", "verdict": "holds", "how": "Kraken/X64/Semantics.lean:334-341, 343, 345-351, 372-374"},
    {"claim": "§1.1 Effects at Semantics.lean:378-391", "verdict": "holds", "how": "read"},
    {"claim": "§1.1 Effects.All semantics (done/unimpl/gp/nonmem False, resolve_label, undefined ∀, require_* pass-through)", "verdict": "holds, wrong line numbers (C-2)", "how": "Kraken/X64/OmniSemantics.lean:15-27"},
    {"claim": "§1.1 step1 := (e.step s .done).All post", "verdict": "holds, wrong line numbers (C-2)", "how": "Kraken/X64/OmniSemantics.lean:74-76 (with letI := e.labels)"},
    {"claim": "§1.1 Layout/size/WellFormedLayout/addrOf/directivesAtAddress lines", "verdict": "holds", "how": "Kraken/Layout.lean:47-50, 52-58, 67-69, 173-174, 153-155"},
    {"claim": "§1.1 pc not a directive start -> [] -> done (no-op)", "verdict": "holds", "how": "dropWhile gives [] (Layout.lean:154); Directives.interp [] = ret pc s (Semantics.lean:1068)"},
    {"claim": "§1.1 labels / empty byteArray / word 0 inert; non-empty data unimplemented", "verdict": "holds", "how": "Semantics.lean:1053-1063"},
    {"claim": "§1.1/§2.3 directivesAtAddress_addrOf at Layout.lean:295 gives zero-size prefix + one directive", "verdict": "holds", "how": "Layout.lean:292-298"},
    {"claim": "§1.1 store only if loadInt succeeds; dom dmem invariant", "verdict": "holds (verified more strongly than stated)", "how": "only two places write dmem: Semantics.lean:455 (store) and :465 (storeAvx), both after `Mem.loadInt` succeeds at the same addr and width. storeInt writes Int.toBytes n (ToBytes.lean:24 Int.toBytes_length = n) via union over the same keys a+i (Mem.lean:23-39). The continuations of nonmem_load/nonmem_store (:429, :456), which do change dmem, are unreachable under All (False). AVX non-memory paths are `unimplemented`. push/call/ret/rep all go through `.store`/`.load` (e.g. :938-942, :632). grep of `with dmem`/`storeInt`/`MachineData.mk` finds nothing else except an example at :1159"},
    {"claim": "§1.1 loadAvx/storeAvx checkAlign → gp_unaligned; plain no alignment", "verdict": "holds", "how": "Semantics.lean:440-466"},
    {"claim": "§1.1 Eventually inductive", "verdict": "holds", "how": "Kraken/OmniSemantics.lean:12-21"},
    {"claim": "§1.1 nopalign Syntax:246, semantics next s at :947", "verdict": "holds", "how": "read"},
    {"claim": "§1.1 fork: Layout not indexed (Layout-fork:40-43), Labels total (Semantics-fork:467-470), unresolved -1 (:1078-1081), no resolve_label", "verdict": "holds", "how": "read; Effects in the fork (Semantics-fork.lean:378-390) has no resolve_label. The -1 comes from Executable.labels's getD (-1), so it holds only when step1 is instantiated with that instance (Host does: Host.lean.fork:38)"},
    {"claim": "§1.1 fork step1 [Layout] [labels : Labels]", "verdict": "holds", "how": "fetched fork OmniSemantics.lean:36-38"},
    {"claim": "§1.1 Host bundles prog, layout, gotSlot, addr_determines_offset", "verdict": "holds", "how": "fetched Host.lean:24-30"},
    {"claim": "§1.2 SailM abbrev Defs.lean:351-352", "verdict": "holds", "how": "read"},
    {"claim": "§1.2 PreSailM/SequentialState/readReg/readByte/choose/trivialChoiceSource/read_ram lines", "verdict": "holds", "how": "Sail/ConcurrencyInterfaceV1.lean:109-110, 101-107, 173-176, 218-222, 132-135, 14-24, 280-282"},
    {"claim": "§1.2 errors are exceptions; x86_model_error/x86_fault sailThrow", "verdict": "holds", "how": "Prelude.lean:48-56. The only TryCatch in Out/ is Main.lean:106 (x86_run_halt), which is outside the step, so `.ok` does imply that no throw happened"},
    {"claim": "§1.2/D8 ms_reg, fault_reg never written by generated code", "verdict": "overstated (C-5)", "how": "lean/Out.lean:45-46 writes them"},
    {"claim": "§1.2 x86_fetch_decode_execute no-op if ms/fault; app-view skips peripherals/faults", "verdict": "holds", "how": "Step.lean:12551-12553, 12644-12657"},
    {"claim": "§1.2 read_rip/write_rip/add_to_iptr", "verdict": "holds", "how": "Prelude.lean:428-429; RegisterAccessors.lean:43-44; DecodingAndSpecUtils.lean:63-70"},
    {"claim": "§1.2 rb/wb keying, canonical check, IntRange inclusive", "verdict": "holds (nuance C-8)", "how": "Prelude.lean:1057-1106, 469-470; Sail/IntRange.lean:1,11"},
    {"claim": "§1.2 undef_flg chain; write_user_rflags", "verdict": "holds", "how": "RegisterReadersAndWriters.lean:352-375; SpecializationV1.lean:14-22"},
    {"claim": "§1.2 EFER = msrs[0]", "verdict": "holds", "how": "Main.lean:41-45 read_msr 0; Prelude.lean:1016-1017 read_msr idx = msrs[idx]"},
    {"claim": "§1.2 rep: one iteration per step, RIP held", "verdict": "holds; but §2.4 step count wrong (C-3)", "how": "String0.lean:54-55, 89-93"},
    {"claim": "§3.5 Kraken has no popf", "verdict": "holds", "how": "grep popf Kraken/X64/Syntax.lean: none; Operation at :189"},
    {"claim": "§3.6 AddrExpr has no segment field", "verdict": "holds", "how": "Syntax.lean:134-138"},
    {"claim": "§4.4 R5 elf_witness merges NOPs, instrByteLen uses max 1 s", "verdict": "holds (as code; the drift itself is still unverified)", "how": "run/elf_witness.py:61-68, 1089-1095"},
    {"claim": "D11 leanVM requires fork 6930e39c on v4.36.0", "verdict": "holds", "how": "formal/lean_sig_asm/lakefile.toml:31-34; lean-toolchain"},
    {"claim": "F2 translator uncommitted", "verdict": "holds", "how": "git status: SailASTelems.py, SailTypes.py, handwrittenSupport/{prelude,memory_accessors,...}.sail modified; the files holding rb/wb are among them"},
    {"claim": "§4.1 RECURSION_FUEL = 1024", "verdict": "holds", "how": "translator/SailASTelems.py:62"}
  ],
  "findings": [
    {
      "id": "C-1",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §3.3, §2.6, §7; R.pc",
      "claim": "",
      "issue": "step_sim as stated is FALSE for `ret` (and for indirect `call`) whenever the target is non-canonical. Kraken's `ret` jumps to whatever 8 bytes it loads from dmem, with no canonical check. x86isa faults #GP on a non-canonical return address or call target. And R.pc requires the Kraken pc to be canonical anyway. A state s whose stack top holds a non-canonical value is R-relatable (dmem values are unconstrained), and step1 s Q holds with Q := (· = s'), but runN fails. So step_sim cannot be proved for any Supported p containing `ret`, which is every leanVM function. No `Supported` or `Encodable` hypothesis can exclude it, because it depends on the data in the state. This is a genuine Kraken over-specification that the theorem is designed to catch. But the design never states that its main theorem is unprovable as written until this is resolved, and §3.3 even argues pc canonicity is harmless.",
      "evidence": "Kraken/X64/Semantics.lean:940-943 (`.ret` → `s.load rsp .W64 (fun ra s => jmp (.ofBitVec ra) ...)`) and :936-939 (`.call tgt` → jmp (.ofBitVec a)); lean/Out/Subroutine.lean:196-205 (x86_ret: `canonical_address_p (toInt tos)` else `x86_fault \"... :BAD-RETURN-ADDRESS TOS\"`); Subroutine.lean:115-122 (call ff/2: same for CALL-RIP). Indirect `jmp` in JumpAndLoop.lean not checked by me.",
      "suggested_fix": "Add a section, and risk R0 in §7, saying step_sim is false for ret, call r/m and jmp r/m with a non-canonical target, and pick a resolution. (a) Report it upstream as the first Kraken soundness finding: a canonical check making these paths False/unimplemented. Then target the fixed revision. (b) Until then, weaken the frozen statement explicitly, e.g. `hk : step1 e s (fun s' => Q s' ∧ Canonical s'.pc)`. Show that leanVM proofs can supply this: their return addresses are canonical code addresses, so it is a provable side condition there, not a hypothesis nobody can meet. Reason: a frozen statement that is false wastes M5–M6, and choosing silently between (a) and (b) is a statement change that needs the user."
    },
    {
      "id": "C-2",
      "severity": "nit",
      "kind": "claim-not-in-code",
      "location": "DESIGN.md §1.1 'Effects.All post (Kraken/X64/OmniSemantics.lean:80-93)' and 'step1 ... (OmniSemantics.lean:139-141)'",
      "claim": "\"Verified\" means I read the cited line.",
      "issue": "Both citations are wrong. Effects.All is at Kraken/X64/OmniSemantics.lean:15-27 and step1 is at :74-76. Lines 80-93 are the theorem `Directives.interp_directivesAtAddress_of_zeroSizePrefix` and 139-141 are `Effects.All_mono_labels`. The cited content is right. The fork's step1 is at :36-38 of its own file, so these are not fork line numbers either.",
      "evidence": "grep -n 'def Effects.All\\|def step1' Kraken/X64/OmniSemantics.lean → 15, 74",
      "suggested_fix": "Cite :15-27 and :74-76. Reason: the document defines 'verified' by its citations."
    },
    {
      "id": "C-3",
      "severity": "important",
      "kind": "defect",
      "location": "DESIGN.md §2.4 'rep movs/rep stos (Kraken one step, x86isa max 1 count steps)'",
      "claim": "",
      "issue": "The model takes count+1 steps, not max 1 count. With F3 and counter ≠ 0, each step does one iteration, decrements the counter and does not write RIP. The step after the counter reaches 0 re-decodes and only does write_iptr (counter == 0 → write_iptr). So count=1 takes 2 steps and count=0 takes 1. The witness n in step_sim, the lockstep harness (§5.1 step 6) and any per-family rep lemma would use the wrong n.",
      "evidence": "lean/Out/String0.lean:54-55 (`if group_1_prefix == 0xF3 && counter == 0 then write_iptr`), :89-93 (F3: write counter-1, else write_iptr). DESIGN §1.2 itself admits 'I did not re-read the string code'.",
      "suggested_fix": "Say 'count + 1 steps (count iterations with RIP held, then one step that advances RIP)' and update §1.2 to cite String0.lean. Reason: n is the existential witness the proof must produce."
    },
    {
      "id": "C-4",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §3.5 'equal those of a fixed harness state userInit built as in Smoke.lean:8-28'; D3/E1; D5",
      "claim": "D5: pins control state to a fixed harness state userInit",
      "issue": "Smoke's setup starts with sail_model_init, which writes EVERY register, including ctrs, msrs, seg_visibles and seg_hidden_attrs, from undefined_* → choose (lean/Out.lean:40-80). Smoke then only ORs 0x600 into CR4 and sets the LMA/L bits. Under E1 (univChoice), a userInit 'built as in Smoke' depends on the oracle, so 'equals a fixed state' is ill-defined. Under trivialChoiceSource everything else is 0. That includes CS selector RPL = 0, i.e. CPL 0 (CPL is read from seg_visibles[1] RPL, DecodingAndSpecUtils.lean:514-517). So it is not 'the configuration a Linux process runs in' (§3.5), and the name UserMode64 is inaccurate. CPL 0 is harmless for #AC, since AC is pinned to 0 anyway, but the design asserts a user-mode configuration it does not build.",
      "evidence": "lean/Out.lean:79-80 sail_model_init = initialize_registers; :45-46, :65-71 writeReg … (← undefined_…); Smoke.lean:9, 23-24",
      "suggested_fix": "Define userInit's control registers as explicit literals (ctrs, EFER, the six seg_visibles/attrs/limits/bases, CS RPL = 3 if user mode is intended), independent of any choice source. Document the CPL actually pinned. Reason: R must not depend on the oracle that E1 quantifies over, and the name and prose must match the configuration."
    },
    {
      "id": "C-5",
      "severity": "nit",
      "kind": "evidence-does-not-reproduce",
      "location": "DESIGN.md §1.2 'ms_reg and fault_reg are never written by generated code'; glossary; DEFENCE D8",
      "claim": "D8: grep … → only Defs.lean:294-295,338-339; `grep -n sailThrow lean/Out/*.lean` lists 8 sites",
      "issue": "(i) The grep covers lean/Out/*.lean but not the generated root lean/Out.lean, which writes both registers in initialize_registers (Out.lean:45-46). The conclusion that matters still holds: Out.lean is the import root, so nothing on the x86_fetch_decode_execute path can call it, and no writeRegRef names them. But 'never written by generated code' is false as stated. (ii) sailThrow occurs on 11 lines, i.e. 10 call sites plus the definition in SpecializationV1.lean:12, not 8. There are also two `throw Error.Exit` (Bit.lean:444, PushAndPop.lean:258), 51 `assert`s (→ Error.Assertion) and readReg's Unreachable. All of these are errors, so '.ok ⇒ no error' is unaffected.",
      "evidence": "grep -n 'ms_reg\\|fault_reg' lean/Out.lean → 45,46; grep -n sailThrow Out/*.lean | wc -l → 11",
      "suggested_fix": "Reword as 'not written by anything reachable from x86_fetch_decode_execute (only by initialize_registers in Out.lean)'. Correct the count. Reason: accuracy of the evidence."
    },
    {
      "id": "C-6",
      "severity": "important",
      "kind": "claim-not-in-code",
      "location": "DESIGN.md §1.1 fork bullet list; §2.2–2.3; §6.2",
      "claim": "§6.2: I lean towards fork + v4.36.0",
      "issue": "The frozen statements are written with upstream-only names: `[WellFormedLayout p]`, `Layout p`, `p.toExecutable`, `label?`, and `step1 p.toExecutable s Q` with an implicit labels instance. The fork has no WellFormedLayout and no no_overflow/unique_labels. Its Layout is unindexed, its step1 takes `[Layout] [labels : Labels]` free, and leanVM's analogue of 'addresses distinct' is Host.addr_determines_offset. §1.1's list of fork differences omits the missing WellFormedLayout, and §2.3's justification ('no_overflow makes directive addresses distinct') has no fork counterpart in the document. The fork also has no unique_labels, so `Executable.labels` resolves to the FIRST matching label. That bears on 'the encoder uses the same Labels'.",
      "evidence": "grep -n 'WellFormed\\|no_overflow' fork/Layout-fork.lean → none; Host.lean.fork:24-30, 38; OmniSemantics.lean.fork:36-38",
      "suggested_fix": "Add 'no WellFormedLayout; Host.addr_determines_offset instead; labels not required unique' to §1.1. Give the fork form of step_sim (over [Host] or [Layout][Labels]) next to the upstream one, or freeze only once §6.2 is decided. Reason: the target the design recommends cannot even state the theorem it freezes."
    },
    {
      "id": "C-7",
      "severity": "nit",
      "kind": "evidence-does-not-reproduce",
      "location": "DESIGN.md §1.1 'verified in … the fork's Kraken/X64/OmniSemantics.lean'; Host; glossary 'Host / Placed: leanVM fork's …'",
      "claim": "DEFENCE: fork files in <run>/fork/ are read-only copies",
      "issue": "<run>/fork holds only Layout, Semantics and Syntax. The fork OmniSemantics and Host claims are true (I fetched and checked them), but their evidence is not in the run dir. `Placed` is defined in leanVM, not in the fork: formal/elf/Elf/X64/Basic.lean:94. Also, `GotAt` cited at Elf/X64/Got.lean:19 is the theorem GotAt.byte, not the definition.",
      "evidence": "ls fork/ → 3 files; grep -rn 'def Placed' leanVM/formal → Elf/X64/Basic.lean:94",
      "suggested_fix": "Save the fetched fork OmniSemantics.lean and WP/Host.lean in <run>/fork. Fix the glossary and the GotAt citation."
    },
    {
      "id": "C-8",
      "severity": "nit",
      "kind": "quality",
      "location": "DESIGN.md §1.2 memory keying; §3.4 wrap-around",
      "claim": "D7: wrap at 2^64 agrees on both sides (inferred, not proved)",
      "issue": "The narrative treats `addr` in rb/wb as the 64-bit address. On the real path rme*/wme* → ea_to_la (64-bit canonical check of the start, Segmentation.lean:105-106) → rml08/rml_size truncate to 48 bits (TopLevelMemory.lean:52-53) → rb on a BitVec 48. toInt of that 48-bit value plus offset gives the same per-byte canonical check and the same key mod 2^48. So the wrap example (…FFFE, …FFFF, 0, 1) does agree. I checked it by reading, and the claim can move from 'inferred' to 'verified by reading', citing the full path. rml_size also checks the last byte (LinearMemory.lean:1166).",
      "evidence": "as cited",
      "suggested_fix": "Cite the path ea_to_la → rml → rb. Reason: the wrap lemma will be proved along this path, not on rb alone."
    },
    {
      "id": "C-9",
      "severity": "nit",
      "kind": "claim-not-in-code",
      "location": "DESIGN.md §1.2 'the five Booleans false'; §3.5",
      "claim": "",
      "issue": "Smoke sets six Booleans false; implicit_supervisor_access is the sixth (Smoke.lean:16). UserMode64 pins neither implicit_supervisor_access nor marking_view. Probably irrelevant in app-view, since they feed paging only (unverified), but the design should say so or pin them, given that D5's rationale is to avoid missed dependencies.",
      "evidence": "Smoke.lean:10-16",
      "suggested_fix": "Pin all Boolean registers in userInit, or justify leaving them free."
    },
    {
      "id": "C-10",
      "severity": "nit",
      "kind": "evidence-does-not-reproduce",
      "location": "DESIGN.md §3.4 'the model checks alignment for the same legacy SSE forms'",
      "claim": "",
      "issue": "This is stated as fact with no citation, and it is not checked. Whether the model's check_alignment? flags coincide with Kraken's checkAlign = true sites is a per-instruction fidelity question, and a mismatch in either direction matters: a Kraken path without checkAlign where x86 faults is false assurance caught as a proof failure.",
      "evidence": "no citation in §3.4",
      "suggested_fix": "Mark as inferred, or cite rme_size's check_alignment? callers (TopLevelMemory.lean:278) per family."
    }
  ]
}
```

## Prose

**Overall.** Section 1 is mostly accurate. I traced the claim that matters most for R, the
invariance of `dom dmem`, through every path that writes `dmem`. Only `MachineData.store` and
`storeAvx` (Semantics.lean:455, 465) build a new `dmem`. Both do so only after `loadInt` succeeds at
the same address and width, and `Int.toBytes_length` guarantees the written key set equals the read
key set. The `nonmem_load`/`nonmem_store` continuations, which do replace `dmem`, sit under an
`Effects.All` case that is `False`, and the AVX non-memory paths are `unimplemented`. push, call,
ret and rep all use `.store`/`.load`. So the invariance and the "touches only `dom dmem`" claim
hold, and the `Frame` provability argument in D4 rests on a true fact. The model-side facts also
check out: the exception discipline (no try/catch on the step path), `readReg`/`readByte` errors,
`add_to_iptr`, `rb`/`wb` keying, `choose`, and the `undef_flg` chain.

**The finding that changes the plan is C-1.** It follows from facts the document already records:
R requires a canonical pc, and the model faults on non-canonical control transfers. But the design
never connects them to `ret`. Kraken's `ret` and `call r/m` jump anywhere. x86isa raises #GP on a
non-canonical return address or call target. Since `dmem` contents are free in R, the frozen
`step_sim` is false for every program with a `ret`. This is exactly the kind of Kraken
over-specification the project is meant to find, which makes it good news, but the statement has
to be settled before freezing. Either target a Kraken revision with the check, or add an explicit
canonical-successor condition and show that leanVM can discharge it.

**Other real errors.** The rep step count is count+1, not max(1, count) (C-3). userInit cannot be
both "built as in Smoke" and fixed once E1 makes `sail_model_init` oracle-dependent, and as built it
runs at CPL 0, not in user mode (C-4). The statement sketch does not typecheck against the fork that
§6.2 recommends, because the fork has no `WellFormedLayout` (C-6).

**Drift between DEFENCE and DESIGN.** The two documents agree on content. DEFENCE D8's evidence
does not reproduce as stated: the grep misses `lean/Out.lean`, and the sailThrow count is 11
lines, not 8 (C-5). DEFENCE §"Not done" honestly flags the rep claim and the CPL question, and both
turned out to matter (C-3, C-4). The DESIGN's "verified" label is used for the Effects.All and step1
lines, whose citations are wrong (C-2).

**Not checked by me.** Indirect `jmp r/m` canonical handling in JumpAndLoop.lean, decoder
look-ahead (R8), the R5 layout drift (it needs a run), and whether `x86_operation_mode` depends on
CR0 under userInit.
