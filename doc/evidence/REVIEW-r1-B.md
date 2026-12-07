# Review r1-B: translation / trust chain and the encoder (DESIGN.md §4 and all TCB claims)

Reviewer B, round 1. Read-only. One scratch artefact was produced outside every repo:
`<run>/revB-work/x.lst` (GNU `as` listing of the committed `signatures-x86_64.s`).
Paths: `LV` = `/home/devops/leanEthereum/leanVM/formal`, `SX` = `/home/devops/riscv-fuzz/sail-x86-from-acl2`,
`D` = `/home/devops/riscv-fuzz/kraken-refinement/doc/DESIGN.md`.

```json
{
  "clean": false,
  "summary": "Reviewed DESIGN.md §0, §4, §5.1, §6-7 and DEFENCE D1/D2/D3/D8/F1/F2 against the leanVM ELF machinery and the regenerated-model pipeline. The core logical claim (a wrong encoder cannot make step_sim false; hints cannot weaken it) holds, but the TCB list is incomplete in several places, the end-to-end 'not trusted' claims rest on an unbuilt check with unlisted trusted parts, and F1 is real by code reading and makes Encodable unsatisfiable on the main corpus at the true ELF layout.",
  "claims_checked": [
    {"claim": "D1: a wrong encoder makes step_sim unprovable, never false", "verdict": "holds", "how": "R names encode(p); step_sim quantifies over all R-related states; no path found by which wrong bytes yield a provable-and-false statement. Caveats in B-5/B-6 concern what the true statement is evidence of, not its truth."},
    {"claim": "D1(ii): under (A) parser, rustc, assembler, linker, compare.py, elf_witness.py are not in the end-to-end TCB", "verdict": "holds only conditionally", "how": "True once the per-binary check exists AND the items of B-4/B-5 are added to the TCB. Today no such check exists (M7); see B-4."},
    {"claim": "D1(i): no definition in R other than encode, Hint and the image loader concerns bytes", "verdict": "imprecise", "how": "The image loader is not in R at all (D:345-355); CodeAt uses codeBytes/ctxAt/addrOf. Nit B-10."},
    {"claim": "D2: hints cannot weaken the theorem (∀ hints)", "verdict": "holds", "how": "A hint that selects bytes with a different x86 meaning makes step_sim false for that hint, hence unprovable for ∀ hints. See B-7 for the residual obligation."},
    {"claim": "D3: SailM/SailME at Defs.lean:351-352; undefined_* follow the abbreviation", "verdict": "holds", "how": "grep: SX/lean/Out/Defs.lean:351-352; SpecializationV1.lean:14-22; undef_flg -> undef_read -> undefined_nat (RegisterReadersAndWriters.lean:352-360, Prelude.lean:58-59); lean-sail choose at ConcurrencyInterfaceV1.lean:132-135. No other use of trivialChoiceSource in Out/."},
    {"claim": "D8: all model errors/faults are sailThrow; grep lists only throws", "verdict": "holds for the step, evidence incomplete", "how": "grep finds one catch: Out/Main.lean:106 sailTryCatchE (hand-written x86_run_halt, main.sail). Not in the cone of x86_fetch_decode_execute. See B-9."},
    {"claim": "Known risk: leanVM's checker rejects text relocations (unverified in defence)", "verdict": "holds", "how": "LV/lean_sig_asm/run/check-linked-elf.py:238-241 (DT_TEXTREL/DF_TEXTREL, DT_REL, DT_RELR), :459-460 SystemExit."},
    {"claim": "F1: layout drift in leanVM's ELF witness after a zero-byte .align", "verdict": "confirmed by code reading and an assembler listing; not executed with LLVM", "how": "See B-1."},
    {"claim": "F2: translator uncommitted", "verdict": "holds, and understated", "how": "git -C SX status: 15 modified translator files (805 insertions), and lean/, scripts-2026/, translator/patches-2026/, REGEN-2026-NOTES.md untracked; output/ (generated Sail) ignored. See B-3."},
    {"claim": "§4.1: hand-written Sail support = rb, wb, memi, select_segment_register, logext, floor, mod, rotates, merges", "verdict": "does not hold", "how": "See B-2."},
    {"claim": "§4.2: faithful.sh trusts printer, clang, compare.py", "verdict": "holds", "how": "LV/lean_sig_asm/rustc/ingest/faithful.sh:1-11."}
  ],
  "findings": [
    {
      "id": "B-1",
      "severity": "important",
      "kind": "spec",
      "location": "D:118-120, D:610-611, D:623-632, D:762-763 (R5); DEFENCE F1",
      "claim": "F1 (unverified, R5): possible layout drift ... Needs a run.",
      "issue": "F1 is real by construction, and its consequence for THIS design is stronger than R5 says: for xmss_verify and wots_leaf no Kraken layout equals the ELF layout, so `Encodable p hints` at the true layout (§5.1 step 3) and the byte check (step 4, M7) are unsatisfiable for the main corpus program as ingested. The design ranks this fifth and 'unverified'; it is a blocker for the user's first priority (R satisfiable by real programs).",
      "evidence": "(1) Ingest keeps every in-body `.p2align n` as an instruction: LV/elf/RustcIngest/X64.lean:28-29 (`.p2align n` -> `.align 2^n`), fork Syntax-fork.lean:252 `nopalign` is an `Instr`, fork Layout-fork.lean:40-43 has `instrSize_pos`. (2) The committed asm has in-body `.p2align 4` that emit zero bytes: GNU `as -almn` listing shows no bytes for line 2482 (xmss_verify, before `.LBB4_2`) and line 4328 (wots_leaf, before `.LBB13_21`), while every other in-body align shows NOP bytes (`<run>/revB-work/x.lst`); PR #992's body names exactly these two functions ('zero-byte `.align 16` directives in `xmss_verify` and `wots_leaf`'). (3) Sizes come only from disassembly lines (elf_witness.py:42-70), so a zero-byte align yields no entry; they are zipped positionally with `.instr` directives, with a fallback of 1 when the list runs out and no count check (LV/elf/Elf/ElfWitness.lean:72-76; elf_witness.py:1089-1095, :1109 `max 1`). (4) `byteLen` is computed from the same shifted list (elf_witness.py:923), so `flatSecsOk` (ElfWitness.lean:142-151) compares the layout with itself. Result: the `.nopalign` takes the next instruction's size (here `leaq 520(%rsp),%r14`, 8 bytes), every later instruction in the function takes its successor's size, the last takes 1, and the function is one byte longer than in the ELF. Not run with clang/llvm-objdump (not installed here); GNU as and LLVM MC could in principle differ on which aligns are empty, but (2) has two independent sources.",
      "suggested_fix": "Promote to the top risk and resolve it in the design before freezing statements, because it decides the shape of `Encodable`/`CodeAt`. Options, in my order of preference: (a) state the theorem for p' = p with empty aligns erased and prove a small Kraken-side transfer lemma (`.nopalign` is `next s`; `Semantics-fork.lean:944`), so p stays leanVM's proved program; (b) ask the fork to allow size 0 for `.nopalign` (or make alignment a directive, not an instruction); (c) have leanVM re-ingest without empty aligns. Reason: with `instrSize_pos` and encode_length, (A) cannot be instantiated on the corpus at all. Also add a count check to the witness story (number of sizes = number of `.instr`) and report the drift to leanVM: its `Host` for these two functions is not the ELF's layout, so 'instantiates verify_correct on the real linked ELF' currently holds for a different address assignment."
    },
    {
      "id": "B-2",
      "severity": "important",
      "kind": "trust",
      "location": "D:502 (hand-written Sail row), D:500-501",
      "claim": "",
      "issue": "The list of trusted hand-written pieces is far from complete, and the 'not re-checked' list covers only what the REGEN notes happen to name. The whole integer/bit primitive layer under every instruction is hand-written, as are the register file and several semantic decisions.",
      "evidence": "SX/translator/handwrittenSupport/prelude.sail defines by hand (grep '^function'): loghead/logtail/logbitp/logbit (int and bits), logapp, logcons, lognot_int, logand_int, logior_int, logxor, binary_logext, ash_left_int, ash_int, abs, floor2, mod, trunc, trunc_signed, bitslice, signed_bitslice, bits_of_int, check_range, changeSlice_int/bits (= part-install), genericBitstructAccessor/Updater (every bitstruct field read/write: rflags, prefixes, modr/m, sib), rotate_*, merge_*, memi, rb, wb, `feature_flag_fn(feature) = 1` (prelude.sail:44-45: every CPUID feature reported present). registers.sail:46-88: the GPR index -> register map (0=rax,1=rcx,2=rdx,3=rbx,...). register_accessors.sail: rgfi, write_rgfi, read_rip (truncate to 48), write_rip, read_msr/write_msr. opcode_ext.sail:41-43: `x86_operation_mode` is hand-written and returns only Mode_64bit or Mode_Compatibility; :45-46 the `prefixes` bitfield layout is hand-written; :48-78 extension hooks that, when true, bypass x86isa's dispatch (all `false` today; wired in at manualInterventions.py:327-337). main.sail: initialise_64_bit_mode (used by `userInit`). Python-side hand-written semantics: specialTokens.py (3212 lines), handwritten_tokens.py (409), manualInterventions.py (527), config_patterns.py forced_argument_types/forced_variable_types/forced_return_types (:39-106, e.g. `'x86-operand-to-reg/mem': operand bits(128)`, `'!rgfi-size': val bits(64)`), replaced_bodies (:65-71), exclude_lisp; the 'Primitive translations' table in REGEN notes (logapp, b-not, install-bit, member, integerp := true, mbt := true, pos-fix, expt). REGEN notes 'Known approximations inherited from 2023': `zp x` is translated as `x == 0`, exact only for naturals: this one silently changes a value (ACL2 `(zp -1)` = t), so it is FA-capable, not FN.",
      "suggested_fix": "Replace the single row by an inventory table generated from the files (one line per hand-written function or override: ACL2 counterpart, re-checked in 2026 yes/no, which instruction families sit above it), and make 'every hand-written piece under family F re-checked or covered by T1' an entry condition of M5/M6 rather than a remark. List `feature_flag_fn = 1`, the hand-written `x86_operation_mode`, the forced types and `zp` as deliberate semantic assumptions. Reason: the user ranks translation as the least trustworthy part; a wrong `changeSlice`, `logext` or GPR index map is exactly the kind of error that both a hand-written encoder and a proof written against the generated Lean will silently absorb."
    },
    {
      "id": "B-3",
      "severity": "important",
      "kind": "trust",
      "location": "D:15, D:500-501, D:506, D:748, D:769 (R10)",
      "claim": "F2 / R10: uncommitted translator; 'Apply as a checked patch; CI diffs regenerated output + patch against the vendored copy'",
      "issue": "Three things. (i) Nothing of the model is under version control or hashed: not the translator edits, not the pipeline scripts, not the generated Sail, not the 112k lines of Lean the theorem will be about. R10 is ranked last although every proof depends on the exact text. (ii) The proposed mitigation for E1 ('CI diffs regenerated output') presupposes a regeneration CI can run; it needs a live ACL2 server with x86isa loaded (`callACL2.py`), an opam Sail switch, and hard-coded absolute paths (`scripts-2026/full.sh`), none pinned. (iii) 'ACL2 server macro expansion ... Low risk: ACL2 does the expansion' is contradicted by the notes: the lexer bug fixed in 2026 'commented out the rest of [a form]' when a `;` was glued to a word, i.e. the Python side silently dropped code before ACL2 saw it. What is sent to ACL2 and how the reply is spliced is translator code, not ACL2. The row also omits that the translation relies on x86isa's guards being verified at 78cd95e ('unreachable under the guard', notes items 14, 16, memory primitives) and never says whether `mbe` takes `:logic` or `:exec`.",
      "evidence": "`git -C SX status --short`: 15 `M` files under translator/, `?? lean/`, `?? scripts-2026/`, `?? translator/patches-2026/`, `?? translator/REGEN-2026-NOTES.md`; `git ls-files output` is empty. SX/scripts-2026/full.sh hard-codes /home/devops paths and `$S=/tmp/x86-regen`. REGEN-2026-NOTES.md 'Mechanical ports' table, Lexer row. `git log -1` of SX is the 2023-era `0c6c023`.",
      "suggested_fix": "Before M0 is frozen: commit translator + scripts + notes + generated Sail + generated Lean in SX (or vendor into kraken-refinement/model) and record SHA-256 of every `Out/*.lean` and of the Sail output in the pinned-inputs table; record the ACL2 build (Lisp, commit, whether x86isa books were certified) and the Sail opam lock. State E1's check as 'vendored file hash + a patch file whose only hunks are Defs.lean:351-352', which needs no regeneration. Re-classify the macro-expansion row as translator risk. Reason: a theorem about an unversioned 112k-line artefact cannot be re-checked, and decision 9 (pinned versions) is not met today."
    },
    {
      "id": "B-4",
      "severity": "important",
      "kind": "claim-not-in-code",
      "location": "D:58-88 (picture), D:556-563 (§4.3 steps 4-5), D:536-542 ('Not trusted' column)",
      "claim": "With the per-binary check, the encoder, the parser, rustc, the assembler, the linker, compare.py and elf_witness.py all leave the TCB of the end-to-end claim. What remains: the model chain, R and UserMode64, the ELF image loader, and the Lean kernel.",
      "issue": "The 'what remains' list is incomplete, and the picture presents as established something that exists only as an M7 sketch. Missing trusted items: (1) how the ELF file becomes a Lean term: a generated literal is produced by an untrusted script, so either that script is trusted or the file's hash is computed in the kernel; (2) the gap between the Lean image-loader model and what actually maps the file (Linux execve, ld.so or static-PIE self-relocation, load bias; see B-5); (3) the statement-level definitions `xstep`, `runN`, `memKey`, `Canonical`, `Frame`, `Supported`, `R_of_project`/`toX`, and the data check, which the doc lists only as 'R and UserMode64'; (4) the assumption that a real user process is an app-view x86isa run: no interrupts or signals between instructions, no page faults, W^X and RELRO as the reason rodata/GOT stay constant (check-linked-elf.py relies on PF_W and PT_GNU_RELRO, :413, :540-563, :624, which the model cannot express), and control state equal to the harness state `userInit` (CR4 = 0x600 exactly is not what Linux sets), so R is not satisfied by any real process state and the end-to-end theorem is about the idealised machine; (5) the composition itself: the per-binary theorem must be about the same Lean term p, the same `Labels` (label and gotSlot) and the same layout that leanVM's `verify_correct` instance uses, i.e. the fork's `Host`, which is PENDING TOOLCHAIN. Until all of that is built, the parser, printer, clang, compare.py and elf_witness.py remain exactly as trusted as they are today for any statement about the shipped binary, and the general theorem (arbitrary p) says nothing about them.",
      "evidence": "D:480-482 ('R_of_project ... sketch only, M7'), D:737-738 (M7), D:640 (PIE relocation 'in the TCB' but absent from the list at D:562-563), LV/lean_sig_asm/run/check-linked-elf.py:9 ('shared library, PIE, or static executable'), elf_witness.py:12, :187-192 (`--load-bias`).",
      "suggested_fix": "Split §4.3 into two named claims with separate TCB tables. Claim G (general, proved by step_sim): 'x86isa running encode(p) refines Kraken's AST semantics of p'; TCB = model chain + statement definitions; it validates AST semantics against bytes and nothing about text, parser, or any binary. Claim E (per binary, M7): TCB = Claim G's + ELF-to-Lean transcription + loader model + process-environment assumptions + data check. Mark every 'Not trusted' cell in §4.2 and the picture as 'not trusted once M7 exists'. Reason: the user asked what is in the TCB; a list that is true only of a future artefact, and omits five items, misstates it."
    },
    {
      "id": "B-5",
      "severity": "important",
      "kind": "spec",
      "location": "D:557-558, D:620-642 (§4.4)",
      "claim": "",
      "issue": "The byte check is 'ELF bytes at the ELF addresses = encode(p) at the ELF's layout', one layout. leanVM's linked artefacts may be ET_DYN (shared library or PIE), loaded at an ASLR bias; leanVM regenerates its witness per `--load-bias`. The design has no statement that the check at bias 0 transfers to bias b. It does for purely RIP-relative code, but `encode` takes `ctx.addr` and absolute label values, so it is not bias-invariant in general (absolute `movabs $sym`, `disp32` absolute addressing, `R_X86_64_64` words in data, jump tables of absolute addresses), and `Canonical`/CodeFits/`rel32` range conditions depend on the bias too. Without this, the end-to-end claim holds for one address assignment that the running process almost never has.",
      "evidence": "LV/lean_sig_asm/run/elf_witness.py:187-192 (shift_addresses), :1570, :1596; check-linked-elf.py:9, :26-28 (ET_DYN GOT slots via R_X86_64_RELATIVE). D:586-590 EncCtx carries `addr` and `label?` as absolute Int64.",
      "suggested_fix": "Add to §4.4 either (a) a lemma `encode_shift`: for instructions in a position-independent subset, `encode` at `addr + b` with labels shifted by `b` returns the same bytes, plus a `PositionIndependent p` hypothesis checked per binary, giving a theorem ∀ b with one kernel check; or (b) restrict Claim E to ET_EXEC and say so. Make GOT/rodata contents under `R_X86_64_RELATIVE` part of the same ∀ b statement. Reason: otherwise the per-binary check has to be re-run in the kernel for each process, which nobody will do."
    },
    {
      "id": "B-6",
      "severity": "important",
      "kind": "spec",
      "location": "D:323-328 (§2.6 'Caught? Yes' rows), D:552-560, D:602-604",
      "claim": "D1(iii): the encoder is in the TCB only of claims about assembly text. That claim is not one we need.",
      "issue": "The user's stated goal includes finding Kraken bugs, and Kraken's parser and printer are part of Kraken. By construction the theorem validates Kraken's AST semantics against bytes chosen by an encoder that the same people write while trying to make step_sim go through. Two consequences the design does not state. (1) Any text-to-AST error in Kraken (operand order in AT&T syntax for `sub`/`cmp`/`shld`, which operand of a two-operand `imul` is the destination, the width a suffix selects, a mnemonic alias) is invisible to step_sim: the AST semantics and an encoder written from the AST agree with each other, and the theorem is true. Only the byte check sees it, and only for instruction forms and operand shapes that occur in a checked binary. (2) There is a standing incentive: when a family will not prove, 'fix the encoder' is the cheap edit, and an encoder adjusted to Kraken's semantics converts a Kraken soundness bug into a text-meaning bug, which Claim G then certifies. The §2.6 'Yes' entries are therefore conditional on the encoder emitting what a real assembler emits for the text Kraken's parser maps to that AST, which nothing in the plan establishes outside the corpus. 'Correctness obligation of the encoder: None' is right for soundness and wrong for the value of the result.",
      "evidence": "D:602 ('None, separately'); D:615-616 keeps assembler bytes only as a 'testing source'; no milestone in D:728-738 tests `encode` against an assembler.",
      "suggested_fix": "Add an explicit gate (M2 or M3): for every form in `Supported` and every admitted hint, on random operands, `encode` = bytes from GNU as and from LLVM MC for the text Kraken's printer emits for that instruction, and parse(print(i)) = i. Record its coverage next to each family theorem. Require that an encoder change after a family's proof starts is logged with the assembler evidence. Add a row to §2.6: 'Kraken parser/printer maps text to the wrong AST: caught only by the per-binary byte check or the encoder differential test, never by step_sim'. Reason: it turns the one place where encoder and Kraken can be wrong together from an unexamined assumption into a tested one, at low cost, and it is the difference between 'Kraken's `shr` is right' and 'some bytes behave like Kraken's `shr`'."
    },
    {
      "id": "B-7",
      "severity": "nit",
      "kind": "spec",
      "location": "D:583-600",
      "claim": "D2: hints cannot weaken the theorem",
      "issue": "Holds. Two loose ends: `EncCtx.size` is an input to `encode`, so the layout, not only the hint, can select a form (for example padding to `size` with redundant prefixes); and '0 is LLVM MC's default' is an empirical claim with no check. Neither can make the theorem false; both enlarge what must be proved per family.",
      "evidence": "D:586-593.",
      "suggested_fix": "Say that `size` is checked, never used to choose a form, and fold the 'default' claim into the differential test of B-6."
    },
    {
      "id": "B-8",
      "severity": "nit",
      "kind": "spec",
      "location": "D:418-423, D:557, D:656",
      "claim": "",
      "issue": "'ELF bytes = encode(p)' cannot hold for the whole program as leanVM builds it: the ingested program replaces each panic entry by a label plus `.byteArray #[0x0f,0x0b]` placed where the ELF has the real panic function, and those bytes differ from the ELF by design. The design's CodeAt covers `.instr` only, so nothing breaks, but the check must be stated as 'for every `.instr` directive', and the data check as 'rodata and GOT only, not trap directives'.",
      "evidence": "LV/elf/RustcIngest/X64.lean:32-33; Core.lean:738-741, :29-32; compare.py:6-8 ('other than the traps').",
      "suggested_fix": "State the scope of both checks in §4.4 and note that reaching a trap is `False` in Kraken (non-empty byteArray), so no claim is made there."
    },
    {
      "id": "B-9",
      "severity": "nit",
      "kind": "evidence-does-not-reproduce",
      "location": "DEFENCE D8; D:178-184",
      "claim": "grep -n sailThrow lists 8 sites, all throws",
      "issue": "A grep for throws does not show there is no catch. There is one: `sailTryCatchE` at SX/lean/Out/Main.lean:106 (the hand-written `x86_run_halt`, which turns an `Emsg` into a normal return). It is outside the cone of `x86_fetch_decode_execute`, so the conclusion stands, but '.ok implies no fault' is a property of the call graph that should be pinned.",
      "evidence": "`grep -rn 'sailTryCatch' SX/lean/Out/*.lean` -> Main.lean:106; main.sail `x86_run_halt` try/catch.",
      "suggested_fix": "State that `xstep` must call `x86_fetch_decode_execute` directly and never `x86_run_halt`; add a build-time check that no module imported by Step.lean mentions `sailTryCatch`."
    },
    {
      "id": "B-10",
      "severity": "nit",
      "kind": "quality",
      "location": "D:506, D:508, D:499, D:733, D:795; DEFENCE D1(i), D3",
      "claim": "",
      "issue": "(a) E1's effect is labelled US; a model edit cannot make Lean unsound, it is FA. (b) E1 is two lines (SailM and SailME) plus a definition, not one. (c) T2 (hardware/SDE) is cited as the only defence against shared bugs but has no milestone or owner; T1 is scheduled at M3 with no pass criterion. (d) D1(i) lists the image loader as part of R. (e) `feature_flag_fn = 1` means the model never raises #UD for a missing CPU feature; with `-C target-cpu=x86-64` this is harmless for the corpus but is an FA source for arbitrary p and belongs under 'where the model is stronger than hardware', a heading §4.1 lacks (it has only 'weaker').",
      "evidence": "SX/lean/Out/Defs.lean:351-352; D:530-532; prelude.sail:44-45.",
      "suggested_fix": "Correct the labels; give T1 and T2 milestones and pass criteria; add a 'model stronger than hardware' paragraph (feature flags, app-view without faults, TLB choice)."
    }
  ]
}
```

## Prose

**What survives attack.** The central argument is sound. I could not construct an encoder bug, a hint,
or a label assignment that makes `step_sim` provable and false: every such attempt either changes the
bytes' x86 meaning (then the statement is false and unprovable) or changes both sides together (then the
statement is true, about bytes that differ from the shipped ones, and a byte check sees it). The fork's
unresolved-label value `-1`, labels fed to both `step1` and `encode`, and data directives outside `CodeAt`
do not open a hole. The text-relocation claim the defence left unverified is true.

**Where the design overstates.** The problem is the step from that true statement to "what need not be
trusted":

- B-4 and B-5: the "not trusted" column describes a system that exists only after M7 and whose own trusted
  parts (file-to-term transcription, loader and load bias, process environment, exact `userInit` state,
  composition with leanVM's `Host`) are not listed.
- B-6: the theorem certifies AST semantics against bytes picked by an encoder written by the prover. Kraken
  parser/printer errors, and encoder edits made under proof pressure, are caught only on binaries that are
  byte-checked. The design should say so and add an assembler differential test as a gate.
- B-2 and B-3: on the model side, the hand-written trusted surface is several times what §4.1 lists (the
  whole integer/bitfield primitive layer, the register map, `x86_operation_mode`, `feature_flag_fn = 1`,
  forced types, the `zp` approximation), and none of the pipeline or its output is versioned or hashed.

**F1.** By code reading plus an assembler listing, F1 is real: two in-body `.p2align 4` in `xmss_verify`
and `wots_leaf` emit no bytes, the ingest keeps them as `.nopalign` instructions, and the witness zips
disassembly sizes positionally with no count check, so sizes shift after each one and the function grows
by one byte. I did not run LLVM's tools (not installed). For this project the consequence is that
`Encodable` cannot hold at the true layout for the main corpus program, so B-1 has to be settled in the
statement design, not left as risk five.

**Not checked.** I did not compare any hand-written Sail primitive with its ACL2 definition, did not read
the fork beyond the three copied files, and did not run any Lean.
