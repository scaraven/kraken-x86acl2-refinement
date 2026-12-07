# Shared context: Kraken ↔ x86isa refinement project (read fully before starting)

## Goal
Prove in Lean 4 that Kraken's x86-64 semantics is SOUND with respect to an independently
generated x86isa model. In words: whatever Kraken proves (`Eventually (step1 p.toExecutable) post s`)
also holds on the x86isa machine, started in a related state. This is a forward simulation, not
a bisimulation.

The user's priority: the starting relation must be SATISFIABLE by real programs we care
about. The theorem must not end up being about programs nobody cares about (vacuity).

## Artifacts and paths
- Kraken (the spec under test): /home/devops/riscv-fuzz/kraken
  - Upstream AeneasVerif, HEAD 566929d1, toolchain leanprover/lean4:nightly-2026-09-21.
  - Key files: Kraken/OmniSemantics.lean, Kraken/X64/OmniSemantics.lean, Kraken/X64/Semantics.lean,
    Kraken/Layout.lean, Kraken/Mem.lean, Kraken/Parser.lean, Kraken/X64/Parser*.
- leanVM, which uses Kraken: /home/devops/leanEthereum/leanVM
  - Checked out on branch feat/xmss-asm-host-migration, which is PR #992 stacked on PR #990
    stacked on #989.
  - formal/lean_sig_asm requires a Kraken FORK: github.com/kevaundray/kraken rev 6930e39c…,
    on lean v4.36.0. That fork has Host/Placed/step1.
  - The rustc build that produces x86 asm: formal/lean_sig_asm/rustc/{build.sh, ingest,
    rust-toolchain.toml, *.rs}. Committed output: formal/lean_sig_asm/rustc/asm/signatures-x86_64.s.
  - ELF and RustcIngest: formal/elf.
  - PR #990 is the user's reference for how to generate x86 code faithfully
    (`gh pr view 990 --repo leanEthereum/leanVM`).
- Regenerated x86isa model:
  - Pipeline: ACL2 x86isa 78cd95e → Python translator → Sail 0.20.3 → Lean.
  - Location: /home/devops/riscv-fuzz/sail-x86-from-acl2. Generated Lean is in lean/Out (83 modules,
    about 112k lines); lean-sail v6; toolchain v4.29.0.
  - Translator: sail-x86-from-acl2/translator. Every change is logged in translator/REGEN-2026-NOTES.md.
    Hand-written Sail support is in translator/handwrittenSupport/*.sail, about 1.4k lines.
  - Harness examples: lean/Smoke.lean and lean/Probe.lean.
  - Pipeline script: scratchpad scripts-2026/full.sh. The REGEN notes describe how to rebuild it.
  - SailM = PreSailM RegisterType trivialChoiceSource exception, which is EStateM over
    SequentialState {regs : ExtDHashMap Register RegisterType, choiceState, mem : ExtHashMap Nat (BitVec 8), …}.
  - Registers: rax..r15 (BitVec 64), rip (BitVec 64), rflags (BitVec 32), zmms (Vector (BitVec 512) 32),
    ctrs (Vector (BitVec 64) 17), msrs, segment vectors, and the flags ms_reg, fault_reg, app_view,
    handle_exceptions, enable_peripherals, inhibit_interrupts_one_instruction, …
  - App-view memory key = zero_extend(low 48 bits of linear address, 52).
  - Undefined values: `choose` through ChoiceSource. With trivialChoiceSource, undefined reads as 0.
  - `rep` string instructions run one iteration per x86_fetch_decode_execute (RIP held until count = 0).
  - Harness needs: sail_model_init; app_view := true; ms_reg, fault_reg, enable_peripherals,
    handle_exceptions, inhibit_interrupts_one_instruction := false; rflags := 0x2;
    initialise_64_bit_mode; ctrs[4] |= 0x600 (CR4.OSFXSR|OSXMMEXCPT); and every byte read must be loaded.
  - Out of slice: SSE FP arithmetic (needs ACL2 RTL), PSHUFB, PALIGNR, PBLENDW, SHA, AVX-512 (all
    absent from x86isa), MMX, x87, three-byte opcodes, system instructions.
- New package for this work (git, branch main, no commits yet): /home/devops/riscv-fuzz/kraken-refinement
- Run directory (scratch artefacts, outside the repo):
  /tmp/claude-1001/-home-devops-riscv-fuzz/98e4862d-e7ce-41fb-865c-27d91dea821d/scratchpad/lifecycle-design
- Earlier report on the regenerated model (HTML): /home/devops/riscv-fuzz/sail-x86-from-acl2/REGEN-2026-REPORT.html

## Kraken semantics facts (checked)
- MachineState = {data : MachineData, pc : Int64}.
  - MachineData = {regs (16 GPR UInt64), zmms (32×512), status (cf pf af zf sf of), df, dmem : ExtHashMap (BitVec 64) UInt8}.
- Code is NOT in memory. A Program is a list of directives (label, instr, byteArray, word), and
  `Layout` gives `start` plus an arbitrary positive `instrSize`.
  - Executable.step fetches the directives whose address equals pc.
  - A pc that is not a directive start gives [], i.e. a no-op step.
- Effects.All semantics:
  - done → post.
  - unimplemented, gp_unaligned, nonmem_load, nonmem_store, and a label that fails to resolve → False.
  - undefined → ∀ v (demonic).
  - require_*_access → pass-through.
- A store happens only if loadInt at that address succeeds, so dom(dmem) is invariant across Kraken steps.
- Eventually is inductive, so it means total correctness.
- Executable.eval is the hash-based interpreter. It is NOT the semantics we target.

## Decisions already settled with the user
1. Direction: refinement (Kraken soundness w.r.t. x86isa) first. Progress and precision lemmas
   (completeness direction) come later, as separate theorems.
2. A verified Lean encoder in the statement (arbitrary programs). During testing, bytes may come
   from GNU as, behind the same "bytes + size per instruction" interface.
3. Make the model generic over ChoiceSource. The theorem then holds ∀ choice source: one logged
   TCB edit to the SailM abbreviation.
4. A successful x86isa step: x86_fetch_decode_execute returns .ok, ms_reg and fault_reg stay clear,
   and no model-error stub is reached.
5. Mode: 64-bit user mode, app-view (no paging). addr32 stays allowed as a prefix.
6. step_sim concludes ∃ n (n = 0 for Kraken no-op or zero-size steps; n > 1 for rep). There is no
   n = 0 side rule; instead a lemma: R determines the Kraken state, given dom dmem.
7. The statement is about Kraken step1 and Eventually, imported as-is and never copied.
8. Hypotheses Supported p (instructions in the intersection) and Encodable p. Exclusions are
   hypotheses, never sorry.
9. Pinned versions. Changes need re-checking.
10. Toolchain: the user approved "move the model onto Kraken's nightly". OPEN: leanVM uses the
    kevaundray Kraken fork on v4.36.0, which may make v4.36.0 plus that fork the better target.
    Investigate and justify.
11. A new Lake package, git. No edits to Kraken. Commit at PR-sized milestones.
12. No sorry, no axioms beyond Lean's standard three (#print axioms). Statements are frozen
    once agreed. Every hypothesis gets a non-vacuity witness.

## Relation sketch (user accepted the five choices "for now")
R p s σ :=
- RegsAgree: 16 GPRs equal; zmms equal.
- FlagsAgree: rflags bits 0,2,4,6,7,11 = cf pf af zf sf of; bit 10 = df.
- PcAgree: rip = pc; pc canonical.
- MemAgree, pointwise:
  - every (a,v) in dmem: σ.mem[memKey a] = v, and a is canonical;
  - every instruction byte (from encode at layout addresses): σ.mem[memKey a] = b, a ∉ dmem, a canonical;
  - other memory is unconstrained, so σ may own more memory.
- UserMode64 σ: app_view; ms/fault clear; handle_exceptions false; peripherals and inhibit false;
  64-bit mode; CR4 0x600; rflags bit1 = 1, TF = 0, AC = 0.
- Free (unconstrained): choiceState, FS/GS bases, other MSRs, cycleCount, output.

Choices accepted for now:
- pointwise memory;
- code/data disjoint (no self-modifying code);
- data directives unconstrained (pending a check of how Kraken programs use rodata);
- FS/GS and MSRs free;
- only bit1, TF and AC pinned.

theorem step_sim (hp : Supported p) (he : Encodable p) (h : R p s σ) (hk : step1 p.toExecutable s Q) :
  ∃ n σ' s', runN n σ = .ok σ' ∧ Q s' ∧ R p s' σ'
theorem refinement (…) (hk : Eventually (step1 p.toExecutable) post s) : ∃ n σ' s', runN n σ = .ok σ' ∧ post s' ∧ R p s' σ'

## What the refinement does and doesn't catch (agreed with the user)
- It catches Kraken over-specification (soundness bugs): wrong values, or success where x86isa faults.
- It misses under-specification (Kraken False or undefined where x86isa is defined); that's the job
  of the later progress and precision lemmas.
- It misses bugs shared with x86isa or the translator; only hardware or SDE testing catches those.
- It misses anything out of scope, and mistakes in the TCB of the theorem's own setup (R, the
  encoder, UserMode64).

## Rules for every agent
- Machine: 48 cores, 377 GB RAM. Other agents build concurrently.
- Wrap every lake/lean command in `timeout` (e.g. `timeout 3600 lake build`). Inspect long builds
  instead of waiting blindly: check `ps` elapsed time, locks, and whether logs are advancing. Reuse
  caches (`lake exe cache get` for Mathlib; reuse the existing built .lake/packages) and never rebuild
  big libraries from scratch needlessly.
- Do not edit /home/devops/riscv-fuzz/kraken or /home/devops/leanEthereum/leanVM. Copy into your own
  working dir under the run directory, or into kraken-refinement, if you need changes.
- Don't commit unless your brief says so. Never push. Never contact external services with personal data.
- Report facts with evidence (command + output). Label anything unverified.
