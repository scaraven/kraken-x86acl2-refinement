# The headline theorem (Stages C3, D and E1)

Modules: `KrakenRefinement/Sim/Xmss.lean`, `Sim/Xmss/{Classify,Sound}.lean`,
`Programs/{Census,ProgInXmss,Rodata,Start}.lean`, `Headline.lean`, `Headline/{Witness,Lift}.lean`.
All are imported by the default target (`lake build`). Axiom audit: `test/headline/Axioms.lean`.

## 1. In plain language

Kraken (the kevaundray fork `6930e39c` that leanVM's leanXMSS proofs are written against) and the
x86isa model (ACL2 x86isa, regenerated through Sail into Lean, `vendor/x86isa`) are two independent
descriptions of 64-bit user-mode x86. The headline says:

> For every program whose instructions are all in `S_xmss` and which has no `pop` into `rsp`,
> and every code layout and choice of encoder hints under which this project's encoder `Enc.enc`
> produces bytes of exactly the layout's sizes and every code address (up to one past each
> instruction) is canonical: whatever Kraken proves that a run eventually reaches, under Kraken's
> step strengthened so that every successor has a canonical pc and rsp (`step1C`), the model also
> reaches, without a fault, from any model state that agrees with the Kraken state. On the way the
> model changes only the memory at addresses of Kraken's data memory, the general-purpose, vector,
> rip and rflags registers, and within rflags only the bits CF, PF, AF, ZF, SF, DF and OF.

"The encoder" is not trusted and not separately verified: the step simulation is proved against
its bytes, so a wrong encoding makes a proof fail rather than the theorem false, and for the 1035
instructions of the six programs below its bytes equal those of the locally linked ELF
(`Image.encode_eq_bytes`). "Without a fault" means: `runN n σ = some σ'`, so every model step
returned `.ok`, and `R` at the end pins the model's fault flag `fault_reg` and model-state flag
`ms_reg` to false in `σ'`. The model runs in the app view (§6 item 2): no paging, no page
permissions, no page faults, no interrupts or signals. So "no fault" rules out what the
app-view model raises (for example a non-canonical address or an instruction it cannot decode), not
a page fault; a store to `.text` or a load from an address no process would map does not fault in
the model (Kraken's data memory is the only guard: Kraken gets stuck on an address outside it). Since stage
E1 the start states put `.rodata` (and, as before, the GOT) in that data memory, where Kraken has
no permissions, so a store into `.rodata` succeeds in Kraken and in the model while a process
would fault (`doc/evidence/start.md` §5).

The statement is provisional: it rests on the defaults of decisions D-A (`CanonSucc`), D-D
(parametric statements), D-E (`Frame`) and D-F (the literal user-mode control state), and D-A and
D-D still await a user decision (DESIGN §8).

The premise is not Kraken's own `step1`. `step1C` adds `CanonSucc` (canonical pc and rsp after
every step, provisional decision D-A), which Kraken does not check (issue I-1): Kraken accepts a
jump, call or return to a non-canonical target, where hardware faults, so a Kraken proof through
such a branch is not covered. A leanVM theorem is an `Eventually (step1 Host.exe) post s` proof.
The intended route from it to the headline is `eventually_step1C_of_inv_until`
(`Statement/Main.lean`), given an invariant that implies a canonical pc and rsp at every step.
That route has one instance, on the three-instruction leaf `push %rbx; pop %rbx; ret` with an
invariant that is the concrete run itself (`leaf_eventually_step1C_lifted`, `Headline/Lift.lean`):
it shows the lemma's hypotheses can be met at a `ret`. It has not been exercised on a leanVM proof
or on a symbolic invariant (guard G4a, DESIGN §5.1, not delivered; §8). A generic lift now exists
(`doc/evidence/lift.md`): `eventually_step1C_of_step1` turns any `Eventually (step1 Host.exe)` proof
into `Eventually step1C` under a kernel-checked stack discipline on the program and address-space
hypotheses on the start state, with no invariant from the caller, and `headline_step1` is the
headline with Kraken's plain `step1` premise. What G4a still lacks is a leanVM proof composed with
it. (Since stage COMPOSE, 2026-12-08, that composition exists for leanVM PR #990's head
3a2085219b, not for ae850bda: `compose/` applies `headline_990_ret`, the `S_xmss3a20` counterpart of
`headline_ret`, to leanVM's `verify_correct` and its five callee contracts on `verifyHost`, the
layout of the ELF leanVM's own recipe links; `doc/evidence/compose.md`, `doc/evidence/claimE.md`.)
The `pop` into `rsp` exclusion and the rsp half of `CanonSucc` are model artefacts (I-1b, §7).

`headline` assumes no signals: nothing overwrites the stack between two instructions. It therefore
also holds for a Kraken proof that keeps live data below the 128-byte red zone, which a signal
handler on Linux may overwrite (Kraken #92). `headline_sig W` (DESIGN §3.9) is the variant for
`S_xmss` with an adversarial environment that may overwrite the `W` bytes below `rsp - 128` before
every Kraken step and after the last one; its Kraken premise is the stronger
`Eventually (step1H W) (PostH W post)`, and it holds for every `W`.

For the six leanXMSS functions that the layout allows (memcpy, memset, keccak_f, Hasher::update,
Hasher::finalize, LayerSignature::read), the two conditions on the program and the layout are
discharged at the layout of `xmss_llvm`. That is an ELF this project assembled and linked from
leanVM's assembly text (`signatures-x86_64.s` at leanVM `ae850bda`, through LLVM 23.1.1 MC via
rustc's `global_asm!`, `rust-lld --no-relax`, and this project's own `_start` stub; `encoder.md`).
leanVM builds or ships no such binary, so these addresses are those of a stand-in link, and the
per-binary claim for a leanVM-produced binary (Claim E, DESIGN §4.2) is not made. What a user still
has to supply is the agreement of the start states (`R`) and a Kraken proof under `step1C`
(`Eventually step1C post s`). `R` is shown satisfiable on `sixHost` for six synthetic start states
at the functions' entry addresses: a stack with a return address, the two GOT words, a zeroed
argument buffer, and the ELF's `.rodata` (the Keccak round constants). `Eventually step1C` is shown
satisfiable from `startMemcpy` for one step. For xmss_verify and wots_leaf the encoder condition is
false at the ELF layout (issue I-2), so the headline says nothing about them; this is stated as a
theorem (`headline_i2`).

What the start states can and cannot support (`Programs/Start.lean`, `start.md`):
* Present: every rip-relative address the six programs form (by inspection of the vendored code:
  the round-constant label in keccak_f, the GOT slots of memcpy and memset in update, finalize and
  layer_read) is in the data memory, and Kraken's loads there read the ELF's values
  (`startMem_rc_load`, `startMem_load_rc`, `startKeccakF_rc0`, `start_got_host`). The return
  address and the argument buffers are present.
* Not shown: that any of the six functions runs to its `ret` from these states. The argument
  values and the zeroed buffer contents are read off the prologues, not off leanVM's
  preconditions; whether the buffers are large enough, and whether every pointer a function loads
  from memory (zero here) lands in the data memory, is not checked. Kraken gets stuck at any access
  outside the data memory, so for such a path no `Eventually` proof exists and the headline gives
  nothing.

## 2. The statements (copied from the code)

The definitions used are unchanged from `Statement/Defs.lean` and `Statement/Main.lean`:

```lean
def RefinementFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → Eventually step1C post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
```

`S_xmss` (`Sim/Xmss.lean`), exactly plan §3:

```lean
def S_xmss (i : Instr) : Prop :=
  S_pilot i ∨ S_lib7 i ∨ S_aluReg i ∨ S_aluImm i ∨ S_memAlu i ∨ S_narrowMem i ∨ S_control i ∨
    S_nopAlign i

theorem instrSim_xmss : InstrSimFor Enc.enc S_xmss :=
  instrSim_or instrSim_pilot <| instrSim_or instrSim_lib7 <| instrSim_or instrSim_aluReg <|
    instrSim_or instrSim_aluImm <| instrSim_or instrSim_memAlu <|
    instrSim_or instrSim_narrowMem <| instrSim_or instrSim_control instrSim_nopAlign

theorem stepSim_xmss : StepSimFor Enc.enc S_xmss := stepSim_of_instrSim instrSim_xmss
theorem refinement_xmss : RefinementFor Enc.enc S_xmss :=
  refinement_of_stepSim Enc.enc S_xmss stepSim_xmss
```

Each disjunct and its `instrSim_*` theorem are the batch exports, used as they are
(`Sim/Pilot.lean`, `Sim/Lib/Lib7.lean`, `Sim/Forms/<B>.lean`); `test/headline/Axioms.lean` checks
by `rfl` that `S_xmss` is this disjunction.

The headline (`Headline.lean`):

```lean
theorem headline : RefinementFor Enc.enc S_xmss := refinement_xmss

theorem headline_six :
    letI := sixHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s'
```

`headline_memcpyHost`, `headline_memsetHost`, `headline_keccakFHost`, `headline_updateHost`,
`headline_finalizeHost`, `headline_layerReadHost`: the same statement with `letI := <p>Host`. All
seven are `headline_at H hp he`, which is `headline` with `ProgIn` and `Encodable` filled in.

```lean
theorem headline_start [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := sixHost
    ∀ s ∈ [startMemcpy, startMemset, startKeccakF, startUpdate, startFinalize, startLayerRead],
      (∃ σ, R Enc.enc (fun _ => {}) s σ) ∧
      ∀ (σ : XState) (post : MachineState → Prop),
        R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
        ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
          Frame s σ σ' ∧ SameDom s s'

theorem headline_i2 :
    ProgIn S_xmss xmssVerifyFn.code ∧ ProgIn S_xmss wotsLeafFn.code ∧
    (¬ ∃ L : Layout, ∀ k i, xmssVerifyFn.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (xmssVerifyFn.codeBytes.getD k []).length) ∧
    (¬ ∃ L : Layout, ∀ k i, wotsLeafFn.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (wotsLeafFn.codeBytes.getD k []).length) ∧
    (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat),
      xmssVerifyFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 52) = 0x204b40 →
      ¬ Encodable Enc.enc hints) ∧
    (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat),
      wotsLeafFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 447) = 0x2067f0 →
      ¬ Encodable Enc.enc hints) ∧
    (∀ hints, ¬ @Encodable (xmssVerifyFn.host xmssVerify_noWrap) Enc.enc hints) ∧
    (∀ hints, ¬ @Encodable (wotsLeafFn.host wotsLeaf_noWrap) Enc.enc hints)
```

The signal variant (`Headline.lean`; `RefinementSigFor` in `Statement/RedZone.lean`):

```lean
theorem headline_sig (W : Nat) : RefinementSigFor W Enc.enc S_xmss :=
  refinementSig_of_stepSim W Enc.enc S_xmss stepSim_xmss
```

The one instance of the lifting lemma (`Headline/Lift.lean`, under `leafHost`):

```lean
theorem leaf_eventually_step1 : Eventually (step1 Host.exe) leafPost ⟨d0, 0x401000⟩
theorem leaf_hinv : ∀ s Q, leafInv s → ¬ leafPost s → step1 Host.exe s Q →
    step1 Host.exe s (fun s' => leafInv s' ∧ CanonSucc s')
theorem leaf_eventually_step1C_lifted : Eventually step1C leafPost ⟨d0, 0x401000⟩ :=
  eventually_step1C_of_inv_until leafInv leaf_hinv leaf_eventually_step1 (Or.inl rfl)
```

The end-to-end instance (`Headline/Witness.lean`):

```lean
theorem memcpy_first_step :   -- with `attribute [local instance] sixHost`
    Eventually step1C (fun s => s.data.regs.get64 .rax = buf.toBitVec ∧ s.pc = Host.addrOf 9)
      startMemcpy

theorem headline_memcpy_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := sixHost
    ∃ σ, R Enc.enc (fun _ => {}) startMemcpy σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = buf.toBitVec ∧
        s'.pc = Host.addrOf 9 ∧ R Enc.enc (fun _ => {}) s' σ'
```

## 3. The hypotheses, and where each is discharged

| hypothesis | plain meaning | discharged for |
|---|---|---|
| `[Host]` | the program, its layout (address and size of every directive), its labels and GOT slots | fixed: `sixHost` (six bodies at their addresses in the locally linked `xmss_llvm`, `Programs/Six.lean`) and each `<p>Host` (`Programs/Enc<P>.lean`) |
| `[SailChoice]` | where the model draws its undefined values from (flags it leaves undefined, etc.) | left universal: the theorems hold for every choice source. This buys: where the model leaves a value undefined and Kraken fixes one, some choice source disagrees with Kraken, so a proof could not succeed (Kraken's own `undefined` quantifies over every value, `Effects.All`). It does not catch a flag that the model defines and hardware leaves undefined, if Kraken defines it the same way: that is a bug shared with the model |
| `ProgIn S_xmss Host.prog` | every instruction of the host program is in `S_xmss`, and none is a `pop` into `rsp` | all eight programs' code (`<p>_progIn`), each single-function host program (`<p>Host_progIn`), and `sixHost`'s program (`sixHost_progIn`) |
| `Encodable Enc.enc hints` | the verified encoder, given the hints, produces for every instruction exactly as many bytes as the layout gives it, and all code addresses are canonical | hints `fun _ => {}` (the default): `six_encodable`, `<p>_encodable` for the six programs. FALSE for xmss_verify and wots_leaf at their ELF layout (`headline_i2`) |
| `R Enc.enc hints s σ` | the model state agrees with the Kraken state: registers, flags, pc, data memory byte for byte, the encoder's bytes of every instruction in the model's memory, code disjoint from data, 64-bit user mode | left as a premise; satisfiable for the six synthetic start states on `sixHost` (stack, GOT words, zeroed buffer, `.rodata`; no run to `ret` claimed, §1) for every choice source with an inhabited state type (`headline_start`, from `start_R`; instantiated at `trivialChoiceSource` in `test/headline/Axioms.lean`). Not shown for the single-function hosts `<p>Host` |
| `Eventually step1C post s` | Kraken proves that every run from `s` reaches a state satisfying `post`, with every intermediate pc and rsp canonical (`CanonSucc`, provisional decision D-A) | left as a premise; satisfiable at `startMemcpy` for one step (`memcpy_first_step`). leanVM proves `Eventually (step1 Host.exe)`; `eventually_step1C_of_inv_until` would lift it given a canonicity invariant, a route instantiated only on a concrete leaf run (`Headline/Lift.lean`), not on a leanVM proof (G4a not delivered). Since stage LIFT, `headline_step1` takes the plain `step1` premise directly under the hypotheses of `doc/evidence/lift.md`; no leanVM proof is composed with it at ae850bda. Since stage COMPOSE (2026-12-08) leanVM's proofs at 3a2085219b supply this premise on `verifyHost` (`doc/evidence/compose.md`) |

`ProgIn` and `Encodable` are discharged for the vendored leanVM programs (`vendor/leanxmss`,
cross-checked against leanVM's own elaboration, `doc/evidence/programs.md` §1) at the layout of the
locally linked ELF (`vendor/leanxmss/LeanXmssElf/Llvm.lean`; §1 for how it was built), not for toy
programs. The single-function hosts
of update, finalize and layer_read cover a run only up to its first call (Kraken has no step at
the gap a call lands on, `programs.md` §2); `sixHost` covers update's and finalize's direct calls
to keccak_f. Calls through the GOT land on memcpy/memset only if the data memory holds their
addresses at the GOT slots; the D0 start states do (`start_got_host`).

## 4. Per-batch kernel counts (`Programs/Census.lean`)

Decided by `decide +kernel` over the vendored programs, in the default build, with no leanVM
checkout. Columns: memcpy, memset, xmss_verify, keccak_f, Hasher::update, Hasher::finalize,
LayerSignature::read, wots_leaf.

| classifier | set | mc | ms | xv | kf | up | fi | lr | wl | total | plan §2 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `pilotB` | `S_pilot` | 8 | 7 | 56 | 200 | 44 | 32 | 110 | 220 | 677 | 677 |
| `lib7B` | `S_lib7` | 4 | 5 | 47 | 213 | 23 | 15 | 37 | 96 | 440 | 440 |
| `aluRegB` | B1 `S_aluReg` | 7 | 6 | 44 | 65 | 9 | 7 | 6 | 69 | 213 | 213 |
| `aluImmB` | B2 `S_aluImm` | 3 | 3 | 16 | 111 | 2 | 3 | 14 | 38 | 190 | 190 |
| `memAluB` | B3 `S_memAlu` | 0 | 0 | 31 | 25 | 20 | 20 | 11 | 95 | 202 | 202 |
| `narrowMemB` | B4 `S_narrowMem` | 2 | 2 | 12 | 0 | 1 | 2 | 0 | 27 | 46 | 46 |
| `controlB` | B5 `S_control` | 1 | 1 | 6 | 0 | 3 | 3 | 3 | 18 | 35 | 35 |
| `nopAlignB` | B6 `S_nopAlign` | 2 | 2 | 2 | 1 | 1 | 0 | 1 | 7 | 16 | 16 |
| `xmssB` | `S_xmss` | 27 | 26 | 214 | 615 | 103 | 82 | 182 | 570 | 1819 | 1819 |

`batchCount` (the rows), `batchTotal` (the totals), `xmssCount` and `xmss_total` (last row).
`batch_disjoint`: no instruction of the eight programs is accepted by two classifiers, so these
counts need no priority order and the rows partition the corpus; the B1..B6 rows equal the
report-only tables of the former `Programs/Forms.lean` (`waitCount`), which they replace.
`noPopToRsp` (`Programs/Forms.lean`): no `pop` into `rsp`. Disjointness is claimed for the
instructions of the eight programs only, not for the predicates over all instructions (not
checked; nothing depends on it, since `S_xmss` is a disjunction).

`scripts/leanxmss-report.lean` (outside the build) groups the B1..B6 instructions by mnemonic;
its totals are 213, 190, 202, 46, 35, 16.

## 5. Costs

`/usr/bin/time -f "%U user %M KB" timeout 600 lake env lean <file>` after the build, single runs
on the shared 48-core host (load average about 6 to 20):

| file | lines | CPU-s | peak RSS |
|---|---|---|---|
| `Sim/Xmss.lean` | 43 | 0.42 | 1.78 GB |
| `Sim/Xmss/Classify.lean` | 26 | 0.40 | 1.62 GB |
| `Sim/Xmss/Sound.lean` | 33 | 0.41 | 1.79 GB |
| `Programs/Forms.lean` | 66 | 2.97 | 2.36 GB |
| `Programs/Census.lean` | 71 | 22.41 | 4.34 GB |
| `Programs/ProgInXmss.lean` | 99 | 4.73 | 2.18 GB |
| `Headline.lean` | 189 | 0.8 (Lake build time, from a build log not kept in the repository) | |
| `Headline/Witness.lean` | 78 | 4.6 (Lake build time, same log) | |
| `test/headline/Axioms.lean` | 105 | | |

Line counts are after the round-1 edits of stage D, which added docstrings and test lines only;
the CPU-s and RSS columns were measured before them. Stage E1 changed `Headline.lean`,
`Programs/Start.lean` and the audit file and added `Programs/Rodata.lean` and `Headline/Lift.lean`;
its measurements are in §9.

Every file is under the plan's 60 CPU-s limit; the largest is `Census.lean` (its three
kernel-decided count theorems `batchCount`, `batch_disjoint` and `xmssCount`, each one pass of up
to eight classifiers over 1819 instructions in the kernel).

Default build: `lake build` is 691 jobs. Measured from a clean `KrakenRefinement` library (the
`.lake/build` outputs of every `KrakenRefinement*` module removed; the vendored model, Kraken and
`LeanXmss` kept from the cache, as for any rebuild): `/usr/bin/time` gives 93.9 s wall,
483 s user, 91 s system, peak RSS 4.26 GB of a single process, on the shared host. 234
`KrakenRefinement` modules were built; `Programs.Census` (22 s), `Programs.Six` (20 s),
`Programs.I2` (19 s), `Programs.Start` (10 s) and `Programs.EncKeccakF` (10 s) are the longest.
Of the 237 source modules (`KrakenRefinement.lean` and 236 files under `KrakenRefinement/`), three
are not reached by the default target:
the import-only batch roots `Model/Forms/AluReg.lean`, `AluImm.lean` and `Control.lean` (no
`Model.lean` imports them, and `Model.lean` is outside this change's files). They declare nothing,
and every module they import is built through the `Sim/Forms/<B>` roots, so no proof is left
unchecked. The check `lake build && lake env lean
test/headline/Axioms.lean` on an up-to-date tree takes a few seconds.

## 6. Trusted base, as it stands

What a reader must accept to read the headline as a statement about x86:

1. **The model translation.** ACL2 x86isa `78cd95e`, the Python translator to Sail, the
   hand-written Sail layer, Sail 0.20.3, lean-sail v6 with the v4.36 patch, and the logged
   post-processing T1 to T4 (DESIGN §4.1). The translator and the generated Sail are not under
   version control (issue I-3, DESIGN §7), so this step cannot yet be reproduced from the
   repository alone. A mistranslation that coincides with a Kraken bug
   would be a false agreement. Finding F1 (below) is one such translation defect, found because
   Kraken disagreed.
2. **The statement definitions** of `Statement/Defs.lean` and `Statement/Main.lean` (`R`,
   `Frame`, `SameDom`, `ProgIn`, `Encodable`, `CodeFits`, `step1C`, `CanonSucc`, `runN`, ...), used
   unmodified. Too weak an `R` or too strong an `Encodable` would weaken the claim silently.
   **The process idealisation** is part of them. `R` requires `UserMode64`, which pins every
   register outside the tracked ones, `msrs` and the hidden segment bases to the literal
   `userInitVal` of `Statement/UserInit.lean` (among them the control registers `ctrs`,
   `app_view = true`, and the model's fault flag `fault_reg` and model-state flag `ms_reg`, both
   false), and sets `msrs[0]` (EFER) to `0xD01`. This control state is a fixed literal (decision
   D-F), not read from a Linux process. In the app view the
   model's memory accessors check only that an address is canonical and index memory by its low
   48 bits: there is no paging, no page permission (a write to `.text` succeeds), no page fault.
   The model has no interrupts and no signals between instructions; `headline` assumes none
   (`headline_sig` is the variant with signal-frame clobbers below the red zone, §1). DESIGN §0
   and §4.2 list this idealisation; a reader must accept that a real process behaves like it for
   these programs.
3. **Kraken's definitions.** They are the subject of the claim, not trusted for its truth. But a
   reader who wants "the machine reaches `post`" reads `post`, `Host`, `Layout`, the label and GOT
   resolution and `Eventually` in Kraken's terms; `ProgIn` and `Encodable` are stated over
   Kraken's `Instr` AST.
4. **The encoder's role, and the stand-in ELF.** `Enc.enc` is in the statement and checked by the
   proof (step simulation is proved against its bytes), so it is not trusted for soundness. What
   ties the model's code bytes to a binary is `Image.encode_eq_bytes`/`<p>_check`
   (`decide +kernel`): every instruction of the six programs encodes to exactly its bytes in
   `xmss_llvm`. That ELF is this project's build, not leanVM's: `test/encoder-vs-elf/run.sh`
   assembles leanVM's `signatures-x86_64.s` with rustc 1.99.1's `global_asm!` (LLVM 23.1.1 MC)
   and links it with `rust-lld --no-relax` and this project's `_start` stub
   (`issues/2-elf-witness-align-drift/main.s`). The recipe is trusted to stand for what leanVM's
   build would produce; leanVM ships no binary, so Claim E for a leanVM-produced binary is not
   done (§8). The ELF facts (`vendor/leanxmss/LeanXmssElf/Llvm.lean`, `vendor/leanxmss/LeanXmssElf/Rodata.lean`) come from
   llvm-objdump and from the ELF's section headers through `scripts/import-leanxmss.py` (trusted
   transcription, `programs.md` §1; sha256 of the ELF and of the outputs in `PROVENANCE`).
5. **The vendored programs** are the output of leanVM's generator on PR #990 head `ae850bda`,
   cross-checked against leanVM's elaboration by `repr` (`programs.md` §1).
6. **Mirror fidelity** (`exec-link.md`): the headline does not use Kraken's `eval` or the fuzz
   runner, so the differential test of the mirrors is not in its TCB. It matters only for reading
   Kraken's hardware fuzzing as evidence about `step1`.
7. **Hypotheses left as premises:** `R` at the start (a user must build a model state that agrees,
   which `rTotal` shows possible whenever the choice source's state type is inhabited and
   `Encodable`, `CodeConsistent`, canonical data addresses, canonical pc and `CodeDisjoint` hold), and `Eventually step1C post s` (leanVM's proof, plus the
   `CanonSucc` side condition of decision D-A; `eventually_step1C_of_inv_until` turns an
   `Eventually step1` proof into it given a canonicity invariant, so far instantiated only on a
   concrete leaf run, §1).
8. **Lean's kernel and the three standard axioms.** `test/headline/Axioms.lean` fails (exit 1)
   if any listed theorem uses another axiom; a negative control (a `sorry` and a `native_decide`
   theorem) makes it fail with `unexpected axioms [sorryAx]` and
   `unexpected axioms [bad2._native.native_decide.ax_1_1]`.

## 7. Findings carried into the headline

* **I-1a** (Kraken accepts non-canonical branch targets; hardware raises #GP at the branch): kept
  out by `CanonSucc` in `step1C` (decision D-A, provisional). B5 `Control`'s `jmp rel`,
  `call r64` and `call [rip+e]` are provable only because of it (`c2-control.md`).
* **I-1b** (non-canonical rsp: x86isa faults early, hardware and Kraken do not): the rsp conjunct of
  `CanonSucc` and the `PopToRsp` exclusion in `ProgIn` are model artefacts that narrow the claim.
* **I-2** (empty `.nopalign 16` in xmss_verify and wots_leaf): `headline_i2`. These two programs
  are in `S_xmss`, but `Encodable` is false at any host that puts the directive at its ELF address,
  so the headline gives nothing for them. They are 214 + 570 = 784 of the 1819 instructions
  (`xmssCount`), and xmss_verify is the entry point, so the gap is large. With the empty directive
  erased (not leanVM's program) both are `Encodable` (`xmssVerifyDropped_encodable`,
  `wotsLeafDropped_encodable`, `Programs/I2.lean`): that is the route a host that drops the
  directive would take under decision D-B. Resolving it is decision D-B.
* **I-4** (`.align a, p` with a non-NOP fill byte: Kraken skips bytes the CPU executes): `S_xmss`
  contains only `.nopalign a none` (B6), so it is disjoint from `NopAlignFill` (by inspection of
  the predicates; not a theorem here); every alignment directive of the corpus has no fill byte
  (all 16 are accepted by `nopAlignB`, `batchCount`).
* **I-5** (Kraken's Intel printer drops `OFFSET` on a symbolic shift count): printer only, not on
  the path of any statement here.
* **F1** (`c2-aluImm.md`): the model's 8- and 16-bit `rol` and `ror` shift instead of rotating
  when the count exceeds the width: counts 9..31 at 8 bits, 17..31 at 16 bits. The Lean
  model's `rotate_left_bits` and `rotate_right_bits` (`vendor/x86isa/Out/Prelude.lean`, lines
  370-388) compute `(x <<< places) ||| (x >>> (width - places))` without reducing `places`, and
  `rol_spec_8/16` and `ror_spec_8/16` use them. ACL2 x86isa at `78cd95e` does not have this
  defect: `rol-spec-gen`/`ror-spec-gen` (`machine/instructions/rotates-spec.lisp`) call
  `fast-rotate-left`/`fast-rotate-right`, whose logic definition is bitops' `rotate-left`/
  `rotate-right`, which reduce the count `(mod places width)` (`books/centaur/bitops/rotate.lisp`,
  `fast-rotate.lisp`; checked by reading the ACL2 source at that commit, not by running ACL2). So
  it is a defect of the translation to Sail. Only the 8-bit `rol r8, imm8` was seen through a
  failing proof; the 16-bit and `ror` cases are by inspection of the same functions. `rol r8, imm8`
  is left out of `S_aluImm`, hence of `S_xmss`; the corpus has none (`rolI8_total` in
  `test/c2-aluImm/AluImmCount.lean`, a test outside the default build). No 8- or 16-bit rotate is
  in `S_xmss` (its rotate forms are `RolI64` and `RolI32`).
* Batches B1, B3, B4, B5, B6 report no new finding.

## 8. Not done

(Since 2026-12-08 several items below are done for leanVM PR #990's head 3a2085219b, on
`verifyHost`, the layout of the ELF leanVM's own recipe links, though not for the ae850bda programs
this file is about. Stage ELF (`doc/evidence/claimE.md`): `ProgIn` and `Encodable` for all six
3a2085219b functions, xmss_verify included, on the leanVM-recipe ELF, where I-2 does not arise.
Stage LIFT (`doc/evidence/lift.md`): the generic lift from Kraken's plain `step1` premise,
instantiated for `S_xmss3a20` by stage COMPOSE's `headline_990_step1`/`headline_990_ret`. Stage
COMPOSE (`doc/evidence/compose.md`): leanVM's `verify_correct` and its five callee contracts composed with
the refinement (`verify_refines`, `verify_model`, `<f>_refines`), and model runs to the return
from synthetic start states for memcpy, memset, keccak_f and xmss_verify (`*_reached`). Each item
below says what stays open.)

* An end-to-end run of a whole function on the Kraken side. `memcpy_first_step` covers one
  instruction (measured: about 1 CPU-s of kernel and elaboration time beyond imports, using
  `step1_eq_instrEffect` and the batch lemma `AluReg.mov64_instrEffect`). memcpy with n = 64 from
  `startMemcpy` is about 52 Kraken steps (6 setup instructions and `je`, `test`/`je`, `xor`, the
  `.align`, 8 iterations of a 5-instruction loop, `ret`). It needs a loop invariant over the copy
  loop, flag lemmas for `testb`/`cmp`/`jb`, the `undefined` AF of the logic instructions
  (Kraken's `Effects.undefined` quantifies over every value), and memory reasoning on `startMem`
  (8-byte loads and stores into the argument buffer, and the return-address load after them).
  Evaluating that memory in the kernel is not an option at this size (`startMem` is built from
  about 40 000 hash-map inserts). This did not fit the two-hour box and was not attempted beyond
  the first step.
* A run of keccak_f, update, finalize or layer_read to its `ret` from the start states. Stage E1
  added `.rodata`, so the first round-constant load no longer gets stuck (`startKeccakF_rc0`), but
  no whole-function run is proved and the buffers' adequacy is not checked (§1). Still open at
  ae850bda; at 3a2085219b, `memcpy_reached`, `memset_reached` and `keccakF_reached` give model runs
  to the return on `verifyHost` from leanVM's proofs; update and finalize have start states
  there (`startUpdate`, `startFinalize`) but none shown to meet leanVM's preconditions, so no run
  to the return.
* Guard G4a (DESIGN §5.1): `Eventually step1C` for a real function in leanVM's proof style, through
  `eventually_step1C_of_inv_until` with a symbolic invariant. The lemma has one instance, on a
  concrete three-instruction leaf whose invariant is the run itself (`Headline/Lift.lean`); no
  instance on a leanVM proof exists, so the cost of the D-A side condition for leanVM is not
  measured. A generic lift now exists (`doc/evidence/lift.md`): `eventually_step1C_of_step1` turns
  any `Eventually (step1 Host.exe)` proof into `Eventually step1C` under a kernel-checked stack
  discipline on the program and address-space hypotheses on the start state, with no invariant from
  the caller, and `headline_step1` is the headline with Kraken's plain `step1` premise. What G4a
  still lacks is a leanVM proof composed with it. At 3a2085219b that composition exists
  (`compose/`). leanVM's proofs are used unchanged (no line of them changed); the cost G4a meant
  to measure is now the lift's hypotheses (`DomMargin` and a canonical return address are kept as
  hypotheses of the composed theorems, `compose.md` §2).
* `Encodable` for xmss_verify and wots_leaf (I-2, decision D-B). Still false at ae850bda; at
  3a2085219b wots_leaf is inlined into xmss_verify and `verify_encodable` holds.
* Claim E for a binary leanVM produces: leanVM builds none; the layout here is that of a local
  stand-in link (§1, §6 item 4). At 3a2085219b the layout is that of the ELF leanVM's own link
  recipe builds, run by `scripts/leanvm-elf.sh` with the Lean-bundled clang 23.1.1
  (`claimE.md` §1); no process image is modelled.
* Composing with leanVM's `verify_correct` (DESIGN §4.2). Done at 3a2085219b (`verify_refines`,
  `compose.md`); the verdict on the zero inputs of `verify_reached` is not computed.

## 9. Stage E1 (answers to the final review)

What changed in the code:
* `.rodata` (F-1): `scripts/import-leanxmss.py` also writes `vendor/leanxmss/LeanXmssElf/Rodata.lean`
  (216 bytes at `0x2001c8`, read from the ELF's section headers; `PROVENANCE` gives the bytes'
  sha256 `ded706f0…` and the file's). It was run on the ELF with sha256 `7c2029d7…` (the one
  `PROVENANCE` names; `Llvm.lean` came out byte-identical). `Programs/Rodata.lean` checks the
  first 24 words against FIPS 202 (`keccakRC_eq_lfsr`, `rodata_rc`). `startMem` gains the region;
  `startMem_range` is restated (the `.rodata` range or the old range; `startMem_lt` keeps the
  `< 2^47` bound); `startMem_codeDisjoint` and the GOT and stack lookup lemmas are re-proved;
  `start_R`, `headline_start` and `headline_memcpy_witness` build unchanged in statement.
  `startMem_rc_load`, `startMem_load_rc` and `startKeccakF_rc0` are the positive counterpart of
  the review's `rc_load_stuck`.
* `headline_sig` (F-5) in `Headline.lean` and in the audit.
* `Headline/Lift.lean` (F-3): one instance of `eventually_step1C_of_inv_until`, on the leaf of
  `Statement/Witness.lean`, from a plain `step1` proof (`leaf_eventually_step1`).
* Docstrings only in `Statement/Defs.lean` and `Statement/Main.lean` (F-6).

Costs, `/usr/bin/time -f "%U user %e wall %M KB" timeout 600 lake env lean <file>` after the
build, load average about 1:

| file | lines | CPU-s | peak RSS |
|---|---|---|---|
| `Programs/Rodata.lean` | 80 (78 when measured; a docstring grew) | 0.28 | 0.52 GB |
| `Programs/Start.lean` | 578 | 12.46 | 2.22 GB |
| `Headline.lean` | 213 | 0.48 | 1.82 GB |
| `Headline/Lift.lean` | 76 | 0.46 | 1.68 GB |
| `test/headline/Axioms.lean` | 118 | 0.46 | 1.82 GB |
| `test/d0-start/Axioms.lean` | 44 | 0.36 | 1.68 GB |

`lake build` is 697 jobs after E1.
