# The headline theorem (Stages C3 and D)

Modules: `KrakenRefinement/Sim/Xmss.lean`, `Sim/Xmss/{Classify,Sound}.lean`,
`Programs/{Census,ProgInXmss}.lean`, `Headline.lean`, `Headline/Witness.lean`. All are imported by
the default target (`lake build`). Axiom audit: `test/headline/Axioms.lean`.

## 1. In plain language

Kraken (the kevaundray fork `6930e39c` that leanVM's leanXMSS proofs are written against) and the
x86isa model (ACL2 x86isa, regenerated through Sail into Lean, `vendor/x86isa`) are two independent
descriptions of 64-bit user-mode x86. The headline says:

> For every program whose instructions are all in `S_xmss` and which has no `pop` into `rsp`,
> and every code layout under which the verified encoder produces bytes of exactly the layout's
> sizes: whatever Kraken proves that a run eventually reaches, under Kraken's step strengthened so
> that every successor has a canonical pc and rsp (`step1C`), the model also reaches, without a
> fault, from any model state that agrees with the Kraken state. On the way the model changes only
> the memory at addresses of Kraken's data memory, the general-purpose, vector, rip and rflags
> registers, and within rflags only the bits CF, PF, AF, ZF, SF, DF and OF.

The premise is not Kraken's own `step1`. `step1C` adds `CanonSucc` (canonical pc and rsp after
every step, provisional decision D-A), which Kraken does not check (issue I-1): Kraken accepts a
jump, call or return to a non-canonical target, where hardware faults, so a Kraken proof through
such a branch is not covered. A leanVM theorem is an `Eventually (step1 Host.exe) post s` proof; it
reaches the headline through `eventually_step1C_of_inv_until` (`Statement/Main.lean`), given an
invariant that implies a canonical pc and rsp at every step. The `pop` into `rsp` exclusion and the
rsp half of `CanonSucc` are model artefacts (I-1b, §7).

For the six leanXMSS functions that the ELF layout allows (memcpy, memset, keccak_f,
Hasher::update, Hasher::finalize, LayerSignature::read), the two conditions on the program and the
layout are discharged at their real ELF layout. What a user still has to supply is the agreement of
the start states (`R`, shown satisfiable for the six real entry states on `sixHost`) and a Kraken proof under
`step1C` (`Eventually step1C post s`, shown satisfiable for one step of memcpy). For xmss_verify and
wots_leaf the encoder condition is false at the ELF layout (issue I-2), so the headline says
nothing about them; this is stated as a theorem (`headline_i2`).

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
| `[Host]` | the program, its layout (address and size of every directive), its labels and GOT slots | fixed: `sixHost` (six bodies at their ELF addresses, `Programs/Six.lean`) and each `<p>Host` (`Programs/Enc<P>.lean`) |
| `[SailChoice]` | where the model draws its undefined values from (flags it leaves undefined, etc.) | left universal: the theorems hold for every choice source |
| `ProgIn S_xmss Host.prog` | every instruction of the host program is in `S_xmss`, and none is a `pop` into `rsp` | all eight programs' code (`<p>_progIn`), each single-function host program (`<p>Host_progIn`), and `sixHost`'s program (`sixHost_progIn`) |
| `Encodable Enc.enc hints` | the verified encoder, given the hints, produces for every instruction exactly as many bytes as the layout gives it, and all code addresses are canonical | hints `fun _ => {}` (the default): `six_encodable`, `<p>_encodable` for the six programs. FALSE for xmss_verify and wots_leaf at their ELF layout (`headline_i2`) |
| `R Enc.enc hints s σ` | the model state agrees with the Kraken state: registers, flags, pc, data memory byte for byte, the encoder's bytes of every instruction in the model's memory, code disjoint from data, 64-bit user mode | left as a premise; satisfiable for the six D0 start states on `sixHost` for every choice source with an inhabited state type (`headline_start`, from `start_R`; instantiated at `trivialChoiceSource` in `test/headline/Axioms.lean`). Not shown for the single-function hosts `<p>Host` |
| `Eventually step1C post s` | Kraken proves that every run from `s` reaches a state satisfying `post`, with every intermediate pc and rsp canonical (`CanonSucc`, provisional decision D-A) | left as a premise (leanVM proves `Eventually (step1 Host.exe)`; `eventually_step1C_of_inv_until` lifts it given a canonicity invariant); satisfiable at `startMemcpy` for one step (`memcpy_first_step`) |

`ProgIn` and `Encodable` are discharged for the real vendored programs (`vendor/leanxmss`,
cross-checked against leanVM's own elaboration, `doc/evidence/programs.md` §1) at the real ELF
layout (`vendor/leanxmss/LeanXmssElf/Llvm.lean`), not for toy programs. The single-function hosts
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
| `Headline.lean` | 189 | 0.8 (Lake build line, `c3d/build-clean.log:273`) | |
| `Headline/Witness.lean` | 78 | 4.6 (Lake build line, `c3d/build-clean.log:274`) | |
| `test/headline/Axioms.lean` | 105 | | |

Line counts are after the round-1 edits, which added docstrings and test lines only; the CPU-s
and RSS columns were measured before them.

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
3. **Kraken's definitions.** They are the subject of the claim, not trusted for its truth. But a
   reader who wants "the machine reaches `post`" reads `post`, `Host`, `Layout`, the label and GOT
   resolution and `Eventually` in Kraken's terms; `ProgIn` and `Encodable` are stated over
   Kraken's `Instr` AST.
4. **The encoder's role.** `Enc.enc` is in the statement and checked by the proof (step simulation
   is proved against its bytes), so it is not trusted for soundness. What ties the model's code
   bytes to the real binary is `Image.encode_eq_bytes`/`<p>_check` (`decide +kernel`): every
   instruction of the six programs encodes to exactly its ELF bytes. The ELF facts themselves
   (`LeanXmssElf/Llvm.lean`) come from llvm-objdump through `scripts/import-leanxmss.py`
   (trusted transcription, `programs.md` §1).
5. **The vendored programs** are the output of leanVM's generator on PR #990 head `ae850bda`,
   cross-checked against leanVM's elaboration by `repr` (`programs.md` §1).
6. **Mirror fidelity** (`exec-link.md`): the headline does not use Kraken's `eval` or the fuzz
   runner, so the differential test of the mirrors is not in its TCB. It matters only for reading
   Kraken's hardware fuzzing as evidence about `step1`.
7. **Hypotheses left as premises:** `R` at the start (a user must build a model state that agrees,
   which `rTotal` shows possible whenever the choice source's state type is inhabited and
   `Encodable`, `CodeConsistent`, canonical data addresses, canonical pc and `CodeDisjoint` hold), and `Eventually step1C post s` (leanVM's proof, plus the
   `CanonSucc` side condition of decision D-A; `eventually_step1C_of_inv_until` turns an
   `Eventually step1` proof into it given a canonicity invariant).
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
* **F1** (`c2-aluImm.md`): the model's `rol_spec_8` shifts instead of rotating for counts 9..31,
  a defect of the translation to Sail, not of ACL2 x86isa. `rol r8, imm8` is left out of
  `S_aluImm`, hence of `S_xmss`; the corpus has none (`rolI8_total` in
  `test/c2-aluImm/AluImmCount.lean`, a test outside the default build). The same shape affects
  16-bit rotates for counts 17..31 (by inspection); no form in `S_xmss` uses them.
* Batches B1, B3, B4, B5, B6 report no new finding.

## 8. Not done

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
* `Encodable` for xmss_verify and wots_leaf (I-2, decision D-B).
* Composing with leanVM's `verify_correct` (Claim E, DESIGN §4.2).
