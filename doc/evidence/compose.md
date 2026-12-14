# Composing leanVM's x86-64 theorems with the refinement (stage COMPOSE)

leanVM PR #990 at `3a2085219b3839771e76b206f88aafe3df2a9a18` proves, about Kraken's semantics, a
contract for each of five x86-64 callees (`memcpy_spec`, `memset_spec`, `keccakF_spec`,
`update_spec`, `finalize_spec`) and the end theorem `verify_correct` for the rustc-compiled
leanXMSS verifier. This stage composes those proofs with this project's refinement theorem, so that
their conclusions become statements about the x86isa model. The composition lives in a separate
Lake package, `compose/`, so the main project gains no mathlib or leanVM dependency.

## 1. The theorems in words

All of them are about one host, `verifyHost` (`KrakenRefinement/Programs3a20/Verify.lean`):
xmss_verify and its five callees at the addresses of the ELF that leanVM's own link recipe builds,
with every other symbol a label over unmodelled bytes, and the ELF's GOT slots (`doc/evidence/claimE.md`).

* **`spec_refines`** (`compose/Compose/Spec.lean`, generic in the host). Suppose leanVM proves
  `Spec entry P Q`, the host's program is in `S_xmss3a20`, is `Encodable` and passes the lift's
  stack check. Take a Kraken data state `m` with `P m`, a mapped `rsp`, every mapped byte in
  `[2^13, 2^47 − 2^12)` and a canonical return address `retOf m`. Then every model state `σ` that
  is `R`-related to `⟨m, entry⟩` takes `n` successful model steps (`runN n σ = some σ'`) to a
  state `σ'`. That `σ'` is `R`-related to a Kraken state `s'` with `s'.pc = retOf m`, RSP 8 above
  its entry value, and `Q m s'.data`. The model's bytes at addresses outside the Kraken domain and
  its untracked registers are unchanged (`Frame`), and the data-memory domain is the same
  (`SameDom`). The proof is `headline_990_ret … (hspec m hP)`.
* **`memcpy_refines`, `memset_refines`, `keccakF_refines`, `update_refines`,
  `finalize_refines`** (`compose/Compose/Callees.lean`). These are `spec_refines` at `verifyHost` for each
  of leanVM's five callee contracts, stated with leanVM's own `Pre`/`Post` and entry label.
  leanVM's `update_spec` and `finalize_spec` take the contracts of the callees they call (memcpy,
  memset, keccak_f) as hypotheses. `update_spec'` and `finalize_spec'` discharge those hypotheses
  with leanVM's own `memcpy_spec`, `memset_spec` and `keccakF_spec` on the same host.
* **`verify_refines`** (`compose/Compose/Verify.lean`). This is leanVM's `verify_correct`, with its six
  `Placed` hypotheses discharged at `verifyHost` and its other hypotheses kept verbatim (inputs,
  `StackOk`, the return address at RSP, the read-only round constants and input buffers, the GOT
  slots). The lift adds two hypotheses, the margin and a canonical return address. `R` relates
  the model state to Kraken's at `xmss_verify`'s entry. Conclusion: `n` successful model steps
  reach `σ'`, `R`-related to a Kraken state that satisfies `verify_correct`'s postcondition: pc at
  the return address, RSP + 8, RAX the leanXMSS verdict, memory unchanged outside the 5456 stack
  bytes, callee-saved registers, `zmms` and `df` kept, no mapped byte unmapped.
* **`verify_model`**. This reads the same conclusion off the model's own state through `R`. In
  `σ'`, RIP is the return address, RAX is `if LeanXmss.verifyWithKeccak pk msg sig then 1 else 0`,
  and RSP is the entry RSP + 8. RBX, RBP and R12–R15 have their values in `σ`. At every mapped
  address outside the 5456 bytes below the entry RSP, the model's byte is the one in `σ`. That
  is all `verify_model` states. Unmapped addresses (unchanged by `Frame`), the untracked
  registers, the flags outside `flagMask`, `zmms` and `df` are in `verify_refines` only.
* **Program facts** (`compose/Compose/Programs.lean`). There are three kinds. `<f>_code_eq`: leanVM's
  definitions `NativeRustcX64.Common.<F>.code` and `NativeRustcX64.Xmss.XmssVerify.code` are
  equal, by `rfl`, to the vendored `NativeRustcX64At3a20.*.code` that `ProgIn`, `Encodable` and
  the stack check were proved for. `<f>_placed`: leanVM's `Placed` for each of the six at
  `verifyHost`, at the offsets 7, 40, 74, 870, 1488 and 1597 that `verify_<f>_infix` gives, by
  `decide +kernel`. `entries`: under `verifyHost`, the entry labels of leanVM's statements are
  the ELF symbols (`0x2014e0`, `0x201540`, `0x204990`, `0x205b40`, `0x206460`, `0x206640`).
* **The lift's program condition at 3a2085219b.** It is decided in the kernel on every program.
  `stackLV_<f>` (`compose/Compose/Programs.lean`) checks leanVM's own six definitions, `stack3a20_<f>`
  (`KrakenRefinement/Headline990/Step1.lean`) the six vendored ones, and `stack_verifyHost` the
  host program that the composed theorems use. All pass. This settles the open expectation of
  `lift.md` §1 (the stack probes of the 3a2085219b assembly pass the check).
* **`headline_990_step1`, `headline_990_ret`** (`Headline990/Step1.lean`, main project).
  `RefinementStep1For Enc.enc S_xmss3a20` comes from `refinementStep1_of_refinement
  refinement_xmss3a20`, and its `Spec`-shaped corollary is stated exactly as `headline_ret` is
  for `S_xmss`.

## 2. Every hypothesis and where it comes from

For `<f>_refines` (and, with item 2–5 hypotheses instead of `P`, for `verify_refines`):

| hypothesis | source | status |
|---|---|---|
| `P m` (`MemcpyPre`, …, `FinalizePre`); for verify: inputs, `StackOk`, return address bytes, `ReadOnlyBuf` ×4, `GotSlotsOk` | leanVM | hypothesis, verbatim |
| `Placed <code> k` for the function and its callees | leanVM | discharged (`<f>_placed`, kernel) |
| callee contracts of `update_spec`/`finalize_spec` | leanVM | discharged (leanVM's own specs, same host) |
| `DomMargin m.dmem` | lift | hypothesis |
| `Canonical (retOf m).toBitVec` (verify: `Canonical retAddr.toBitVec`) | lift (postcondition `→ CanonSucc`) | hypothesis |
| `rspOf m ∈ m.dmem` (`StackNear`) | lift | discharged from leanVM's `StackOk` (`rsp_mem_of_stackOk`) |
| `StackDiscipline Host.prog` | lift | discharged (`stack_verifyHost`, kernel) |
| `CodeFits` | lift | half of `Encodable` |
| `R Enc.enc (fun _ => {}) ⟨m, label entry⟩ σ` | headline (start relation) | hypothesis |
| `ProgIn S_xmss3a20 Host.prog` | headline side condition | discharged (`verifyHost_progIn`, stage ELF) |
| `Encodable Enc.enc (fun _ => {})` | headline side condition | discharged (`verify_encodable`, stage ELF) |

So ProgIn and Encodable are not hypotheses. Stage ELF proved both for `verifyHost`, and issue
I-2 does not arise at this head (`headline_990_layout`).

**What leanVM assumes that the model does not need.** The model side holds for every Kraken run.
It never uses `P`. leanVM's preconditions (mapped, non-wrapping, apart buffers, the round
constants, the GOT words, `Placed`) are what leanVM's own proofs use. Only `StackOk`'s mapped
return-address bytes are reused, to discharge the lift's `StackNear`.

**What the model needs that leanVM does not.**
(1) `DomMargin`. Every mapped data byte is in `[2^13, 2^47 − 2^12)`. leanVM allows any address.
(2) A canonical return address. leanVM's `retOf` allows any 64-bit value, and Kraken would
"return" to a non-canonical address (issue I-1a). (3) `R` at the start. Every mapped data byte is
at a canonical address and disjoint from the code bytes. The model's memory holds the encoder's
bytes for every instruction, which `verify_check` shows are the ELF's bytes. Registers, flags and
pc agree, and the model is in 64-bit user mode. (4) The host-level facts above, which are about
the whole host program (all six functions and the gaps between them), not only about the placed
function.

## 3. Non-vacuity

`compose/Compose/Witness.lean` and `compose/Compose/WitnessVerify.lean` use the start states of
`Programs3a20/Start.lean` at `verifyHost`. Those states have a 32 KiB stack with the return
address `0x2014b0` at rsp, the two GOT words, an 8 KiB zero argument buffer and the ELF's
`.rodata`. Every hypothesis is shown satisfiable jointly with all the others:

| theorem | configuration | hypotheses shown jointly |
|---|---|---|
| `memcpy_nonvacuous`, `memcpy_reached` | `startMemcpy`: copy 64 bytes `buf2 → buf` | all: `MemcpyPre`, `DomMargin`, canonical `retOf`, `R` |
| `memset_nonvacuous`, `memset_reached` | `startMemset`: set 64 bytes at `buf` | all |
| `keccakF_nonvacuous`, `keccakF_reached` | `startKeccakF`: the 200 zero bytes at `buf` | all, including `RcAt` (the round constants at leanVM's label, which `rcAddr_eq` puts at `0x200190`, are the ELF's `.rodata` bytes, `rodata_rcBytes`) |
| `verify_nonvacuous`, `verify_reached` | `startXmssVerify` with the all-zero pk (32 B at `buf`), msg (32 B at `buf2`), sig (1556 B at `buf3`), return address `0x2014b0` | all of `verify_refines`'s: `StackOk` (5456), the return-address bytes, `ReadOnlyBuf` for the round constants and the three inputs, `GotSlotsOk` (`start_gotSlotsOk`: the slots `0x207808` and `0x207810` hold memcpy's and memset's ELF addresses, apart from each other and from the stack), `DomMargin`, canonical return address, `R` |
| none | `Hasher::update`, `Hasher::finalize` | not shown: their preconditions ask for a buffer that `Keccak.HasherHolds` some absorbed input, and the zero buffer is not shown to be one |

`R` is shown for every choice source whose state type is inhabited (`start_R`, from `rTotal`).
`compose/Compose/Audit.lean` instantiates the four `*_reached` theorems at Sail's
`trivialChoiceSource`. `verify_reached` says that from this configuration the model returns to
`0x2014b0` with `if LeanXmss.verifyWithKeccak 0 0 0 then 1 else 0` in RAX. Which value that is
was not computed. The start states are synthetic. They are not taken from a real process image
(no loader, no `_start`, a hand-placed stack).

## 4. Packaging

`compose/lakefile.toml` requires three packages:

* `kraken-refinement` by path `..`;
* `lean-sig-asm` by git: `https://github.com/leanEthereum/leanVM`, rev
  `3a2085219b3839771e76b206f88aafe3df2a9a18`, subDir `formal/lean_sig_asm`. A git pin names the
  exact commit whose proofs are composed, and anyone can fetch it. The commit is the head of the
  branch `feat/xmss-asm-on-prereqs` and of `refs/pull/990/head` (checked with `git ls-remote` on
  2026-12-08). A plain `git clone` gets it as long as that branch exists. If the branch is
  deleted, the commit stays reachable only through the PR ref.
* `Kraken` by git at `6930e39c` (the same rev that both sides require). `lake-manifest.json` has
  one Kraken entry, so there is one package, built once in `compose/.lake/packages/Kraken`.
  leanVM's `elf` and `Statement` are path dependencies inside the leanVM clone. mathlib
  (`fc4f59e5`, v4.36.0) and its dependencies are inherited from leanVM's manifest.

The manifest was written by hand from leanVM's manifest and the main project's manifest, not by
`lake update`. Lake accepts it (`lake build` resolves every package without fetching). It was
not compared with `lake update`'s output.

**Untested route.** Without the reuse script, Lake would clone the pinned revisions itself and
build them. That route was not run: no fresh clone-and-build of `compose/` has been done. It would
also compile mathlib from source unless mathlib's cache is fetched first (`lake exe cache get` in
`compose/.lake/packages/mathlib` after the clone). The only tested route is the one below.

**Reusing the built leanVM.** `compose/reuse-leanvm-build.sh LEANVM_CHECKOUT` copies the built
dependency packages of a leanVM checkout at 3a2085219b into `compose/.lake/packages`: mathlib,
batteries, aesop, Qq, proofwidgets, importGraph, LeanSearchClient, plausible, Cli and Kraken. It
copies rather than links, because Lean writes `.olean` files in place and the source stays
read-only. It makes `lean-sig-asm` a local git clone of the checkout with `origin` set to the
manifest URL, copies the build directories of `formal/{lean_sig_asm,elf,Statement}`, and checks
every git package's HEAD against the manifest. Run here against a read-only scratch copy of
leanVM at 3a2085219b (built there), it took 9 s. After it, `lake build` in `compose/` built only the
`Compose.*` modules and replayed every leanVM and mathlib module. Kraken's `.olean` files from
leanVM's build and from this project's build are byte-identical (`cmp` on three modules, the same
trace hashes), so the main project's modules are replayed, not rebuilt.

**Module names.** Lake refuses a workspace in which two packages provide different modules of the
same name ("could not disambiguate the module"). Both vendored generations used leanVM's names:
the ae850bda programs as `NativeRustcX64.Code.*` with `NativeRustcArm.Code.Infix`, and the
3a2085219b programs' infix module as `Elf.Infix`. So both are now vendored under distinct
prefixes. The ae850bda generation uses `--ns NativeRustcX64AtAe85 --infix
NativeRustcX64AtAe85.Infix`. The 3a2085219b generation keeps `--ns NativeRustcX64At3a20` and
gains `--infix NativeRustcX64At3a20.Infix`. `scripts/import-leanxmss.sh` gained `--infix`, which
sets the generator's `Arch.infixModule`. The generated text changes only in those names. Every
renamed ae850bda file equals the old one after substituting the prefixes. The cross-check digests
are unchanged (`8a4cce950fc40eb4`, 8 programs; `21a33ee785a5e86d`, 6 programs), and `--check`
passes for both generations. Only `Programs/Defs.lean` (imports and one `open`) and the lakefile
globs had to follow. A build directory made before the rename still holds `.olean` files under the
old names (`.lake/build/lib/lean/{NativeRustcX64,NativeRustcArm,Elf}`). `lake build` ignores them,
but `lake env lean` (search-path lookup) can pick them up in place of leanVM's modules.
`reuse-leanvm-build.sh` deletes them (`../.lake/build/{lib/lean,ir}/{NativeRustcX64,NativeRustcArm,Elf}`
and their `.olean`/`.ilean`/`.c` siblings), on every run; the main project declares no module
under those prefixes any more. A fresh build does not have them.

## 5. What remains trusted

* The x86isa model as translated (ACL2 → Sail → Lean), and this project's statement definitions
  (`R`, `Frame`, `SameDom`, `runN`).
* leanVM's statement definitions: `Spec`, the `Pre`/`Post` predicates, `verify_correct`'s
  hypotheses and `LeanXmss.verifyWithKeccak`. They are read as leanVM states them.
* The ELF facts: llvm-objdump's instruction bytes and boundaries, `scripts/import-leanxmss.py`'s
  transcription of them, and the claim that `scripts/leanvm-elf.sh` runs leanVM's link recipe
  (`claimE.md`). `verifyHost`'s code is the encoder's output, proved equal to those bytes. It is
  not leanVM's own `Host` for any ELF, because leanVM states its theorems for every `Host`.
* The Lean kernel, including its evaluation in `decide +kernel` (`Placed`, `entries`, the stack
  checks, `rodata_rcBytes`, `got_labels`).
* The prebuilt `.olean` files of leanVM and mathlib. The reuse script copies them from a leanVM
  checkout built elsewhere (here a scratch copy of leanVM at 3a2085219b), and `lake build` in `compose/`
  replays them (checking Lake's trace hashes against the sources) rather than compiling them;
  leanVM's theorems were kernel-checked when that checkout was built, not in this package's build.
  The axiom audit reads their axioms from those `.olean` files.

**Testing evidence, by generation.** The trusted model is tested against hardware and in lockstep
with Kraken (`doc/evidence/hw-model.md`, `doc/evidence/lockstep3.md`), but almost all of that
testing is about the ae850bda programs at the stand-in layout, not the 3a2085219b programs these
theorems use. For 3a2085219b there is only a later, smaller run (hw-model.md, "The 3a2085219b
generation"): 13 one-instruction `MovMI32` vectors on the CPU, from lockstep3's generic start
state (`RunCases.lean`), of which 11 agree and the two fault cases (stores into an unmapped page)
are MODEL WRONG in the known no-paging class (the model writes where the CPU faults; hw-model.md);
and, on `verifyHost` from reduced start states of the same shape as `Programs3a20/Start.lean`'s,
xmss_verify's first 9,000 steps in lockstep3 (three choice sources) and on the CPU, which include
one of its two `MovMI32` instructions, 185 steps of memset and 180 of Hasher::update, and memcpy
and memset to their return on the CPU, all agreeing. keccak_f, Hasher::finalize, most of Hasher::update, the
rest of xmss_verify and the witnesses' exact start states are untested on this generation; for them
the model is trusted as translated, with no testing behind it beyond what the ae850bda run shows for
the same instruction forms.

No longer trusted for these theorems: that the vendored program text is what leanVM elaborates.
`<f>_code_eq` proves leanVM's definitions equal to the vendored ones. Kraken's semantics occurs
only between leanVM's proof and the refinement proof, and both are checked.

Not shown: any statement about a real process (loader, `_start`, kernel), or about another host
or layout. Each other layout needs its own `ProgIn`, `Encodable` and stack check. Also not shown:
which verdict the zero inputs get, start states for update and finalize, and `verify_confined`
(leanVM's variant with every other byte unmapped). That variant composes the same way, with its
restricted start state.

## 6. Build and axioms

```sh
compose/reuse-leanvm-build.sh <leanVM checkout at 3a2085219b, formal/lean_sig_asm built>  # once
timeout 3600 lake build KrakenRefinement
timeout 1800 lake env lean test/headline/Axioms.lean
(cd compose && timeout 3600 lake build)
```

Measured on this machine with every dependency already built: `lake build KrakenRefinement`
1 min 7 s after adding `Headline990/Step1.lean` (that module 67 s, mostly the seven stack checks).
`lake build` in `compose/` took 1 min 8 s from an empty `compose/.lake/build`. Of that,
`Compose.Programs` took 58 s: the six `Placed` decisions (20 s of them for xmss_verify) and the six
`stackLV` decisions. Every other module took under 4 s. With everything built, the three commands
of the check run in about 1 min 10 s in total, and `lake env lean test/headline/Axioms.lean` takes
1.3 s.

`compose/Compose/Audit.lean` is part of the package's default target. `#check_std_axioms n` is an
error unless `n`'s axioms are within `propext`, `Classical.choice`, `Quot.sound`, so `lake build`
fails on any other axiom. It audits leanVM's six theorems and every stated result of this stage by
name (55 lines, all `ok`), and every theorem of the package's `Compose.*` modules, helper lemmas
included, with one `#check_std_axioms_of_modules Compose` line (it reports the count). Checked to fail on `sorryAx` and on a `native_decide` auxiliary axiom
(`lake env lean` on a scratch file that imports `Compose.Audit`). The main project's new theorems
are audited in `test/headline/Axioms.lean`. No `sorry`, `axiom`, `native_decide`, `bv_decide` or
`implemented_by` occurs in the new code.
