# Claim E: the headline's side conditions on an ELF built by leanVM's own recipe (PR #990 at 3a2085219b)

`headline` (`KrakenRefinement/Headline.lean`) is generic. It holds for every `Host` whose program
is in `S_xmss` and which is `Encodable` (the encoder gives every instruction its layout size). A
new assembly therefore changes nothing in the theorem. It changes only:

1. Which instruction forms occur, and so whether the program is in `S_xmss`. At 3a2085219b two
   instructions of xmss_verify, both `movl $imm32, disp(%rsp)` (`MovMI32`), are not accepted by
   the classifier `xmssB` (sound for `S_xmss`, not complete). By inspection no `S_xmss` form is a
   32-bit store of an immediate; that non-membership is not kernel-proved, and nothing proved
   depends on it (`S_xmss3a20 = S_xmss ∨ MovMI32` is used either way).
2. The layout (addresses and sizes) and the GOT, and so `Encodable` and issue I-2. Both are facts
   about one ELF and have to be re-established for each one.

This file records how those facts were established for leanVM PR #990's head
`3a2085219b3839771e76b206f88aafe3df2a9a18`, on the ELF that leanVM's own link recipe builds.

## 1. The ELF: leanVM's recipe

At 3a2085219b, `formal/lean_sig_asm/run/xmss-check.sh` links the x86-64 ELF with
`link_xmss_elf x86_64 -Wa,-mrelax-relocations=no`:

```
clang --target="$arch-unknown-linux-musl" "$@" -c "$native/rustc/asm/signatures-$arch.s" -o "$tmp/sig_xmss_$arch.o"
"$llvm_objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden "$tmp/sig_xmss_$arch.o"
printf 'int xmss_verify(void*,void*,void*); int _start(void){return xmss_verify(0,0,0);}\n' |
  clang --target="$arch-unknown-linux-musl" -x c -c - -o "$tmp/main_xmss_$arch.o"
"$rust_lld" -flavor gnu --no-relax -o "$tmp/xmss_$arch" "$tmp/main_xmss_$arch.o" "$tmp/sig_xmss_$arch.o"
```

`scripts/leanvm-elf.sh SIGNATURES_X86_64_S OUTDIR` runs these lines unchanged except for the tool
paths:

| tool | used | sha256 |
|---|---|---|
| clang | 23.1.1 (llvm-project 6dfe1677ab8d), shipped with Lean v4.36.0 (`~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang`) | `df2e7d9b9e23822587cf04ac28f206a1ddaac5053312a4c875acf5608701b9d2` |
| llvm-objcopy | default rustup toolchain nightly-2026-10-03 (rustc 1.101.0-nightly 0abfedbc7), sysroot `bin/` | `5fb27da15eb47f828e9a0d1c750fdd9b2d8f354ade9541b83f4595f7121f7b54` |
| rust-lld | same sysroot, LLD 23.1.1 | `07fedcbb37a5a0c0194812062f330230a080cea46fb30cc4eaa2bfe1f09b9a49` |

leanVM's script takes `llvm-objcopy` from PATH, falling back to the rustc sysroot, and always takes
`rust-lld` from the sysroot of the toolchain rustup selects in the directory the script is invoked
from (only its `lake` commands cd to `formal/lean_sig_asm`). Invoked from leanVM's repository root
that is the default toolchain, which is what the script here uses. From `formal/lean_sig_asm/rustc`
rustup would select that directory's `rust-toolchain.toml` (1.99.1, whose sysroot has `rust-lld`
but no `llvm-objcopy`). With `RUSTUP_TOOLCHAIN=1.99.1` and the nightly `llvm-objcopy` the ELF is
byte-identical to the default-toolchain ELF built in the same directory (file hash `6f34bdae…`
both, directory-dependent as explained below; both `rust-lld` are LLD 23.1.1 of llvm-project
1b9c0d5ff9bb).
This machine has no clang on PATH. An attempt to download and run a separate LLVM release clang was
refused by this environment's permission system, and nothing was done to get around that refusal.
The clang used is the one that ships with the Lean toolchain. It is a real clang driver (so it is
not the rustc-integrated-assembler stand-in used for issue 2 at ae850bda), and its LLVM is
23.1.1, the same release as leanVM's pinned rustc's LLVM. Whether leanVM's CI uses a
different clang build is not known. A different clang release could in principle relax or pad
differently. The address check of section 2 would show any resulting layout change, but only on an
ELF built with that clang.

Inputs and outputs (`vendor/leanxmss3a20/LeanXmss3a20Elf/ELF-PROVENANCE`):

| file | sha256 |
|---|---|
| `formal/lean_sig_asm/rustc/asm/signatures-x86_64.s` at 3a2085219b | `1fcccc71a977358ace10649c503f72991f3065abd6e3303ec0bf947668499774` |
| `main_xmss_x86_64.o` | `0b6baadd9dd8838da0108e2eb41acde735458765db0a24e3b31ff72434ec543c` |
| `sig_xmss_x86_64.o` / `xmss_x86_64` (the ELF), from one scratch-directory build (not vendored; informational only, directory-dependent) | `229f7753…` / `04e6620d38aaafeba854a04c4b477c3669ef01875f38a7986e4c87d360e8f53c` |
| loadable image of the ELF (`llvm-objcopy -O binary`) | `05b8ff09ade816ec8db45127b2f620e069d185a959ec0563aff0e54799d6a322` |

The `.o` and ELF hashes depend on the directory the script is run from, because clang writes it
into the debug sections as `DW_AT_comp_dir`. The same command run from the scratch directory
gives sig.o `2a18d331…` and ELF `b0729ccd…`, and from the worktree root ELF `90e87d87…`. The
loadable image (code, `.rodata`, GOT) is the same, `05b8ff09…`, in every case. Compare the image
hash, not the file hash. `leanvm-elf.sh` prints the image hash in `tools.txt`, and the generated
`Elf.lean`, `Rodata.lean` and `LeanXmss3a20Elf/PROVENANCE` name the ELF by the image hash only, so
`import-leanxmss.py --gen 3a20` regenerates them byte for byte from a build in any directory
(checked on the builds from a scratch copy of leanVM at 3a2085219b and from another directory).

**Stand-in vs recipe.** This project's earlier stand-in recipe (rustc's integrated assembler as
`clang -c`, a `_start` written in assembly) gives a different ELF at 3a2085219b (`b56ac50b…`). At
ae850bda the leanVM recipe gives `c853e66f…` (image `a2b2f9e4…`) against the stand-in's
`7c2029d7…`. The file hashes `6f34bdae…`, `b56ac50b…` and `c853e66f…` are directory-dependent like
the ones above (a later rebuild of the ae850bda recipe ELF in another directory gave file
`fe898941…`, image `a2b2f9e4…`); only image hashes are comparable across builds. The C `_start` and the assembly one differ in size, so in the recipe ELF every
function starts 16 bytes lower (memcpy at 0x2015d0 against 0x2015e0). The theorems below are about the leanVM-recipe ELF only.

## 2. Per-directive address check; issue I-2 at 3a2085219b

`scripts/check-layout.py --asm S --elf ELF --layout L.json [--objdump OD]`. Here `L.json` is the
output of leanVM's own `elf_witness.py --scheme xmss --arch x86_64 --emit-layout-json`, run
unmodified from a `git archive` copy of the head in question. For every directive that leanVM's
ingestion (`RustcIngest` `cleanLines`) makes of each function, the script compares two
placements:

* the witness placement (`vaddr`, then one `instr_sizes` entry per `.instr`, as `instrSizeList`
  does, with `max 1` and a fallback of 1);
* the real placement (the directives walked over the ELF's llvm-objdump instructions: an
  instruction is the ELF instruction at the current address, and `.align a` is the ELF bytes up
  to the next multiple of `a`, or none).

It fails if any address or size differs.

| ELF | result |
|---|---|
| 3a2085219b, leanVM recipe | **PASS**: 0 of 6 functions drift; 1664 directives (32, 31, 791, 617, 108, 85), no empty `.align` |
| ae850bda, old stand-in | FAIL: xmss_verify 167/219 drifted, 166 at a wrong address, empty `.align` at [52] (0x204b40: witness /8, ELF /0); wots_leaf 141/588, 140 at a wrong address, [447] (0x2067f0) |
| ae850bda, leanVM recipe | FAIL: the same counts, 16 bytes lower (0x204b30, 0x2067e0) |

The ae850bda numbers rediscover I-2 (166/219 and 140/588 directives at a wrong address). The
extra one in "drifted" is the empty `.align` itself: its address is right and its size is wrong
(8 or 5 against 0).

**I-2 does not arise at 3a2085219b.** The kernel confirms this independently of the script and of
the witness. `ElfFn` places leanVM's program over the ELF's instructions with the same walk (`place`,
`Programs/Layout.lean`), and `xmssVerify_allPos` / `verify_allPos` (`decide +kernel`) say that
every instruction has at least one ELF byte (`headline_990_layout`).

**leanVM's witness script at 3a2085219b** now has a count check (sizes against `.instr`
directives, plus `instrSizesFit` in Lean). That check catches the I-2 pattern but not drift that
leaves the count unchanged. The draft patch
`issues/2-elf-witness-align-drift/drafts/elf-witness-addr-check-3a2085219b.patch` (45 added lines,
and a rebase onto ae850bda beside it) adds a per-directive check to `elf_witness.py`.
`drafts/repro-addr-check.sh LEANVM_REPO WORKDIR` reproduces everything below:

| run | unpatched | patched |
|---|---|---|
| 3a2085219b ELF | OK, exit 0 | OK, exit 0 |
| 3a2085219b asm with line 2457 `.p2align 4` duplicated (the copy emits 0 bytes; same ELF bytes) | `xmss_verify: 771 instruction sizes in the ELF, 772 instruction directives`, exit 1 | `xmss_verify: directive 23 '.p2align\t4' is at 0x2049f0/0 in the ELF, the witness has 0x2049f0/3`, exit 1 |
| ae850bda ELF (leanVM recipe), ae850bda script | OK, exit 0 (silent drift) | `directive 51 '.p2align\t4' is at 0x204b30/0 in the ELF, the witness has 0x204b30/8`, exit 1 |

The duplicated-`.p2align` input is synthetic. At 3a2085219b no real input triggers either check.
Nothing was posted. The draft comment is `issues/2-elf-witness-align-drift/drafts/leanvm-990-comment-addr-check.md`.

## 3. The vendored programs (second generation)

```
scripts/import-leanxmss.sh --commit 3a2085219b --ns NativeRustcX64At3a20 --infix NativeRustcX64At3a20.Infix --out vendor/leanxmss3a20
python3 -I scripts/import-leanxmss.py <ELF> vendor/leanxmss3a20 [LLVM_OBJDUMP] --gen 3a20
```

* The programs are generated by leanVM's own generator, `Ingest.filesForModule`, with
  `Arch.ns := "NativeRustcX64At3a20"` and `Arch.infixModule := "NativeRustcX64At3a20.Infix"`
  (leanVM's `formal/elf/Elf/Infix.lean`, copied verbatim to that path). Without the renames they
  would clash with leanVM's own modules in `compose/` (`doc/evidence/compose.md`; the ae850bda
  generation is renamed to `NativeRustcX64AtAe85` for the same reason). The namespace is a prefix
  only; the programs do not mention it.
* The cross-check elaborates leanVM's own `ingest_x64` wrappers at 3a2085219b in Lean v4.36.0 and
  compares `repr` of each `code` with the vendored text. They agree for 6 programs (`repr`
  digest `21a33ee785a5e86d`).
* Every input and output hash, and the exact command line, is in `vendor/leanxmss3a20/PROVENANCE`.
* Up-to-date checks, both generations (`--check` excludes the `LeanXmss*Elf` directories, which
  `import-leanxmss.py` writes):

  ```
  $ scripts/import-leanxmss.sh --check --commit 3a2085219b --ns NativeRustcX64At3a20 --infix NativeRustcX64At3a20.Infix --out vendor/leanxmss3a20 --work W
  cross-check: leanVM-elaborated and vendored programs agree (21a33ee785a5e86d, 6 programs)
  vendor/leanxmss3a20 programs up to date
  $ scripts/import-leanxmss.sh --check --ns NativeRustcX64AtAe85 --infix NativeRustcX64AtAe85.Infix --work W'
  cross-check: leanVM-elaborated and vendored programs agree (8a4cce950fc40eb4, 8 programs)
  vendor/leanxmss programs up to date
  ```

  Both exit 0. The ae850bda generation is unchanged, and `import-leanxmss.py` regenerates
  `vendor/leanxmss/LeanXmssElf` byte for byte.
* ELF facts: `vendor/leanxmss3a20/LeanXmss3a20Elf/Elf.lean` (sha256 `b16656f3…`, from the llvm-objdump JSON
  `8e5f39c9…`) holds each function's symbol, instructions and bytes, and the GOT slots.
  `Rodata.lean` holds `.rodata` (0x200190, 216 bytes, sha256 `ded706f0…`, the same bytes as the
  ae850bda ELF's, `rodata3a20_eq`).

## 4. Lean results (`KrakenRefinement/Programs3a20/`, `KrakenRefinement/Headline990.lean`)

All decisions are `decide +kernel`. No `native_decide`, `bv_decide`, `sorry`, `axiom` or
`implemented_by`.

| function | instructions | in `S_xmss` (classifier `xmssB`) | `MovMI32` | own host `Encodable` | offset in `verifyHost` |
|---|---|---|---|---|---|
| memcpy | 27 | 27 | 0 | yes | 7 |
| memset | 26 | 26 | 0 | yes | 40 |
| xmss_verify | 771 | 769 | 2 | yes | 74 |
| keccak_f | 615 | 615 | 0 | yes | 870 |
| Hasher::update | 103 | 103 | 0 | yes | 1488 |
| Hasher::finalize | 82 | 82 | 0 | yes | 1597 |
| total | 1624 | 1622 | 2 | | |

* `Census.lean` (`instrCount`, `xmssCount`, `movMI32Count`, `xmss3a20Count`, `batchCount`,
  `batch_disjoint`) holds the counts, and `*_progIn` decides `ProgIn`. `callees_unchanged`: the
  five callees are the same Kraken programs as at ae850bda. Only xmss_verify changed.
* **The new form.** The two instructions the classifier rejects are both
  `.regular .W64 .W32 (.mov (.mem ⟨some (.reg b), none, e⟩) (.imm c))` (`movl $imm32, disp(%rsp)`,
  opcode C7 /0). `MovMI32` covers this one form with the existing NarrowMem recipe:
  `Programs3a20/MovMI32/Model.lean` (the model's C7 dispatch with a 4-byte immediate) and
  `KrakenRefinement/Programs3a20/MovMI32/Sim.lean` (`instrSim_movMI32`, like `instrSim_movMI16` with `store32_all`).
  `S_xmss3a20 := S_xmss ∨ MovMI32` and `refinement_xmss3a20` are in `Programs3a20/Set.lean`. They
  are assembled from `instrSim_xmss`, `stepSim_of_instrSim` and `refinement_of_stepSim` and leave
  `Sim/` unchanged.
* **Encoder bytes = ELF bytes.** For each of the six own hosts (`ElfFn.host`) and for `verifyHost`
  (`SetImage`: xmss_verify with its five callees at their ELF addresses, the gaps between them as
  unmodelled bytes, the ELF's GOT), `<p>_check` / `verify_check` say that every instruction,
  placed at its ELF address with its ELF size, encodes (default hint) to exactly its ELF bytes and
  ends below 2^47. That is `Encodable`. `xmssVerify_check_corrupt` is a non-vacuity check: one ELF
  byte changed (the last immediate byte of a `MovMI32` instruction at 0x204e71: 0x0c to 0x0d) and the check fails.
* **Start states.** `Programs3a20/Start.lean`, `start_R`: on `verifyHost`, at each of the six
  entries, the state has an `R`-partner. The state has a stack with the return address 0x2014b0,
  the GOT words, zero argument buffers (xmss_verify: pk, msg, sig) and the ELF's `.rodata`.
* **Headline theorems** (`Headline990.lean`): `headline_990`, `headline_990_at`, `headline_990_verify`,
  `headline_990_<p>Host` (six), `headline_990_start` and `headline_990_layout`.
  `test/headline/Axioms.lean` audits each one with `#check_std_axioms`, which fails on any axiom
  outside `[propext, Classical.choice, Quot.sound]`. The census facts (`instrCount`, `xmssCount`,
  `movMI32Count`, `xmss3a20Count`, `noPopToRsp`, `batchCount`, `batch_disjoint`) and
  `movMI32B_sound` are pinned tighter with `#check_axioms_le … [propext]`, `callees_unchanged` and
  `fns_progIn` with `[propext, Quot.sound]`, `rodata3a20_eq` with `[]`. Checked to fail on `sorryAx` and on a
  `native_decide` auxiliary axiom.

Check:

```
timeout 3600 lake build KrakenRefinement && timeout 1800 lake env lean test/headline/Axioms.lean
```

Result (stage ELF, 2026-12-08): `Build completed successfully (775 jobs)`; later stages added
modules (787 jobs at the merge of stage COMPOSE). Every `headline_990*` line and every
`Programs3a20` line is `ok`. Exit 0.

## What stays trusted, and what is not shown

* That `scripts/leanvm-elf.sh` runs leanVM's recipe. It is the quoted lines with tool paths
  substituted, and clang is the Lean-bundled 23.1.1, not a separately installed LLVM.
* That leanVM's `xmss-check.sh` is invoked from leanVM's repository root, so that its
  `rustc --print sysroot` (run in the caller's directory) selects the default toolchain. From
  `formal/lean_sig_asm/rustc` it would select 1.99.1; that gave the same ELF here (section 1).
* llvm-objdump's instruction boundaries and bytes, and `import-leanxmss.py`'s transcription of
  them into `Elf.lean`. The GOT slot addresses and the `.rodata` bytes come from the ELF through
  the same script.
* The `MovMI32` simulation proof relies on the translated x86isa model as `Model/` does elsewhere
  (no new trust). Nothing was run against hardware in this stage. (Since 2026-12-08:
  `test/hw/movmi32/` runs 13 `MovMI32` vectors, among them the two xmss_verify instructions'
  displacements and immediates, on this CPU with the model and Kraken, and
  `test/hw/RunXmss3a20.lean` runs the first 9,000 steps of xmss_verify on `verifyHost` in
  lockstep and on the CPU; `doc/evidence/hw-model.md`, "The 3a2085219b generation".)
* Not shown (as of stage ELF; the first three were closed by later stages, as noted):
  * any run of any function: `Eventually step1C` stays a premise (issue I-1). Closed for
    `verifyHost`: stage LIFT's generic lift (`lift.md`), instantiated for `S_xmss3a20` by stage
    COMPOSE's `headline_990_step1`/`headline_990_ret` (`compose.md` §1), takes Kraken's plain
    `step1` premise, and stage COMPOSE's `memcpy_reached`, `memset_reached`, `keccakF_reached`
    and `verify_reached` are model runs to the return (`compose.md` §3);
  * leanVM's `Placed`/`verify_correct` statements are not linked to these hosts. Closed by stage
    COMPOSE: `<f>_placed` and `verify_refines` on `verifyHost` (`compose.md` §1);
  * the start states are synthetic, not leanVM's preconditions with a known result. Half closed by
    stage COMPOSE: the start states satisfy leanVM's preconditions (`verify_nonvacuous` and the
    callees' `*_nonvacuous`), but they are still synthetic (no loader, `_start` or process image),
    the verdict on the zero inputs is not computed, and update and finalize have none;
  * the draft patch was not run inside leanVM's full `xmss-check.sh`;
  * any attestation or signature on the leanVM commit was not checked.
