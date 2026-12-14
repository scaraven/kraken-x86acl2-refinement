# The eight leanXMSS programs in this repository (Stage C3-prep)

leanVM's eight leanXMSS x86-64 Kraken programs (PR #990 head `ae850bda`) and the facts of the
ELF this project linked from leanVM's assembly text with LLVM (not a leanVM-built binary) are now part of this repository's build, with no leanVM dependency at build time.
`KrakenRefinement/Programs/` proves `Encodable Enc.enc (fun _ => {})` at that ELF's layout for the
six programs issue I-2 does not affect (each in its own host, and all six in one host), proves
that I-2 makes it false for the other two, and gives the `ProgIn` scaffold that C3 completes with
the batch classifiers.

## 1. What is vendored, and how

### Programs: `vendor/leanxmss/NativeRustcX64AtAe85/`

(Since stage COMPOSE the generation is vendored under the prefix `NativeRustcX64AtAe85` instead of
leanVM's `NativeRustcX64`, and leanVM's `NativeRustcArm/Code/Infix.lean` is copied verbatim to
`vendor/leanxmss/NativeRustcX64AtAe85/Infix.lean`: `--ns NativeRustcX64AtAe85 --infix NativeRustcX64AtAe85.Infix`.
The generator's `Arch.ns` and `Arch.infixModule` are set accordingly. The text differs from the
earlier `NativeRustcX64` vendoring only in those two names, and the cross-check digest is
unchanged. The rename lets `compose/` build these modules in one workspace with leanVM's own
`lean_sig_asm`, which provides modules of the same names; see `doc/evidence/compose.md`. The
paragraphs below describe the generator as it was first run, with leanVM's names.)

leanVM does not commit the program text. Its wrapper modules (`ingest_x64 "NativeRustcX64"
"<path>"`) run `Ingest.elaborateModule` while they elaborate. That function parses
`formal/lean_sig_asm/rustc/asm/signatures-x86_64.s`, generates Lean source text with
`Ingest.filesForModule`, and elaborates that text. `scripts/import-leanxmss.sh` calls the same
`Ingest.filesForModule` with the same arguments: arch `x64` with `ns := "NativeRustcX64"` and
`labels := true`, inputs `xmss` and `sphincs` both set to the x86-64 assembly, and no name table.
The call runs outside elaboration, from leanVM's own `RustcIngest` built against this repo's
Kraken (`6930e39c`), and the script writes the generated text to files.

One argument differs. `elaborateModule` passes the environment of the wrapper module
(`← getEnv`). The script passes a fresh environment that imports only `Kraken.X64.Syntax`, as
leanVM's own `RustcIngest/Generate.lean` does. The generator reads the environment in one place
only, `hasImplicit` (`Core.lean:249`). There it looks up the type of a constant that `toExpr`
produced for a Kraken syntax value, to decide whether to print `@`. Those constants are defined in
`Kraken.X64.Syntax` or in what it imports, and a constant's type does not depend on which
environment holds it, so the text should be the same. This is an argument, not a check. What is
checked is weaker in one respect: `--check` compares a fresh run of the script (same reduced
environment) with the vendored text, and the cross-check below compares the elaborated `code` of
the eight programs (their `repr`), not source text. So the checked claims are (i) the vendored
text is what the generator produces with the reduced environment, and (ii) it elaborates to the
same eight programs as leanVM's wrappers. The 21 vendored modules are the eight function modules,
their `Names` modules, and the `Part<i>` modules of keccak_f and wots_leaf. `Infix.lean` is
copied verbatim because the generated modules import it.

```sh
scripts/import-leanxmss.sh                 # rewrite vendor/leanxmss/{NativeRustcX64AtAe85,PROVENANCE}
scripts/import-leanxmss.sh --check         # regenerate in a temp dir and diff (exit 1 on drift)
scripts/import-leanxmss.sh --formal DIR    # from a plain copy of formal/ (commit unverified)
```

The defaults are `--ns NativeRustcX64AtAe85 --infix NativeRustcX64AtAe85.Infix` (the module
prefix and infix module of the vendored text; leanVM's own prefix is `NativeRustcX64`, which
leanVM's lean_sig_asm package provides in the compose/ workspace). The script refuses to write
into an `--out` holding a top-level directory it does not generate.

By default the sources come from `git archive ae850bda` of the checkout named by the environment
variable `LEANVM` (else `/home/devops/leanEthereum/leanVM`, or `--repo DIR`), which leaves the
checkout untouched. The script also runs a cross-check. It builds leanVM's own
wrapper modules (elaborated as leanVM elaborates them) in one Lake project and the generated text
in another. In each project it prints `repr` of the eight `code` lists, then compares the two
outputs with `cmp`. Measured output (also with `--formal` on the `src990` copy):

```
cross-check: leanVM-elaborated and vendored programs agree (121888148c190011, 8 programs)
vendor/leanxmss programs up to date
```

`vendor/leanxmss/PROVENANCE` records the full commit `ae850bda6fcb8fbab2f950dad2c27e4abbebdd6a`,
the sha256 of every input (the assembly is `4cd020e3…`, the same as `test/encoder-vs-elf`), the
sha256 of every output, the generator call, the Kraken commit and the Lean version.

Directive counts: memcpy 32, memset 31, xmss_verify 219, keccak_f 617, Hasher::update 108,
Hasher::finalize 85, LayerSignature::read 185, wots_leaf 588. These equal
`test/encoder-vs-elf/results/llvm.txt`.

Elaboration cost: the 23 vendored modules take 12.0 CPU-s in total (each module separately with
`/usr/bin/time lake env lean`, imports included). The largest are `vendor/leanxmss/LeanXmssElf/Llvm.lean` at
3.7 s, `WotsLeaf.lean` at 1.7 s and `XmssVerify.lean` at 1.0 s. The generated modules include
leanVM's own `b<k>_in_code`/`*_at` lemmas, all proved by `decide +kernel`.

Lake: one new library `LeanXmss` (`srcDir = "vendor/leanxmss"`, globs
`NativeRustcArm.Code.Infix`, `NativeRustcX64.Code.+`, `LeanXmssElf.+` when this stage landed; since
the compose stage `NativeRustcX64AtAe85.+`, `LeanXmssElf.+`). It is not a default
target, and `KrakenRefinement.Programs` imports it. This was the only lakefile change of this stage. It is
needed because Lake resolves an import only to a module of a declared library.

### ELF facts: `vendor/leanxmss/LeanXmssElf/Llvm.lean`

`scripts/import-leanxmss.py ELF vendor/leanxmss` runs `test/encoder-vs-elf/elf_insns.py`
(llvm-objdump instruction boundaries) on `xmss_llvm` and writes, for each of the eight functions,
its start address and every instruction's (address, bytes). It also writes the value of every
`.text` function symbol and of the Keccak round-constant label `.Lanon.d9de…5` (`0x2001c8`), and
the GOT slots (`memcpy` `0x207b50`, `memset` `0x207b58`). `LeanXmssElf/PROVENANCE` records the
ELF sha256 `7c2029d7…` (the ELF of `doc/evidence/encoder.md`), the JSON sha256 `94b017bd…` (the
census input), the llvm-objdump version and the output sha256. Rerunning the script on
`i2-branches/run990/xmss_llvm` reproduces the file exactly (`diff -r`). The script decides no
layout: the layout is computed in Lean, inside the kernel (section 2).

Stage E1 extended the script: it also writes `vendor/leanxmss/LeanXmssElf/Rodata.lean`, the 216 bytes of the
ELF's `.rodata` section at `0x2001c8`, read from the ELF's section headers in Python (not through
llvm-objdump), and adds to `PROVENANCE` the sha256 of those bytes (`ded706f0…`) and of
`Rodata.lean`. Rerunning it on the same ELF (sha256 `7c2029d7…`, checked) left `Llvm.lean`
byte-identical. `KrakenRefinement/Programs/Rodata.lean` checks the first 192 bytes against the
FIPS 202 round constants, and `Programs/Start.lean` puts the section into the start memory
(`doc/evidence/start.md`).

`xmss_llvm` is an ELF this project linked from leanVM's assembly text (rustc `global_asm!`, LLVM
23.1.1 MC, `rust-lld --no-relax`, this project's `_start` stub; `encoder.md`), not a binary
leanVM builds. Every address in the theorems is that link's layout.

## 2. The layouts (`KrakenRefinement/Programs/Layout.lean`, `Defs.lean`)

An `ElfFn` pairs a vendored program with its function's ELF facts. The eight are `memcpyFn` …
`wotsLeafFn` in `Defs.lean`.

* `place` walks the program over the ELF instructions in the same way as
  `test/encoder-vs-elf/Check.lean`. A label takes 0 bytes. `.nopalign a _` takes the ELF
  instructions that fill exactly `(-addr) mod a` bytes. Any other instruction takes the next ELF
  instruction, which must start at the current address. Every ELF instruction must be used. The
  walk gives the ELF bytes of every directive.
* The host program `ElfFn.prog` is the program with every other symbol at its ELF address. A
  `Host` has a single program and derives its `Labels` from that program's label directives. A
  label outside the function, such as a call to keccak_f, a call to a panic stub, or the
  round-constant table, would otherwise resolve to `-1`. The host program is therefore built in
  this order: the symbols below the function (`.label`s separated by `gap n` directives); a gap;
  the program, unchanged; the symbols above it. `gap n` is an `n`-byte `.byteArray` of zeros. Its
  bytes are not the ELF's, and it is never an instruction, so neither `Encodable` nor `codeBytes`
  looks at it. The host program starts at `0x2001c8`, the round-constant table, for all eight
  programs.
* **What a single-function host does not cover.** Kraken's step at address `a` interprets the
  directives that start at `a` (`Executable.directivesAtAddress`), its `Directive.interp` of a
  nonempty `.byteArray` is `.unimplemented`, and `Effects.All post (.unimplemented _)` is `False`
  (Kraken `X64/Semantics.lean:1044-1063`, `Layout.lean:79`, `X64/OmniSemantics.lean:13`; read
  from the source, not a theorem here). So `step1` (hence `step1C`) is `False` at an outside
  label followed by a nonempty gap: Kraken has no step there. In every host, every outside label
  is followed by a nonempty gap except wots_leaf's, which is the last directive of every host
  but wots_leaf's own (`#eval`, `c3prep/r1/L.lean`). There the step interprets the label alone
  and returns the same state, so a run that reaches it stays there. None of the six programs
  calls wots_leaf. Under `<p>Host`, a call to another function lands on such a label, and an
  `Eventually step1C post` proof can only pass through paths that never reach it. memcpy, memset
  and keccak_f contain no call, so their hosts are closed. Hasher::update (`call keccak_f`,
  `call *%rbp`, `call slice_index_fail`), Hasher::finalize (`call *memcpy@GOTPCREL(%rip)`,
  `call *memset@GOTPCREL(%rip)`, `call keccak_f`, `call panic_fmt`, `call slice_index_fail`) and
  LayerSignature::read (`call *memcpy@GOTPCREL(%rip)`, `call *%rbx`, `call unwrap_failed`) are
  not (the `callq` lines of the assembly, by function). Under their own host, a headline covers an
  execution only up to its first call.
* **The six-body host** (`Programs/Six.lean`): `sixImage` puts the bodies of all six
  `Encodable` functions at their ELF addresses in one host program. Segments (`Seg`: a symbol, or
  a body walked over its ELF instructions by `place`) are sorted by address and laid out with gaps
  between them (`Seg.build`); every other symbol (xmss_verify, wots_leaf, the panic stubs, the
  round-constant table) is a label over a gap. It starts at `0x2001c8` and has 1084 directives.
  Kraken resolves a label to its first definition, so one host for six bodies needs every label
  defined once; `six_labels_nodup` proves it (33 labels).
  In it, update's and finalize's direct `call keccak_f` lands on keccak_f's body. A call through
  the GOT (`*memcpy@GOTPCREL`) jumps to the address stored in the GOT slot, which is data memory
  (C3's start relation must put memcpy's and memset's addresses there); an indirect call through a
  register (`*%rbp`, `*%rbx`) depends on the register. Calls to panic stubs, xmss_verify and
  wots_leaf still land on gaps. xmss_verify and wots_leaf are left out because with either one in
  the host program at its ELF address, `Encodable` is false (I-2, section 4).
* `ElfFn.layout`: start `0x2001c8`, and each instruction's size is its ELF byte count. Kraken's
  `instrSize` must be positive, so a directive with 0 ELF bytes gets size 1. That happens only at
  the I-2 directives, and then the layout is not the ELF's (`allPos = false`).
* `ElfFn.host`: the `Host` with the program and layout above and `gotSlot` = the ELF GOT slots
  (0 for other labels). `addr_determines_offset` follows from `NoWrap` (the host program ends
  below `2^64`) and `Exec.addrDeterminesOffset_of_lt`.
* `Image.host_labels`: the host's `Labels` are `labelAddr` over the laid-out program (structural
  recursion; Kraken's `withAddresses` is well-founded and does not reduce well in the kernel).

| program | ELF start | code bytes (= ELF symbol size) | instr. | ELF insns | host directives | `allPos` |
|---|---|---|---|---|---|---|
| memcpy | `0x2015e0` | 82 | 27 | 27 | 63 | true |
| memset | `0x201640` | 94 | 26 | 27 | 62 | true |
| xmss_verify | `0x204a60` | 911 | 214 | 213 | 250 | **false** (I-2) |
| keccak_f | `0x204e30` | 2332 | 615 | 615 | 648 | true |
| Hasher::update | `0x205750` | 467 | 103 | 103 | 139 | true |
| Hasher::finalize | `0x205930` | 451 | 82 | 82 | 116 | true |
| LayerSignature::read | `0x205b00` | 930 | 182 | 182 | 216 | true |
| wots_leaf | `0x205eb0` | 3227 | 570 | 570 | 619 | **false** (I-2) |

(Instruction and ELF-instruction counts differ where an `.align` pads with two NOPs, or with
none at the I-2 directives.)

## 3. `Encodable` results (`Programs/Enc*.lean`, `Programs/Six.lean`)

The checker `checkFrom` makes one pass over the laid-out host program. For every instruction it
requires that `Enc.encode L addr size {} i` equals the instruction's ELF bytes and that the last
byte lies below `2^47`. Here `L` is the host's labels, `addr` the layout address and `size` the
layout size. Soundness (`checkFrom_sound`, `encode_of_check`, `encodable_of_check`) gives
`Encodable Enc.enc (fun _ => {})`: every instruction encodes to exactly its layout size, and
`CodeFits` holds by `canonical_of_lt`. The checker also gives the stronger
`Image.encode_eq_bytes`: every instruction encodes to exactly its ELF bytes. The checker and its
soundness are stated for an `Image` (start address, host program, ELF bytes per directive, GOT
slots); `ElfFn` and `SetImage` each build one. Per program, each by `decide +kernel`, with no
`native_decide`:

* `<p>_noWrap`, `<p>_allPos`: every instruction has ELF bytes, so the layout sizes are the ELF
  sizes;
* `<p>_entry`: the entry label is at the ELF symbol address. Together with `place` (contiguous
  from the start), this puts every directive at its ELF address. That last step is an argument,
  not a theorem; `Image.host_addrOf` gives the address of directive `k` of a host in closed form,
  and section 4 uses it at one directive;
* `<p>_code_infix : <p>Fn.code.IsInfixAt <p>Fn.prog off`: leanVM's program sits in the host
  program at offset 7, 9, 23, 25, 27, 29 (memcpy, memset, keccak_f, update, finalize,
  layer_read). This also shows that `<p>Fn.prog` is not the empty fallback of `ElfFn.prog`;
* `<p>_check`, then `<p>_encodable : @Encodable <p>Host Enc.enc (fun _ => {})`;
* `<p>_codeConsistent : ∀ hints, @CodeConsistent <p>Host Enc.enc hints`, from the generic
  `codeConsistent_of_noWrap` (no wrap and no directive with more code bytes than its size). This
  is the layout premise `RTotalStatement` needs.

The six-body host (section 2), in `Programs/Six.lean`, by the same checker:

* `six_noWrap`, `six_allPos`, `six_check`, then
  `six_encodable : @Encodable sixHost Enc.enc (fun _ => {})` and
  `six_codeConsistent : ∀ hints, @CodeConsistent sixHost Enc.enc hints`;
* `six_<p>_infix`: the six bodies sit in `sixImage.prog` at offsets 7, 40, 84, 702, 811, 897;
  `six_entry`: each entry label is at its ELF address;
* `six_labels_nodup`: no label is defined twice in `sixImage.prog`;
* `six_progIn : (∀ f ∈ sixSet.fns, ProgIn S f.code) → ProgIn S sixImage.prog` (the host program
  adds no instruction: `Seg.build_instr`, `SetImage.instr_mem`).

Negative control: `memcpy_check_corrupt` changes one ELF byte (`48 89 f8` to `48 89 f9`), and
the check is then `false`.

Cost, measured with `/usr/bin/time -f %U lake env lean <file>`. Each figure is a single run on a
shared 48-core host where other builds run, so it depends on the load. Column A was measured at
pass 1 (import baseline 0.37 s, a file importing only `Programs.Defs`), column B in fix round 1
with the load average between 32 and 43 (`c3prep/r1/times.txt`). The reviewer measured 9.42 s,
15.29 s and 17.85 s for `EncKeccakF`, `I2` and `Forms` on the loaded host during review.

| file | CPU-s (A) | CPU-s (B) | peak RSS (B) | content |
|---|---|---|---|---|
| `EncMemcpy` | 1.97 | 3.58 | 1.9 GB | memcpy (with the negative control) |
| `EncMemset` | 1.85 | 3.43 | 1.9 GB | memset |
| `EncKeccakF` | 5.68 | 11.48 | 2.4 GB | keccak_f, 615 instructions, in one piece (no split needed) |
| `EncUpdate` | 3.47 | 6.67 | 2.1 GB | Hasher::update |
| `EncFinalize` | 3.62 | 6.47 | 2.1 GB | Hasher::finalize |
| `EncLayerRead` | 4.15 | 7.71 | 2.2 GB | LayerSignature::read |
| `I2` | 9.58 | 24.58 | 2.7 GB | section 4, including the two "dropped" checks (B: also the two witnesses) |
| `Six` | | 24.83 | 3.0 GB | the six-body host, 1084 directives |
| `Forms` | 10.75 | 17.96 | 3.2 GB | section 5 (its import of `Sim.Lib.ClassifySound` is heavier) |
| `Layout` | 1.18 | 2.44 | 1.8 GB | generic definitions and soundness proofs |

A first version evaluated `Layout.apply` (`List.mapIdx`, which builds its result with `Array`
pushes) and looked sizes up with `List.getD`. keccak_f then took 23 s and 7.7 GB. The checker now
walks `Image.sized`, which is structural, and `apply_program` proves it equal to
`Layout.apply`.

`#print axioms` for every theorem named in this document (109 theorems, script `c3prep/r1/Ax.lean`,
output `c3prep/r1/axioms.out`): `[propext, Classical.choice, Quot.sound]` or a subset.

## 4. Issue I-2, stated precisely (`Programs/I2.lean`)

xmss_verify's directive 52 and wots_leaf's directive 447 are each `.nopalign 16` with no fill
byte (`xmssVerify_code_52`, `wotsLeaf_code_447`). The ELF walk puts them at `0x204b40` and
`0x2067f0`, which are multiples of 16, and gives them no bytes (`xmssVerify_empty`,
`wotsLeaf_empty`). Consequences, all proved:

1. No `Layout` gives every instruction of either program its ELF size (`xmssVerify_noLayout`,
   `wotsLeaf_noLayout`), because `instrSize_pos` requires every size to be at least 1.
2. `not_encodable_of_align`: under **any** `Host`, if the program has an alignment directive
   (any fill byte) at an address that is a multiple of its alignment, then
   `¬ Encodable Enc.enc hints` for **every** `hints`. The encoder returns either `none` or the
   empty list, and the empty list's length 0 is never the layout size.
3. `xmssVerify_not_encodable`: any `Host` whose program contains xmss_verify's code (at any
   offset `off`, `IsInfixAt`) and puts directive `off + 52` at `0x204b40` is not `Encodable`, for
   any hints. `wotsLeaf_not_encodable` is the same with directive 447 at `0x2067f0`.
4. The hypotheses of item 3 are satisfiable: `xmssVerify_host_not_encodable` and
   `wotsLeaf_host_not_encodable` apply item 3 to `xmssVerifyFn.host`/`wotsLeafFn.host`
   (`*_noWrap`; `*_code_infix`, offsets 13 and 31; the directive's address from
   `Image.host_addrOf`, `0x204b40`/`0x2067f0`). This host is the size-1 layout of
   `ElfFn.layout`, **not the ELF's layout**: the empty directive gets 1 byte, so everything after
   it is one byte off the ELF.

So for these two programs, at their ELF layout or at any host that places the empty directive at
an address that is a multiple of 16, the `Encodable` premise of `RefinementFor Enc.enc S` and
`StepSimFor Enc.enc S` is false for every `hints`. Both statements still apply to such a host,
but they give nothing there. A host could avoid this only by moving the directive off a multiple
of 16, which shifts all the code after it away from the ELF, or by changing the program. This does not affect `ProgIn` (section 5).
Resolving I-2 is decision D-B (DESIGN §8), not this stage.

Only to show that I-2 is the whole obstacle: `xmssVerifyDroppedFn` and `wotsLeafDroppedFn` are
the programs with the empty directive removed (`List.eraseIdx`). **They are not leanVM's
programs.** At the ELF layout they encode to exactly the ELF bytes: `*_allPos`, `*_check`,
`xmssVerifyDropped_encodable`, `wotsLeafDropped_encodable`. No `Encodable` "size 1" variant
exists: with size 1, the directive still sits at an address that is a multiple of 16 and still
encodes to 0 bytes, so that host is not `Encodable` (item 4).

## 5. `ProgIn` scaffold and what is still waiting (`Programs/Forms.lean`)

* `nowB := pilotB || lib7B`, sound for `S_pilot ∨ S_lib7` (`nowB_sound`).
* `progIn_of_cover`: given any classifier `b` sound for a set `S`, `allInstrs (fun i => nowB i
  || b i) p = true` implies `ProgIn (S_pilot ∨ S_lib7 ∨ S) p`. C3 takes `b` to be the
  disjunction of the batch classifiers and decides the premise per program with
  `decide +kernel`.
* `instrCount` = `[27, 26, 214, 615, 103, 82, 182, 570]`; `nowCount` (accepted today) =
  `[12, 12, 103, 413, 67, 47, 147, 316]`, as in `test/census/DecideCost.lean` `lib7_count`;
  `noPopToRsp`: no instruction is a `pop` into `rsp`.

**Report only.** `waitB1` … `waitB6` are NOT the batches' classifiers and are proved sound against
nothing. They transcribe the predicate shapes of the batch tables in `stageC-plan.md` §2. They
count what each batch still has to cover (`waitCount`, kernel-checked; rows B1..B6, columns in
the order memcpy, memset, xmss_verify, keccak_f, update, finalize, layer_read, wots_leaf):

| batch | mc | ms | xv | kf | up | fi | lr | wl | total | plan |
|---|---|---|---|---|---|---|---|---|---|---|
| B1 AluReg | 7 | 6 | 44 | 65 | 9 | 7 | 6 | 69 | 213 | 213 |
| B2 AluImm | 3 | 3 | 16 | 111 | 2 | 3 | 14 | 38 | 190 | 190 |
| B3 MemAlu | 0 | 0 | 31 | 25 | 20 | 20 | 11 | 95 | 202 | 202 |
| B4 NarrowMem | 2 | 2 | 12 | 0 | 1 | 2 | 0 | 27 | 46 | 46 |
| B5 Control | 1 | 1 | 6 | 0 | 3 | 3 | 3 | 18 | 35 | 35 |
| B6 NopAlign | 2 | 2 | 2 | 1 | 1 | 0 | 1 | 7 | 16 | 16 |

`waiting_covered` (kernel-checked) shows three things: every instruction of the eight programs
is accepted by `nowB` or by a batch table; no instruction is accepted by two batch tables; and no
batch table accepts an instruction that `nowB` accepts. The totals reproduce the plan's coverage
table. By mnemonic (`lake env lean scripts/leanxmss-report.lean`, a script outside the
library build):

* B1 (213): `movq` r,r 171, `movl` 13, `testq` 8, `cmove`/`cmovb` 6+3, `imulq` 5, `orl` 3,
  `testl` 2, `addl` 2.
* B2 (190): `rolq` 58, `notq` 50, `addq` 26, `shrq` 20, `subq` 6, `incq` 6, `testb` 4, `shrl` 4,
  `shlq` 3, `andq` 2, `shll` 2, `shrd` 2, `andb` 2, `orl`/`cmpl`/`cmpq` (rax)/`shlb`/`incb` 1 each.
* B3 (202): `xorq` with memory 129, `lea` r64 73.
* B4 (46): `movb` 16, `movq` m,imm 11, `movw` 6, `xorb` 4, `lea` r32 3, `movzbl` 2, `cmpb` 2,
  `movzx` 1, `movzwl` 1.
* B5 (35): `call` (register or GOT) 23, `jmp` 12.
* B6 (16): `.align 16`.

## 6. What C3 must add

1. Import the batches (`Sim/Forms/<B>.lean`, `Classify.lean`, `Sound.lean`), define `S_xmss` and
   `instrSim_xmss` (plan §3). Then `xmssB := nowB || aluRegB || … || nopAlignB`, take
   `progIn_of_cover` with `b := aluRegB || …` (soundness by cases from the batches' `_sound`
   lemmas), and prove `allInstrs (fun i => nowB i || b i) <p>Fn.code = true` by `decide +kernel`
   for the eight programs. Replace the report-only `waitB*` with the batches' classifiers, or
   delete them.
2. `ProgIn S Host.prog` concerns the host program, not only `code`. The host program's other
   directives are labels and gaps (no instructions), so `ProgIn` of the host program follows from
   `ProgIn` of `code`: `ElfFn.progIn_prog : ProgIn S f.code → ProgIn S f.prog`, for every `S`
   (`Programs/ProgInHost.lean`, standard axioms), and `six_progIn` for the six-body host.
3. State the headline for the six programs with hints `fun _ => {}` and either host. With
   `sixHost` (`six_encodable`), update's and finalize's direct calls to keccak_f land on code.
   With a single-function host (`<p>Host`, `<p>_encodable`), the headline covers update, finalize
   and layer_read only up to their first call, because Kraken has no step at a gap (section 2);
   memcpy, memset and keccak_f make no call, so for them the two hosts give the same coverage.
   In both, calls to panic stubs, xmss_verify and wots_leaf land on gaps, and calls through the
   GOT or a register go where the data says. For xmss_verify and wots_leaf, state the I-2
   consequence (section 4) rather than a theorem that needs `Encodable`.
4. Still open, and not provable here: `CodeDisjoint` and `R` depend on the data memory of the
   start state. The GOT slots (`0x207b50`, `0x207b58`) must lie in Kraken's data memory and in
   `MemAgree` for `call [rip+GOT]`/`mov r, [rip+GOT]` (plan §4, B5). The start relation's
   `UserMode64` and memory agreement are C3's.
