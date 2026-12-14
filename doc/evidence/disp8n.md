# EVEX compressed displacement (`disp8*N`) for the proved EVEX memory cells

Before this change, the encoder gave the 21 proved EVEX memory forms a 32-bit displacement after
every base register. The manual decoder (`decodeEvexMem`, `decodeEvexMemI`) rejected
ModRM.mod = 01. So the encoder's default bytes differed from those of GNU `as` and LLVM MC
whenever an assembler would choose the compressed displacement. This change closes that gap at
address size 64.

The 21 forms are `vmovdqu32`/`vmovdqa32` load and store, and `vprord`, `vpsrld` (immediate) and
`vpternlogd` with a memory source, each at 128, 256 and 512 bits. They are 12 moves and 9
arithmetic forms. The other 10 cells of the P3 stage are legacy SSE or VEX forms, whose 8-bit
displacement is not scaled and was already supported.

## The rule

SDM Vol. 2A §2.7.5 defines the compressed displacement. With ModRM.mod = 01, the displacement
byte `c` of an EVEX instruction means `N·c`. N comes from the tuple type of each instruction
page:

- Full Mem for `vmovdqu32` and `vmovdqa32`;
- Full, with EVEX.b = 0, for `vprord`, `vpsrld` (immediate form) and `vpternlogd`.

For both, N is the vector length in bytes: 16, 32 or 64. The model's `x86_effective_addr` adds the
byte sign-extended but unscaled, as for legacy instructions.

## What changed

**Encoder** (`KrakenRefinement/Encoder/Vex.lean`).

- `disp8N N aw e` gives 256 candidates, one for each byte `c` from -128 to 127. Each checks
  `dispVal aw v = N·c` and emits `c`.
- `dispCandsN` orders the candidates by the hint's `disp`:
  - `.auto` (the default hint, hint 0): first no displacement, when the value is 0 and the base is
    not `rbp`/`r13`; then `disp8*N`; then `disp32`. This is the order GNU `as` and LLVM MC use.
  - `.short` (`{disp8}`): `disp8*N`, then `disp32`. GNU `as` and LLVM MC also fall back to a
    32-bit displacement under `{disp8}` when the value is not `N·c` for a byte `c`.
  - `.long` (`{disp32}`): `disp32` only. These are the old bytes.

  The theorems quantify over every hint assignment (`hints : Nat → E.Hint` in `Encodable` and
  `RefinementForM`), and the proofs cover every candidate of every `Choice` (`ff_shapeN`). With
  the fallback, an operand that encoded under some `disp` choice before the change still encodes
  under it, so no (program, hints) pair leaves `Encodable`.
- `memModN` is `memMod` with these candidates. A `rip`-relative or base-less operand still gets a
  32-bit displacement (`memModN_eq_long`).
- The five EVEX memory-form encoders now call `memModN w.bytes aw h.1.disp`.

**Decoder** (`KrakenRefinement/Manual/DecodeMem.lean`). The two EVEX guards accept ModRM.mod 00,
01 and 10.

**Manual semantics** (`KrakenRefinement/Manual/ExecMem.lean`). The seven EVEX arms first call
`evexEA pc m ea`. When mod = 01, `evexEA` re-reads the displacement byte at `pc + M` with the
model's `rme08` and adds `(4·KL - 1)·sext(byte)` to the model's effective address. For any other
mod it returns the address unchanged. The legacy and VEX arms are untouched.

**Proofs.**

- `KrakenRefinement/Manual/Sim/Disp8N.lean` (new) holds:
  - the encoder lemmas `memModN_bd`/`_bi`/`_eq_long`, `mem_disp8N` and `ff_shapeN`;
  - the operand predicate `NShape`;
  - `krAddrAny_disp8N`: Kraken's address with displacement `N·c` equals the address with `c` plus
    `(N - 1)·sext(c)`;
  - `nshape_split`, `evexEA_run_ne`, `evexEA_run_one` and `evexEA_disp8N`.
- `enc_evexMemN` and `enc_evexMemNI` describe the encoder output.
- `evexMem_intercept` and `evexMemI_intercept` now take `NShape` and `N = 4·KL`, and return the
  model's unscaled address together with the `evexEA` run.
- `encX_evexLoad`/`Store`/`Arith`, `execMemM_run_evex*` and the 21 cells were updated.
- The headline statements are unchanged, checked by text below.

**Witnesses.**

- `WitnessEvexMem` and `WitnessEvexMemI` use the new default bytes, which are the ModRM.mod = 00
  bytes of GNU `as` and LLVM MC.
- `KrakenRefinement/Manual/WitnessDisp8N.lean` (new) has a program whose three EVEX instructions
  all have ModRM.mod = 01 (`d8_mod01`):
  - `vmovdqu32 xmm17, [rsi-16]`, displacement byte `ff`;
  - `vprord xmm3, [rdi+16], 8`, byte `01`;
  - `vmovdqa32 [rdi+16], xmm3`, byte `01`.

  `headline_extM_d8_witness` applies `headline_extM` to Kraken's run of it.

## Evidence

All commands are run from the repository root on this CPU, AMD EPYC 9254 (Zen 4).

**Build and axioms.**

- `timeout 7200 lake build`: `Build completed successfully (2159 jobs)`.
- `timeout 1800 lake env lean test/headline/Axioms.lean`: exit 0. It prints 2945 lines: 2933
  `…: ok [axioms]` lines from `#check_std_axioms` and 12 `'X' depends on axioms: [...]` lines from
  `#print axioms`. Every one lists `[propext, Classical.choice, Quot.sound]` or a subset.
- The file now has a `disp8*N` block of 49 `#check_std_axioms` lines, one per new or changed
  theorem and the witness theorems. It also has a `ConcreteD8N` section that instantiates the
  witness at a concrete `SailChoice`.

**Headline statements are textually identical** to base 36d7519. Each declaration's text, from its
first line to its first `:=`, was hashed with `sha256sum` before and after:

| declaration | sha256 |
|---|---|
| `RefinementFor` (`Statement/Main.lean`) | `e33d777e…` |
| `RefinementForM` (`Manual/Statement.lean`) | `d0188359…` |
| `headline_extM` (`HeadlineExtM.lean`) | `d08be7e0…` |

`git diff --quiet 36d7519 -- KrakenRefinement/Manual/Statement.lean KrakenRefinement/Statement/
KrakenRefinement/HeadlineExtM.lean KrakenRefinement/Manual/SetD.lean` reports no difference.

What does change is the meaning of `Enc.encX` (its default bytes) and of `xstepM` (it now handles
EVEX mod = 01). That is the purpose of the change.

**G-enc** (`test/genc/disp8n/RowsN.lean`, run with
`python3 -I test/genc/r4-P3/check.py WORK $PWD/test/genc/disp8n/RowsN.lean`; output in
`test/genc/disp8n/checkN.out`):

- There are 1218 rows, and all agree with both GNU `as` and LLVM MC
  (`gnu {'agree': 1218}`, `llvm {'agree': 1218}`).
- They cover the 21 forms under the default hint. The operands are:
  - multiples of N inside and just outside the 8-bit range;
  - values that are not multiples of N;
  - 0 after `rbp`, `r13`, `rsp` and `r12`;
  - index forms, `rip`-relative operands and operands without a base.
- There are also `{disp8}` rows (231): on multiples of N in the 8-bit range (mod = 01), including
  0 after `r9` (`{disp8} vmovdqu32 (%r9), %zmm26` gives `62 41 7e 48 6f 51 00`, mod = 01 with byte
  00, from all three, where the default hint gives mod = 00), and on
  `N + 4`, `N/2`, 1, `128·N` and `-129·N`, where both assemblers and the encoder fall back to a
  32-bit displacement (for example `{disp8} vmovdqu32 20(%r9), %xmm26` gives
  `62 41 7e 08 6f 91 14 00 00 00` from all three). And `{disp32}` rows that keep the old bytes.
- Per vector length, the rows at address size 64 split by ModRM.mod as 56 (mod 00), 189 (mod 01)
  and 133 (mod 10; 98 default and `{disp32}` rows plus 35 `{disp8}` fallback rows). Counted from
  the `enc` bytes of `checkN.out` (EVEX rows without `67`, by L'L and ModRM.mod).
- 84 more rows use the 21 forms at address size 32 (`67`) under the default hint, on four
  operands. These rows are encoder evidence only: the cells at that address size are not proved.
- The earlier row sets give the same output as before. This covers `test/genc/r4-P3`
  `check.out`, `checkE.out` and `checkI.out`, and `test/genc/u2/check.out`; see
  `doc/evidence/disp8n/reruns.txt`. `RowsE`/`RowsI` use `{disp32}`, and their docstrings now say
  so.

**Independent reference decoder** (`test/disp8n/refdec.py`).

- It is written from the SDM and the intercepted set in the `DecodeMem` docstring, not from the
  Lean code.
- It is compared with `decodeMemM` through `test/disp8n/DumpDec.lean`, which prints every
  `MemDec` field. Both sides also print N, but each computes it from the vector length (DumpDec
  as `4·KL`, refdec as `VL/8`), so that column repeats the `KL` comparison. It does not check the
  factor `evexEA` applies; the hardware vectors and the proofs do.
- The inputs are random and mutated byte strings, biased toward EVEX.
- Run: `python3 -I test/disp8n/refdec.py WORK 200000 7`.
- Result: 0 disagreements. 8058 strings are EVEX forms, 3685 of them with mod = 01 across all
  three vector lengths. The mod = 01 bytes include -128 (18 times), 127 (13), negative (1600),
  positive (1544) and 0 (12). Output is in `test/disp8n/out/refdec-200000-seed7.out`.
- Negative control: `REFDEC_REJECT_MOD1=1 python3 -I test/disp8n/refdec.py WORK 5000 3` makes
  the reference reject EVEX mod = 01, as the base decoder did. It gives 89 disagreements on 5000
  strings and exits 1 (`test/disp8n/out/refdec-neg-5000-seed3.out`).

**Hardware vectors** (`test/hw/disp8n/run_d8n.sh WORK`; output in `test/hw/disp8n/run_d8n.out`).
They follow `test/hw/r4-P3`: the same start state, the `p3_hw.c` runner and `check_p3.py`. There
are 21,000 cases, 1000 per form.

- `unexpected: 0`. The outcome triples (CPU/Kraken/manual) are:
  - `ok/ok/ok` for 18,900 cases;
  - `fault/fault/fault` for 1800;
  - `fault/fault/MANUAL-RUNS` for 300 `end` store probes, as in P3: the model's app view has no
    page faults.
- Every `in` case has `model-fails`: the model alone does not run these instructions.
- Coverage (`test/hw/disp8n/coverage.py`). The gate counts the byte kinds within class `in`
  (whose CPU/Kraken/manual triple is compared) and fails if any form and vector length lacks one;
  none does:
  - 16,782 cases have ModRM.mod = 01, 14,690 of them in class `in`;
  - over all classes, 14,671 have a nonzero byte and 7390 a negative one; byte -128 occurs 2122
    times and 127 occurs 2128 times;
  - in class `in`: 12,581 nonzero, 6295 negative, 2116 with -128 and 2118 with 127, at least 100
    each of -128 and 127 per form and vector length;
  - 9284 use a SIB byte;
  - each form has about 100 mod-01 cases with byte 0, after `rbp`/`r13`.
- Self-test (`P3_NOOP=1`): 350 of 21,000 cases match Kraken with the instruction left out. These
  are cases whose effect leaves their inputs unchanged.
- Rerun of `run_p3e.sh` and `run_p3i.sh`: output identical to the recorded `.out` files. Their
  cases now include 216 and 175 encodings with mod = 01; see `doc/evidence/disp8n/reruns.txt`.

**Witness on hardware** (`test/hw/disp8n/d8w.c`, `d8w.out`). The CPU runs the witness's three
encodings (`.byte`) on the witness's data and gives:

- zmm17 = `…0 100f0e0d0c0b0a09 0807060504030201`;
- zmm3 = `…0 0d100f0e090c0b0a 0508070601040302`;
- data = `02 03 04 01 06 07 08 05 0a 0b 0c 09 0e 0f 10 0d`.

These are the values of `d8Post` proved in `d8_steps`. The three instructions overwrite all their
outputs, so the CPU's initial zmm3/zmm17 do not matter.

**Witnesses `WitnessEvexMem` and `WitnessEvexMemI` on hardware.** `test/hw/r4-P3/ew.c` and
`iw.c` now run the witnesses' bytes `emBytes` and `imBytes` (`.byte`, ModRM.mod = 00, data
pointer in rsi), instead of the assembler's `{disp32}` bytes. Rebuilt with
`cc -O0 -mavx512f`, their output is identical to the recorded `ew.out` and `iw.out`; `objdump -d`
shows the `.byte` lines decode to the intended instructions on `(%rsi)`.

**Sweep K, EVEX memory shapes** (`doc/evidence/disp8n/sweepk-evex.out`). `test/hw/sweep-k` takes
its bytes from `Enc.encodeAtX` with a random hint, so its recorded `run.out`, `cmp.jsonl.gz` and
`SUMMARY.md` (base 36d7519) describe bytes the encoder no longer produces for these forms. They
are not rewritten here. Rerun of the 114 shapes of the five mnemonics:
`SK_FILTER=vmovdqu32,vmovdqa32,vprord,vpsrld,vpternlogd test/hw/sweep-k/run.sh WORK 12`. 22,800
vectors, 726 of them EVEX ModRM.mod = 01 (344 at address size 64, 382 at 32;
`python3 -I test/disp8n/evex_mod_count.py WORK/runner.in`, output
`doc/evidence/disp8n/sweepk-evex-mod.out`): `agree 19279, agree-fault 3508, SOUND-fault 13`. These
are the same counts as the base run's cases of those shapes in `cmp.jsonl.gz`, and the 13 are the
same case names, all triaged I-300 (address size 32 crossing 2^32).

**Kernel cost of image checks** (`test/disp8n/KernelCost.lean`, `test/disp8n/kernel_cost.sh WORK`,
output `doc/evidence/disp8n/kernel-cost.out`). Wall time of `lake env lean` on the probe header
plus one `decide +kernel` check of a two-instruction EVEX image, 3 runs each; the header alone is
0.70-0.79 s:

| check | s |
|---|---|
| base computation: old `{disp32}` witness bytes under `{disp32}` (the base's one candidate) | 0.71-0.79 |
| current witness bytes, default hint, mod = 00 | 0.73-0.82 |
| displacement 0x1001 under the default hint (256 failing candidates, then disp32) | 1.15-1.17 |
| the same under `{disp32}` | 0.71-0.80 |
| `16·127`, the last `disp8*N` candidate | 1.17 |
| `-16·128`, the first `disp8*N` candidate | 0.72-0.81 |
| `{disp8}` on 8, fallback to disp32 | 1.16-1.17 |

So a `disp32` operand under the default hint costs about 0.2 s of kernel time per instruction
more than before; mod-00 and early candidates cost nothing measurable. The witness modules take
1.05-1.11 s (`WitnessEvexMem`, `WitnessEvexMemI`) and 1.36-1.39 s (`WitnessDisp8N`) with
`lake env lean`. There is no build of the base tree here to time them before the change; the
probe's first row is the base's computation.

## Not done

- The cells at address size 32 (`67`). `EvexMovMem` and `EvexArithMem` contain only `.avx .W64`
  instructions, so `headline_extM` says nothing about the 32-bit forms.
  - The encoder's default hint also gives these forms `disp8*N`, since `memModN` is used at every
    address size. The 84 rows at address size 32 in `RowsN` agree with both assemblers.
  - The manual decoder intercepts none of them: the EVEX decoders read byte 0 as `62`, so a `67`
    prefix fails.
  - The 32-bit `{disp32}` rows in `RowsE`/`RowsI` are unchanged.
- Address size 16, broadcast (EVEX.b = 1, where N is the element size), masking, and `ymm` stores
  with a `rip` base at address size 32. None of these is intercepted.
- Sweep K's recorded output (`test/hw/sweep-k/run.out`, `cmp.jsonl.gz`, `SUMMARY.md`) is not
  regenerated; only its EVEX memory shapes were rerun (above).
- `refdec.py` compares the decoder's fields (its N column only repeats `KL`). It does not run
  `evexEA` itself. The scaled
  address is checked end to end by the hardware vectors, whose `manual` column runs `xstepM`.
