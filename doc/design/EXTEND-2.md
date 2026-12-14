# Extension round 2: stages as landed

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../../README.md).

**Historical record of extension round 2** (2026-12-09). Its design decisions are stated in
[DESIGN.md](../DESIGN.md) §10 and §8; its results, with those of the other rounds, in
[RESULTS.md](../RESULTS.md). This record keeps, per stage, what landed with its numbers, the
hardware results, the witnesses and what was not done; the proofs themselves are the Lean files
it names, and the longer text before the condensing commit is in git history.

Round 1 (groups A, B, C) is recorded in [EXTEND-ABC.md](EXTEND-ABC.md); its §1.7 defines the
form space, the cell count and the residue this round draws on. One section per stage (S1, S2,
S3, S4, S4b, S5, S6, S7, in merge order), then "Round 2 summary" with the totals and every
stage's not-done items. Round 2 runs on top of the port to upstream Kraken
([../PORT-KRAKEN-MAIN.md](../PORT-KRAKEN-MAIN.md)). `KR/` is `KrakenRefinement/`.

Cells are counted as in EXTEND-ABC §1.7: operation × width × operand kind, at address size 64;
for `test`, `r,[m]` and `[m],r` encode the same (`85 /r`, `84 /r`) and count once. A (cell,
mode) variant is a memory cell at one further addressing mode (base+index, rip-relative,
base-less) or at address size 32.

Upstream Kraken (`scaraven/kraken@f714b538`) has operations the fork `kevaundray/kraken@6930e39c`
did not: `tzcnt`, `lzcnt`, `popcnt`, `bsr`, `btc`, `xchg`, `rorx`, `shlx`, `shrx`, `sarx`,
`vmovaps` and `vmovdqa`. Until round 2 none of them was in an instruction set
(`KR/Ext/UpstreamOps.lean`). Each stage appends batches to `S_A`/`S_B` (`KR/Ext/Set.lean`) or
`S_C` (`KR/Ext/SetX.lean`) under the protocol of `KR/Ext/Set.lean`, and narrows the guard in
`UpstreamOps.lean` to the forms that stay out.

## Stage S1 as landed

**Proved: 32 cells.** Batch `S_bitCount` in `S_A` (24, `Sim/Forms/BitCount.lean`): `tzcnt`, `lzcnt`,
`popcnt`, `bsr` at 64, 32 and 16 bits, register source (12) or memory source `[b + e]` / `[b + x*s +
e]` at address size 64 (12); encodings `[66] [F3] [REX] 0F BC|BD|B8 /r` and `[66] [REX] 0F BD /r`.
Batch `S_bmi2` in `S_C` (8, `Sim/Forms/VexBmi2.lean`): `shlx`, `sarx`, `shrx`, `rorx` at 64 and 32
bits, registers only (`C4 … F7 /r` with the count in VEX.vvvv; `C4 … F0 /r ib`); a VEX batch goes in
`S_C` because `ext_not_vex` needs `S_ext` free of VEX forms. Count: `grep -c '^def
.*R[RM]\(64\|32\|16\) ' Sim/Forms/BitCount/*.lean` = 8 + 4 + 12; `grep -c '^def
\(Shlx\|Sarx\|Shrx\|Rorx\)RR' Sim/Forms/Vex/Shx.lean Sim/Forms/Vex/Rorx.lean` = 6 + 2.

**Semantics compared** (Kraken `Semantics.lean`, model `vendor/x86isa/Out/Bit.lean`):
- `tzcnt`/`lzcnt`: `BitVec.ctz`/`clz` against the model's fuelled recursions (both related to
  `tzFrom`/`lzFrom`); CF = source zero, ZF = result zero; PF AF SF OF undefined in Kraken and drawn
  by the model, and the proof takes Kraken's outcome at the model's bits.
- `popcnt`: `BitVec.cpop` and `logcount_int`, both `bitCount`; ZF = source zero, the rest cleared.
- `bsr`: the index of the highest set bit (`Nat.log2`); with a zero source both leave the
  destination unchanged, as this CPU did (Intel documents it as undefined, AMD as unchanged).
- At 32 bits the result is zero-extended; at 16 bits bits 16..63 stay, in both. The 16-bit forms
  carry `66 F3`; the model's `rep` field decides the mandatory prefix.
- The model has no CPUID gating for `tzcnt`/`lzcnt`; `popcnt` and BMI2 are gated by
  `feature_flags_fn`, which is the constant 1.
- BMI2: the count is masked to 6 or 5 bits, no flag is written, the 32-bit result is
  zero-extended; `rorx` at 32 bits rotates the zero-extended source with width 32 (`rorx_spec_4`).

**CPU-feature assumption (new in S1).** The model treats every CPUID feature as present
(DESIGN §4.4), so 26 of the 32 forms (the 18 `tzcnt`/`lzcnt`/`popcnt` cells and the 8 BMI2
cells) mean what is proved only on a CPU with **BMI1**, **LZCNT**, **POPCNT** and **BMI2**.
Without them `tzcnt` and `lzcnt` fail **silently** (`F3 0F BC/BD` run as `bsf`/`bsr`: `lzcnt
rax, rcx` with rcx = 1, `F3 48 0F BD C1`, gives 63 in Kraken and the model and 0 as `bsr`), and
`popcnt` and the VEX forms raise #UD. This reverses, for `S_ext`/`S_extX`, DESIGN §3.8's policy
of keeping feature-dependent forms out; that policy still holds for `S_xmss` and `targetForms`.
This machine (AMD EPYC 9254, Zen 4) has all four. The other 6 cells, `bsr`, need no feature but
assume that a zero source leaves the destination unchanged (AMD documents it; on Intel it is
undefined). DESIGN §2.6, §3.8 and §4.4 record both.

**Encoder.** `Enc.enc` now encodes `tzcnt`, `lzcnt`, `popcnt`, `bsr` (`bitCountOp`) and `xchg`
(`xchgOp`: `86`/`87 /r`, `90+r`, hints `noAcc`, `swap`); `Enc.encX` encodes `rorx`, `shlx`,
`shrx`, `sarx` (register and memory sources) and `vmovaps`, `vmovdqa`. G-enc `test/genc/s1/`: 919
rows; GNU 855 agree, 32 agree under another hint, 32 rejected by both; LLVM 732, 155, 32; no row
differs (`check.out`). Only the 32 forms above are in a set; the others are encoded for later
stages.

**Hardware** (`test/hw/s1/`, run before the proofs). `run.sh`: 359 vectors (the bit counts at
every width, register and memory sources, sources 0, 1, top bit, all ones and mixed; and `xchg`
at 8-64 bits with `ah`..`bh`, `90+r`, both hints and memory), all agree, every zero-source `bsr`
included. `run_bmi2.sh`: 1,040 BMI2 register cases (counts and immediates above the mask): CPU =
Kraken = a Python restatement on 1,040, and the model (`ModelMulx.lean`) = Kraken on 1,040;
self-tests 288 and 1,025 differ. No form was found false; no issue.

**Witnesses.** `headline_ext_tzcnt_witness` (`Ext/BitCountWitness.lean`: `bitCountProg`, 26
instructions, 141 bytes equal to GNU as; one step of `tzcnt rax, rcx`, rcx = 8, rax := 3).
`headline_ext_bitCountRun_witness` (`Ext/BitCountRunWitness.lean`): a Kraken run through all 24
forms (131 bytes, equal to GNU as) from rcx = 0x00F0000000001000, rdx = 0, rsi = 0x600000, rdi =
1, 16 data bytes at 0x600000, ending at rax = 14, rbx = 1, r8 = 3, r9 = 62, r10 = 0, r11 = 7,
r12 = 16, r13 = 30, r14 = 0xEEEEEEEEEEEE0008, r15 = 0xFFFFFFFFFFFF0001, rbp = 0x555555555555000A;
the CPU gives the same values (`test/hw/s1/witness_run.c`, `witness_run.out`). The run does not
take 6 of the 12 `bsr` branches (proved by the per-form lemmas, not run).
`headline_extX_bmi2_witness` (`Ext/Bmi2Witness.lean`): the 8 BMI2 forms with REX registers,
counts 65/3/33 and immediates 4/35 above the masks, to the values the CPU computes.

**Guard.** `upstreamOpB` no longer flags the 32 forms. The four bit-count conjuncts of
`not_extX_upstream_ops` became two each (no 8-bit form; no memory source at address size 32 or
without a base register), the four BMI2 ones two each (no memory source; no 8- or 16-bit form).
`btc`, `xchg`, `vmovaps`, `vmovdqa` stay out in full.

**Not done in S1** (all done in round 3: the bit counts at address size 32 by T5, `xchg` by T1,
the BMI2 memory sources and `vmovaps`/`vmovdqa` by T2, [EXTEND-3.md](EXTEND-3.md)):
- the bit counts with a memory source at address size 32 or rip-relative (not asked for);
- `xchg` r,r (4 cells, about a day) and `[m],r` (4; needs the read-modify-write library; LOCK
  not examined);
- `rorx`/`shlx`/`shrx`/`sarx` with a memory source (8 cells, about a day; `rorx` needs a map-0F3A
  memory decode);
- `vmovaps`/`vmovdqa` (10 cells; not started, no vectors); their ymm stores stay out for I-7
  (proved in round 4 stage P4);
- `btc` belongs to S3.

**Cost of the guard file.** `KR/Ext/UpstreamOps.lean` cost about 56 to 86 CPU-s and 2.3 GB after
S1, most of it `extX_not_upstreamOp`, which case-splits over every disjunct of `S_extX`. Advice
then: split the proof per group if it passes ~60 CPU-s by much (done at the S4/S7 merge, below).

## Stage S2 as landed (`S_memIx`: base+index addressing, residue (a))

**Proved.** The seven variants of mode residue (a) of EXTEND-ABC §1.7 (cells proved only at
base+disp): `mov r32, [m]`, `mov [m], r32`, `mov [m], imm` at W64/W32/W16/W8 and `xor [m], r64`,
each with a base and an index register. Batch `S_memIx` (`KR/Sim/Forms/MemIx.lean`) in `S_A`:
`MovLoad32Ix`, `MovStore32Ix`, `MovMI64Ix`, `MovMI32Ix`, `MovMI16Ix`, `MovMI8Ix`, `XorMR64Ix`,
and `MovLoad64Ix`, `MovStore64Ix`, which add no instruction (they restate `MovLoad ∨ MovLoadIdx`
and `MovStore ∨ MovStoreIdx` as one predicate each). The base+disp predicates and
`S_xmss`/`S_xmss3a20` are unchanged. The proofs are E5's address-size-32 proofs without the `67`
prefix and the base+disp `MovMI*` proofs, at `krAddrIx`. Encoder unchanged (`memMod` already
emits the SIB byte), so no G-enc row.

**Classifier.** `memIxB`; `memIxB_cases` accepts 17 instances and rejects twelve neighbours
(rip-relative, base-less, address size 32, `mov [m], r8/r16`, `mov r16, [m]`, `xor` W32, `xor [m],
imm`, `add`).

**Witness.** `headline_ext_memIx_witness` (`KR/Ext/MemIxWitness.lean`): `memIxProg`, one
instruction per form with a nonzero scaled index (scales 1, 2, 4, 8; base `r12`/`r13`; index
`r8` for REX.X), 47 bytes equal to GNU `as` 2.42; run from r12 = r13 = 0x600000, rcx = r8 = 1,
rdx = 2, data `01 .. 50` at 0x600000: the load reads 0x600008, the stores write 0x600010,
0x600020, 0x600030, 0x600038, 0x600040, and the `xor` rewrites 0x600048 for every AF.

**Hardware** (`test/hw/s2/`): 35 vectors (28 with an index: load32 7, store32 4, movmi64 3,
movmi32 3, movmi16 2, movmi8 4, xor 5; 7 at base+disp), all agree (AF masked for `xor`).
`as_check.sh`: encoder bytes = GNU `as` on 35 of 35.

**Count.** 7 new (cell, mode) variants, the whole of residue (a); the mode residue goes from 94
to 87. `python3 -I test/hw/s2/modes.py > test/hw/s2/modes.out` lists every inline memory
predicate; after the stage no address-64 predicate admits only base+disp. No form was found
false. Measured: 1,268 lines in 9 new Lean files; every file under 7 CPU-s (largest
`KrakenRefinement/Sim/Forms/MemIx/Mov32Xor.lean` 6.8 s, `Ext/MemIxWitness.lean` 5.9 s), peak RSS
under 2 GB.

## Stage S3 as landed (lean-sail v6 -> main, I-8 consumed; `S_bts`: `bts`, `btc`)

**The bump.** `vendor/lean-sail` moved from tag v6 (`c816ea7a`) plus a Lean v4.36 patch to
rems-project/lean-sail `main` at `e4745c82` (= tag v10, 2026-11-09), imported with `git
archive`; the only local change is `lean-toolchain` (v4.34.1 -> v4.36.0,
`vendor/lean-sail-v4.36.patch`; `vendor/lean-sail/PROVENANCE`). The old patch's edit to
`ArchSemSequential` is no longer needed (upstream `30af7f4`). The model (`vendor/x86isa/Out`) is
generated by Sail and is unchanged; no proof needed a repair. Main is v6 plus 7 commits
(`30af7f4`, `2c33d84`, `01bb54c`, `1e5b216`, `7cb64fa`, `aa16711`, `e4745c8`).

What the model can see: `scripts/lean-sail-deps.lean` lists the lean-sail constants reached from
`Out.*` (181: `Sail.Common` 55, `Sail.ConcurrencyInterfaceV1` 99, `Sail.IntRange` 21,
`Sail.Sail` 6; `issues/8-model-bts/sail-deps.txt`); no `ArchSem` constant is among them. Of the
181, two changed:
- `set_slice_int` (`aa16711`), the I-8 fix: v6 cut the value to the slice width first; main
  replaces `len` bits at `lo` and keeps the rest (`KR/Model/LeanSailMain.lean`:
  `set_slice_int_I8_main` 2^63, `set_slice_int_I8_v6` 0). The model reaches it through
  `changeSlice_int`, used by `bts`/`btr`/`btc`, the `div`/`idiv` dividend `rdx:rax` (under v6
  the high half was lost), the paging walk (unreachable: `R` pins `app_view` to true), far
  `jmp`/`call` gate decoding and `Segmentationinst`. None was in a proved set before S3; each
  change is the fix.
- `PreSail.assert` is now `sail_assert`, whose body is v6's `assert` (`assert_eq_v6`, `rfl`).

Regression after the bump (`test/hw/s3/rerun-*.out`, `rerun-regress.txt`): `test/hw/extmisc` 50
agree, 4 KRAKEN WRONG (was 47, 4 and 3 MODEL WRONG: the three `bts` vectors of I-8 now agree;
`extmisc/run.out` stays the v6 run, the I-8 evidence); `test/hw/bt` 19 agree; `e1`, `unary2`,
`shift2`, `addr32`, `rep`, `rot816`, `narrow`, `narrowri`, `movmi32` reproduce byte for byte.
`lake build Lockstep3 HwVec ModelSmoke` passes. Lockstep3 rerun reduced (`forms` only, 2 start
states instead of 12, 7 min wall; `test/lockstep3/results/forms-s3-reduced.md`): 538 programs
(537 run; the I-2 `nopalign` size-0 directive not run), 90 forms, 5,901 Kraken steps, 0
failures, 0 mirror or block differences. The full lockstep3 was not rerun.

**The batches.** `S_bts` (`KR/Sim/Forms/Bts.lean`, in `S_A` after `S_bt`): `bts`/`btc` r64/r32
with a register or immediate offset (8 cells; handlers `x86_bts_0f_ab`, `x86_btc_0f_bb`,
`x86_bt_bts_btr_btc_0f_ba` /5 and /7). `S_bts16` (second pass): the same at W16 (4 cells). 12
cells, the 12 predicates of `grep -rhoE "^def [A-Z][A-Za-z0-9]+ \(i : Instr\) : Prop"
KrakenRefinement/Sim/Forms/Bts`. The 4 `bts` cells of EXTEND-ABC A-8 (excluded for I-8) are now
proved; `btc` was not in the plan (upstream operation); `btr` is not a Kraken operation. Kraken's
`bts` takes an immediate's low 8 bits and `btc` truncates it to the width; both reduce modulo the
width, so they agree (`immBit_trunc`). Encoder: `Enc.btcOp` emits `0f bb /r` and `0f ba /7 ib`
for a register destination.

**Guard** (final state): `upstreamOpB` keeps `btc` with a memory destination, a memory source or
width 8; `not_extX_upstream_ops`' `btc` conjunct became three narrower ones (memory destination,
memory source, W8).

**Witnesses.** `headline_ext_btsRax_witness` (`bts rax, rcx`, rax = 0, rcx = 127: bit 63 set;
33 encoder bytes at 0x401000), `headline_ext_btcR11_witness` (review round 1; `btc r11, 0x46`,
r11 = 0xff: bit 6 cleared), `headline_ext_bts16Ax_witness` (`bts ax, cx`, rax = 2^63, rcx = 31:
rax = 2^63 + 2^15; 24 bytes equal to GNU `as`).

**Hardware and G-enc.** `test/hw/s3/`: 58 vectors (`bts`/`btc` at W64, W32, W16; offsets below, at
and above the width, imm8 with the top bit set, negative register offsets; the last 8 added in
review round 1), **58 agree** (PF AF SF OF masked); 18 are W16. `test/genc/s3/`: 3,600 rows (`bt`,
`bts`, `btc` × 3 widths × 16 bases × 25 offsets); LLVM MC (rustc 1.99.1) agrees on all 3,600 (16,080
bytes); GNU as on 3,312 and rejects the 288 with immediates -1 and -128 (it reads the imm8 as
unsigned).

**Size and cost.** `S_bts`: 1,128 counted lines (`Model/Forms/Bts/Exec.lean` 579, `Sim/Forms/Bts/`
380, `Ext/Bts.lean` 47, `Ext/BtsWitness.lean` 95, `Model/LeanSailMain.lean` 27; review round 1 added
the `btc` witness: `Ext/BtsWitness.lean` 143, 1,176 in all). `S_bts16`: 715. The full `lake build`
took 5 min 27 s wall (it rebuilds everything above `Out`); the axiom audit is clean.

**Not done.** `btc`/`bts` with a memory base and `btc` with a memory source. (Round 3, stage T4:
`btc [m], imm8` done; `btc [m], r` not done, I-110 and I-111; proved in round 4 stage P2.)

## Stage S4 as landed (read-modify-write: the memory-operand family, ALU, unary, shifts and rotates)

**Proved: 162 cells** in five batches appended to `S_A`, each over a base register, an optional
index and a displacement at address size 64 (`krAddrIx`), every immediate encoding and hint:

| batch | forms | cells (new) |
|---|---|---|
| `S_rmwAlu` (`KR/Sim/Forms/Rmw.lean`) | `add or and sub xor cmp` at `[m],r`, `r,[m]`, `[m],imm`, `test` at `[m],r` and `[m],imm`, W8-W64 | 80 (76) |
| `S_rmwCarry` | `adc`/`sbb` at the three kinds, W8-W64 | 24 (22) |
| `S_rmwUnary` | `inc dec not neg [m]`, W8-W64 | 16 (16) |
| `S_rmwShift` | `rol ror rcl rcr shl shr sar [m]` at W32/W64 by `imm8` (`D1` for 1) and `cl` | 28 (28) |
| `S_rmwShiftN` | `shl shr sar` at W8/W16, every count; `rol ror rcl rcr` at W8/W16 by a literal whose masked count is at most 8/16 (`rol ror`) or 9/17 (`rcl rcr`) | 20 (20) |

The 6 cells proved before are xor RM64, xor MR64, xor MI8, cmp MI8 and `adc`/`sbb r64,[m]`. The
76 + 22 close the 98 binary-ALU memory cells of the §1.7 residue. Excluded: `rol ror rcl rcr` at
W8/W16 by `cl` (8 cells, I-6; proved in round 4, EXTEND-4 Stage P4, `S_rmwShiftNAll`).
`rmwShiftNB_rot_bound` checks, for the eight (rotate, width) pairs and all 256 literal bytes, that
the classifier accepts exactly the counts within the bound.

**Design.** One read-modify-write library, instantiated per (operation, width), never per cell:
the model runs (`rmw_eg_run`, `rmw_ge_run`, `rmw_ei_run`, the unary and group-2 runs) load and
store at the same effective address; Kraken's lemmas load at `A = krAddrIx …` and store there for
every AF; `rmw_finish` (and `_st`, `_keep`, `_wur` for given, kept and drawn flags) joins the two.
The unary handlers write the flags before the store. Group 2 draws undefined flags from the
choice source, so the conclusion `WurStore` is existential over the drawn bits. The arithmetic
and flag lemmas are those of the register forms (E1, E8, C2, E3, E7) extended to every width.

**Hardware** (`test/hw/s4/`, before the proofs): 1,532 vectors over the whole S4 cell space
(including `shld`/`shrd`), three memory shapes (`8(%rdi)`, `3(%r12,%rbx,4)`, and a window
straddling a page boundary at widths 16-64), no cell without a vector. All 1,436 `-in` vectors
agree; 1,252 are of admitted cells, 184 of cells in no set (72 `shld`/`shrd`, 112 narrow rotates
by `cl` within the bound). The 96 vectors of narrow rotates with a masked count above the
rotation width are `-out` (90 MODEL WRONG, 6 agree by coincidence): 40 by `cl`, 56 by `imm8`, so
I-6 is not specific to `cl`. Store and flag mutations are caught on every agreeing vector.

**Witnesses** (bytes equal to GNU `as`): `headline_ext_addMem_witness` (`rmwAluProg`, 22
instructions; `add [rsi], eax` loads 1, stores 6); `headline_ext_adcMem_witness` (10
instructions; `adc [rsi], eax` with CF set stores 7); `headline_ext_negMem_witness` (8; `neg
dword [rsi]`, 1 → `ff ff ff ff`); `headline_ext_shlMem_witness` (8; `shl dword [rsi], 4`, 1 →
`10 00 00 00`); `headline_ext_rolMem_witness` (12, the rotates at their largest admitted counts;
`rol byte [rsi], 4`, 1 → `10`). `KR/Ext/RmwKindsWitness.lean` (close-out) adds one-step runs
through `headline_ext` of `add byte [rsi], 5`, `add r8b, [rsi+3]`, `test edx, [rsi]`, `sar dword
[rbx-4], cl`, `not word [r13]` and `shl word [rdi+rcx*4+8], 1`, so every operand kind is run.

**Not done in S4.** The 8 `shld`/`shrd` memory cells at W32/W64 (vectors agree): S4b.

## Stage S4b as landed (`S_rmwShxd`: `shld`/`shrd` on memory at W32/W64)

**Proved.** Batch `S_rmwShxd` (`KR/Sim/Forms/RmwShxd.lean`) in `S_A` after `S_rmwShiftN`:
`shld`/`shrd [m], r` at W32/W64 by `imm8` and `cl`, any index and scale, address size 64: **8
cells, all new** (the "memory at W32/W64 (8)" entry of §1.7). The 8 W16 cells stay out: there
Kraken's result and flags are undefined above a masked count of 16 (`Sem:825, 831, 839, 844`).

**Why W32/W64 has no undefined result.** Both sides mask the count to 5/6 bits, so Kraken's
`count > w.bits` branch is unreachable (`shxd_mem_all`). At masked count 0 both store the loaded
value back and keep every flag. From count 1 CF, SF, ZF and PF are defined on both sides; OF is
defined at count 1 and drawn otherwise; AF is always drawn.

**Classifier.** `rmwShxdB`; `rmwShxdProg` (8 instructions; counts 4, 31, 63, 255 and `cl`;
operands `[b]`, `[b + d8]`, `[b + x*s + d]`, bases including `rsp`, `rbp`, `r12`, `r13`);
`rmwShxdB_rejects` (W16, address size 32, rip-relative, base-less, register form, `shl [m]`).
Encoder unchanged.

**Witness.** `headline_ext_shxdMem_witness`: from eax = 0xF0000000, rdx = 0xAB, cl = 8, the dword
`1` at 0x600000, `shld dword [rsi], eax, 4` stores `0x1F`, then `shrd qword [rsi], rdx, cl`
stores `0xAB00000000000000`, for every choice of the undefined flags; bytes equal to GNU `as`.

**Hardware** (`test/hw/s4b/`, before the proofs): 432 vectors, all agree. S4's 72 vectors had no
masked count 0 at a nonzero count; these add, per cell, counts 0, 1, 2, w−1, w, w+1, 2w−1, 96,
127, 128, 255 (`imm8` also −1 and −128), input flags CF ZF SF OF = 0000 and 1111, on `8(%rdi)`,
and `3(%r12,%rbx,4)` and a page-straddling `D(%rsp)` at counts 1, w−1, w, 255. PF and AF are 0 on
input, so that a masked count 0 keeps them set rests on the proof. Self-test: the store mutation
is caught on all 288 vectors where it applies (the other 144 leave memory unchanged), the flag
mutation on all 432. Count: `grep -c . test/hw/s4b/cases.tsv` = 433 (with the header).

## Stage S5 as landed (memory-source forms)

**Proved: 18 cells** (pass 1: 14; pass 2: `imul r,[m],imm` and `vpaddd [m]`), source `[b + e]`
or `[b + x*s + e]` at address size 64 (`krAddrIx`):

| §1.7 row | cells landed | predicate | batch / set |
|---|---|---|---|
| `movsx`/`movsxd` | `r32 ← [m8]`, `r32 ← [m16]` (2) | `Movsx8M32`, `Movsx16M32` | `S_memSrc` ⊆ `S_A` |
| `movzx` | `r64 ← [m8]`, `r64 ← [m16]` (2) | `Movzx8M64`, `Movzx16M64` | `S_memSrc` |
| `cmovcc` (A-16 row: `r,[m]`) | `r64,[m]`, `r32,[m]` (2), all 16 condition codes | `CmovM64`, `CmovM32` | `S_memSrc` |
| `mul imul1` | `[m]` at W64 and W32 for each (4) | `MulM64`, `MulM32`, `Imul1M64`, `Imul1M32` | `S_memSrc` |
| `imul` 2/3-operand | `r,[m]` at W64 and W32 (2) | `ImulRM64`, `ImulRM32` | `S_memSrc` |
| `imul` 2/3-operand | `r,[m],imm` (6B and 69) at W64 and W32 (2) | `ImulRMI64`, `ImulRMI32` | `S_memSrc` |
| C-4 `mulx` | `r64,[m]`, `r32,[m]` (2) | `MulxM64`, `MulxM32` | `S_mulxMem` ⊆ `S_C` |
| C-3 `vpaddd` | `xmm,xmm,[m]`, `ymm,ymm,[m]` (2) | `VpadddMX`, `VpadddMY` | `S_vpadddMem` ⊆ `S_C` |

Count: `sed -n '/^def S_memSrc/,/^$/p' KrakenRefinement/Sim/Forms/MemSrc.lean | grep -o
'[A-Za-z0-9]* i' | wc -l` gives 14, and the same for `S_mulxMem` and `S_vpadddMem` gives 2 each.

**Sets and statements.** All appends; no statement changed. Each appended `S_C` disjunct needed
`true_or` in one proof (`extXMB_sound`, `extXS5B_sound`), statements unchanged. The encoder did
not change (`git diff a425b9d -- KrakenRefinement/Encoder` is empty; every S5 form already had an
encoding), so G-enc gets no new rows.

**Proof notes.** One model lemma per handler, generic in the operand read (`OperandRead`), for a
register and a memory operand alike. The model's `x86_imul_op_en_rmi` passes the immediate
length to the operand read, which only matters for a rip-relative operand
(`effective_addr_nib`). `cmovcc`: Kraken and the model both read the source whatever the
condition, so both fault when that read faults; the hardware does the same; a false condition at
W32 still clears the upper half.

**Hardware** (before the proofs).
- `test/hw/s5/`: 58 vectors, all agree (52 of pass 1; 4 replaying the `ImulRmiWitness`
  directives; 2 `69` rows at W32 with a negative imm32 from the review close-out). They include
  six fault cases (an unmapped or page-crossing source for `cmove` taken and skipped at 64 bits,
  skipped at 32, `imul`, `mul`, `movsx`): the CPU raises SIGSEGV, the model faults, Kraken has no
  step.
- `test/hw/s5/mulx/`: 216 `mulx hi, lo, [m]` cases (2 widths × 9 register pairs, `hi = lo`
  included, × 2 addressing forms × 6 value pairs; data at 0x7ffe00002000): CPU = Kraken = Python
  on 216, model = Kraken on 216. Self-tests: a wrong offset makes 150 of 150 differ; one changed
  data byte makes 142 of the model cases differ (the other 74: rdx ≡ 0 mod 2^w, 54, or `hi = lo`
  with an unchanged high half, 20). A separate runner because `Enc.enc` does not encode `mulx`.
- `test/hw/s5/vpaddd/` (pass 2): 324 `vpaddd x, v, [m]` cases (2 widths × 2 destinations × 3
  first sources, `v = x` included, × E15's 9 addressing forms × offsets 0, 4, 8): CPU = Kraken =
  model = Python on 324; the self-test fails all 324.

**Witnesses.** `headline_ext_memSrc_witness` (`memSrcProg`, 12 of the 14 forms, 54 bytes equal
to GNU `as`; `cmovne` taken, `cmove` skipped, still clearing rcx's upper half; registers computed
in Python); `headline_ext_imulRmi_witness` (`6B` and `69` at W64 and W32; r10 also matches the
CPU); `headline_extX_mulxMem_witness`; `headline_extX_vpm_witness` (`vpaddd ymm1, ymm2, [rsi]`,
`vpaddd xmm9, xmm2, [rsi + r8*8 + 8]`). `memSrcB_rejects` rejects 14 neighbours (rip-relative,
base-less, address size 32, W16, `movzx r32`, register forms). Every new public theorem is in
`test/headline/Axioms.lean`, each `[propext, Classical.choice, Quot.sound]` or less.

**Not done.** None of the 18 cells. **New issues.** None: no disagreement on any of the 58 + 216
+ 324 vectors.

## Stage S6 as landed (`S_narrowShift`, `S_narrowCarry`, `S_narrowMul`, `S_narrowImul`)

**Scope.** Planned: the narrow register cells of the §1.7 residue (narrow shifts, `adc`/`sbb`,
`mul`/`imul`, `shld`/`shrd` W16, `movsx`/`movzx`, `mov`, `cmovcc`, `bt`, `lea` at W8/W16;
`push`/`pop` W16 recorded only). Every cell was swept on hardware first. S6 landed 24 of the 40
provable cells as four batches appended to `S_A`. Each batch has one program with every form
(classified, laid out at 0x401000, its bytes checked by `decide +kernel` and equal to GNU `as`
output), and `headline_ext` applied to one-step Kraken runs of two of its forms. No batch changed
the encoder, so no G-enc rows were added.

### `S_narrowShift` (narrow shifts, 10 cells)

`SarI8`, `SarCL8`, `SarI16`, `SarCL16`, `ShlI16`, `ShrI16`, `ShlCL8`, `ShrCL8`, `ShlCL16`,
`ShrCL16` (`KR/Sim/Forms/NarrowShift/Forms.lean`): every address-size tag and count. `r8` is
`al`..`dil`, `r8b`..`r15b` (not `ah`..`bh`: the reused E7 decode lemmas cover low bytes only).
The masked count `count & 31` is split into 0, 1, 2 up to the width, and the width up to 31; at or
above the width `sar` sets CF to the sign bit on both sides, and `shl`/`shr` W16 leave CF, AF, OF
undefined and write PF, ZF, SF from the zero result; Kraken's undefined flags are instantiated
with the model's draws (`sim_wur_gpr`). The W8 immediate forms are C2's `ShlI8`/`ShrI8`, already
proved. Witnesses: `headline_ext_sarCl8_witness` (`sar sil, cl`, cl = 3) and
`headline_ext_shr16_witness` (`shr si, 17`, a count above the width); the 33 image bytes are GNU
`as` output for the same ten lines.

Hardware (`test/hw/s6/`: `gen.py` → `cases.tsv`, 6,779 cases over every cell of the S6 brief;
`run.sh`, `summarize.py`): the ten cells have 4,221 vectors, all agree (undefined flags masked):
`sar` W8 imm 420, `sar` W8 cl 431, `shl`/`shr` W8 cl 431 each, `sar`/`shl`/`shr` W16 imm 414
each, W16 cl 422 each; every count byte 0..63 plus 0x80, 0xA1, 0xFF; six operand values; CF ZF
SF OF all clear or all set; `cl`/`cx` as their own count's destination; `ah`/`ch` (not admitted,
agree). §1.7's shift row says "Narrow `sar`/`shl`/`shr` (14)", but its cells add up to 10.

### `S_narrowCarry` (narrow `adc`/`sbb`, 8 cells)

`NarrowCRR`/`NarrowCRI` for `adc`/`sbb` at W8/W16, every byte register (`ah`..`bh` included) and
every immediate in each of its encodings (accumulator `14 ib`, `66 15 iw`, `1C ib`, `66 1D iw`;
general `80 /2|/3 ib`, `66 81 /2|/3 iw`; at W16 `66 83 /2|/3 ib`). All six flags are defined on
both sides; the carry-in is tied by `R` (`cfIn_eq`). New model file
`KR/Model/Forms/NarrowCarry/Dispatch.lean`: the dispatch of `10 11 18 19`, `12 13 1A 1B`, `14 15
1C 1D`, which E8's and E11's lists left out. Witnesses: `headline_ext_adcHigh_witness` (`adc ah,
bh`, CF = 1) and `headline_ext_sbbShort_witness` (`sbb r10w, -2`, CF = 1).

Hardware: 792 vectors in the sweep (`adc8rr` 62, `adc8ri` 80, `adc16rr` 54, `adc16ri` 200, the
same for `sbb`), all agree; CF = 0 and 1, carry and borrow edges, source = destination. The sweep
runs the default hint only, so `test/hw/s6/hint/` runs the other encodings through `RunCases.lean`
with `HW_HINT`: 224 under `swap` (`12 13 1A 1B`), 260 under `noAcc` (`80`, `66 81`, `66 83` on
`al`/`ax`), 530 under `immLong` (78 shifts by 1 as `C0`/`C1 /k 01` and counts 0 and 3; 320
`adc`/`sbb` W16 as `81 iw` or `15`/`1D iw`; 84 `imul` W16 r,r,imm as `69 iw`): all 1,014 agree
(opcode tally recomputable from `codes.tsv.gz` with `tally.py`). The other `Enc.Hint` fields
select no encoding of a register-only S6 cell.

### `S_narrowMul` (one-operand `mul`/`imul`, 4 cells)

`NarrowMul .mul|.imul .W8|.W16`: every source register (`ah` reads the high half of the implicit
operand; `imul dx` reads `dx` before writing it). At W8 both sides write the product to `ax`; at
W16 `ax` then `dx`; bits 16..63 kept. CF = OF = "the product does not fit"; SF ZF AF PF undefined
and instantiated with the model's draws. Witnesses: `headline_ext_mulHigh_witness` (`mul ah`, al
= 0xff, ah = 0x10, CF = 1) and `headline_ext_imulDx_witness` (`imul dx`, ax = -1, dx = 2: ax =
0xfffe, dx = 0xffff, CF = 0); GNU `as` emits the same 15 bytes. Hardware: 216 vectors (54 per
cell), all agree.

### `S_narrowImul` (two- and three-operand `imul` W16, 2 cells)

`ImulRR16` (`66 [REX] 0F AF /r`) and `ImulRI16` (`6B ib`, `69 iw`; three operands, or two with
destination = source, as round 1's `ImulRI32`), register sources only. The model computes `rm *
reg`, Kraken `reg * rm` (`mul_comm`). Witnesses: `headline_ext_imulRR_witness` (`imul ax, bx`, ax
= bx = 0x100: ax = 0, CF = 1) and `headline_ext_imulRI_witness` (`imul si, r8w, 0x1234`, r8w = 2:
si = 0x2468, CF = 0); GNU `as --64` emits the same 27 bytes for the six lines. Hardware: 176
vectors (`imul16rr` 36, `imul16rri` 140; immediates 3, -1, 127, -128 in the byte form and 300,
-300, 32767, -32768 in the word form), all agree.

### The whole sweep, the count, and what is not done

The whole sweep is 6,779 vectors: 6,387 agree, and 392 are `shld`/`shrd` W16 at a masked count
above 16, where Kraken's result is a word-valued `undefined` that `hw.py` compares against a
sample of its leaves only (260 with no sampled leaf matching the CPU, `KRAKEN WRONG` in `hw.py`'s
terms; 132 with one). `summarize.py` lists all 392 as `kraken-undefined`: not disagreements, not
defined agreement, and the cells are not proved. The 472 rows at counts 0..16 agree. No defect;
no I-6x issue.

S6 landed 24 of the 40 cells to be proved (42 with `push`/`pop` W16); the list is the `cell`
column of `test/hw/s6/run.out` minus `push16`, `pop16`. **Not done** (no hardware blocker;
estimates then): `shld`/`shrd` W16 (4, about 1 day: match the model's `undef_read` with Kraken's
undefined word); `movsx` r16←r8, `movzx` r16←r8, r64←r8, r64←r16 (4); `mov` W8/W16 r,r and r,imm
(4); `mov` W8/W16 r,[m] (not swept); `cmovcc` W16 (1); `bt` W16 (2); `lea r16` (1); about half a
day each; `push`/`pop` W16 (2, recorded only). Round 3 did every row: `shld`/`shrd` W16 in stage
T4, the others in stage T3 ([EXTEND-3.md](EXTEND-3.md)).

## Stage S7 as landed (`S_addrAny`: rip-relative, base-less, address size 32)

S7 builds one address bridge for every address-size-64 operand and one for every encodable
address-size-32 operand, and restates the proved memory forms over them in two new batches. It
covers mode residue (b) rip-relative and (c) base-less of EXTEND-ABC §1.7 and the address-size-32
variants outside B-3. Existing predicates are unchanged; the one existing statement that changed
is the guard `Ext.not_extX_upstream_ops` (review round 1). State at the end of the stage:

- *`S_addrAny`* (90 disjuncts, `Sim/Forms/AddrAny.lean`, in `S_A`): the 39 scalar
  address-size-64 cells and the 12 bit counts at every address-size-64 operand (`mA : AddrExpr`:
  base register, rip-relative, absolute, index-only), and the 39 scalar cells at address size 32
  with a base register or none (`…AAny`, never rip). The 21 base-register address-size-32
  predicates of passes 1 and 3 (`Movsx8M64A` … `ImulRMI32A`) are proved but not disjuncts: each is
  contained in its `…AAny` predicate.
- *`S_addrAnyX`* (10 disjuncts, 20 cells, `Sim/Forms/AddrAnyX.lean`, in `S_C`): the SSE, VEX and
  `mulx` memory cells under `Enc.encX` at every address-size-64 operand.
- *New (cell, mode) variants*: at address size 64, (39 + 12 + 20) × {rip-relative, base-less} =
  142, of which 139 are new (`MovLoadRip`, `LeaRip`, `CallGot` existed); at address size 32, 21
  new cells with a base register and 39 base-less variants. `test/hw/s7/modes.out`: 57 of 57
  address-size-64 cells and 39 of 39 address-size-32 cells covered; "S_addrAny disjuncts: 90;
  S_addrAnyX disjuncts: 10".
- *Hardware*: `test/hw/s7/run.out` 468 vectors, 461 agree, 7 the `ret` after a `jmp [m]` that
  pushed nothing (I-1 class); `test/hw/s7/vec/run.out` 200 cases, 170 agree, 30 `gp-I9`.
- *Witnesses*: `headline_ext_addrAny_witness` and `headline_extX_addrAnyX_witness` (below).
- *Not done*: the 20 `Enc.encX` cells at address size 32; the 12 bit counts at address size 32;
  eip-relative operands (no Kraken encoding). Round 3 did the first two (T2, T5).

**Pass 1.** The bridge (`KR/Sim/Lib/AddrAny.lean`, `KR/Model/Lib/AddrAny.lean`): `krAddrAny regs
A p` is Kraken's `AddrExpr.interp` at address size 64 (the rip base reads the end of the
instruction; no base reads 0). The encoder's `memMod .W64` emits three shapes (`GShape`): a base
register, rip-relative (ModRM 00/101, disp32; refused with an index), and no base (SIB base 101;
an `rsp` index refused); it never emits ModRM 00/101 for an absolute address, which is
rip-relative in 64-bit mode. `operand_any` gives the effective address for any count `k` of bytes
after the displacement, equal to the tail's length; the model computes the rip-relative address
as `pc + (L + 4 + k) + disp`, and the instruction length Kraken uses is the decoded length, so the
two ends agree. The forms with an immediate after the displacement need `_k` twins of their model
runs (`Model/Lib/AddrAnyImm.lean`). Operands the encoder refuses are covered only through
`Encodable`. Pass 1 proved 39 scalar cells at every address-size-64 operand and 4 `movsx` cells
at address size 32 (`Movsx32A.lean`); the 12 bit counts were proved but left out of the batch
(I-70, closed in review round 1). Hardware (`test/hw/s7/`): 283 cases at five operands
(`F@GOTPCREL(%rip)`, the GOT slot at 0x600000; `0x600000`; `0x10(,%rcx,1)`, `-0x8(,%r13,8)`,
`0x7f0(,%r12,2)`), and the four `movsx` at address size 32 with the upper halves of base and
index set; `run.out` 287 vectors, 285 agree, the 2 others the `ret` after `jmp [rip +
F@GOTPCREL]` and `jmp [0x600000]` (CPU and model fault, Kraken returns; I-1 class). Witness
`aaProg`: `mov rax, [rip + 0x1feff9]` (reads 0x600000), `mov rbx, [rcx*8 + 0x10]`, `mov edx,
[0x600004]`, `movsx rsi, byte [edi + 3]` (rdi = 0xffffffff00600000, reads 0x600003); 28 bytes
equal to GNU `as` 2.42.

### How to extend a memory form to all modes

For a form whose proof uses `enc_ashape_ix` and `operand_ix` (S2, S5, S1 memory sources, and the
read-modify-write forms of stage S4), the recipe that produced every file of
`KR/Sim/Forms/AddrAny/` is:

1. Copy the predicate and its `instrEffect` lemma with `⟨some (.reg b), ix, e⟩` (or `memR b ix
   e`) replaced by a variable `mA : AddrExpr`, and `krAddrIx X b ix e` by `krAddrAny X mA`
   (the `instrEffect` lemma stays `Iff.rfl`).
2. In the proof: `enc_ashape_ix` → `enc_gshape` (`enc_ashape_imm` → `enc_gshape_imm`),
   `change AShape … b ix e T bs` → `change GShape … mA T bs`, `operand_ix hm hrip hsh` →
   `operand_any hm hrip (by rw [hpc]; rfl) hsh` (drop `hnr` from the destructuring),
   `cshape_split` → `gshape_split`, and `hea M (by …)` → `hea M 0#3 (by …) rfl`.
3. If the model run takes `hnr` (the forms with an immediate after the displacement), use or write a
   `_k` twin of the run lemma without `hnr` and with the effective address at `bits_of_int K 3`
   (`Model/Lib/AddrAnyImm.lean`; delete the `effaddr_imm_irrel` rewrite), and pass `hea M
   (bits_of_int K 3) (by …) (by rw [hTl]; rfl)` with `hTl : T.length = K`. If the run lemma fixes
   the prefix vector (`pfOf op _`) or reads the operand through `memOperand`, use the `pf` version
   (`Model/Lib/AddrAnyPf.lean`, `KrakenRefinement/Model/Forms/MemIx/Run.lean`) or write one from the
   E5 `…67…` lemma by `adr = 0x67` → `0`, `p4 = true` → `false`.
4. Append the predicate to `S_addrAny` (or the stage's own batch) and its `instrSim` theorem to
   the `instrSim_or` chain; regenerate the classifier and soundness (`addrAnyB`, `addrAnyB_sound`).
5. Check `KR/Ext/UpstreamOps.lean` and any `¬ S_ext…` statement for the new forms (I-70).

`test/hw/s7/tools/whole.py` did steps 1-2 mechanically, and `test/hw/s7/tools/gen_batch.py`
regenerates `Sim/Forms/AddrAny.lean`, `Classify.lean` and `Sound.lean` (step 4) from the form
files (run from the repository root; it reproduces the committed files); S4's
read-modify-write forms use `operand_ix` with one address for the load and the store, so the
same substitution applies to both uses.

### Pass 2: the SSE, VEX and `mulx` memory forms at every address-size-64 operand

The 20 `Enc.encX` memory cells (`movups`/`movaps`/`movdqu`/`movdqa` load and store 8;
`vmovups`/`vmovdqu` xmm and ymm loads, xmm stores 6; `paddd`, `pshufd` 2; `vpaddd` xmm, ymm 2;
`mulx` W64, W32 2) at any address-size-64 operand: 40 new (cell, mode) variants, in batch
`S_addrAnyX` appended to `S_C`. `enc_sseMemAny`/`enc_vexMemAny` give the `GShape` of every
encoding (an r8-r15 index-only operand takes the three-byte `c4` prefix); `pshufd_mem_run_k`
counts the immediate in the effective address. `extX_not_upstreamOp` and `not_extX_ymm_store`
hold unchanged. Witness `headline_extX_addrAnyX_witness`: `mulx` with a rip-relative, an
index-only and an absolute operand (29 bytes, equal to GNU `as`). Hardware (`test/hw/s7/vec/`,
before the proofs): 20 forms × 5 operands × 2 offsets = 200 cases; 170 agree (the 120 moves also
against a restated effect), 30 `gp-I9` (legacy aligned moves, `paddd`, `pshufd` at offset 4: CPU
#GP, Kraken no step, model completes, I-9), 0 fail; the self-test fails all 120 moves.

### Pass 3: the scalar memory cells at address size 32

The 17 scalar cells of `S_addrAny` that had no address-size-32 form (`MemSrc32A.lean` 10,
`AluCarry32A.lean` 2, `Misc32A.lean` 3: `Movsxd64MA`, `JmpMemA`, `CallMemA`, `ImulRmi32A.lean`
2), with a base register and optional index (`67 [REX] op /r`), appended to `S_addrAny` (60
disjuncts then). With them every one of the 39 scalar cells has an address-size-32 variant (18
from B-3, 4 from pass 1, 17 here). Kraken reads at `krAddrIx32` (the address-size-64 address
truncated to 32 bits, zero-extended), the model at `p4 = true`. `extX_not_upstreamOp` exceeded
the heartbeat budget and got `set_option maxHeartbeats 400000 in` (25 s; removed at the S4/S7
merge, below). Hardware: 333 vectors (325 cases, 8 second-step `ret`s), 329 agree, 4 the `ret`
after `jmp [m]` (I-1 class); all 50 address-size-32 cases agree; `as_check.sh`: the 325 encodings
equal GNU `as` 2.42's (the 55 rip-relative ones with the disp32 masked). Count: 17 new (cell,
address size 32) variants.

### Pass 4: base-less operands at address size 32

All 39 scalar address-size-32 cells restated over a base register or no base (`⟨Option.map
RegOrRip.reg bo, ix, e⟩`: every base but `rip`, which has no encoding at address size 32) and
appended (99 disjuncts; 90 after review round 1). The bridge (`Sim/Lib/AddrAny32.lean`):
`enc_gshape32` (bytes `67 ++ pre ++ REX ++ opc` and the `GShape` of `dispA32 A`),
`krAddrAny32_eq` (Kraken's address at `.W32` is the address-64 address of `dispA32 A`, truncated
and zero-extended), `operand_any32`. Hardware: every address-size-32 cell (43 form rows) at
`a32n` (`{a32} 0x600000`), `a32x` (`0x600010(,%ebp,1)`, rbp = -0x10: the 32-bit sum wraps) and
`a32xx` (`-0x10(,%r13d,4)`, r13 = 0xffffffff00180004); `run.out` 468 vectors, 461 agree, 7 the
`ret` after `jmp [m]`; all 129 new cases agree. `as_check.out`: 453/454 equal GNU `as`; the one
difference is `load32_a32n`, where `as` picks the `moffs` form `67 a1 disp32` and the encoder `67
8b 04 25 disp32` (same load; the encoder's bytes ran on the CPU). Count: 39 new (cell, base-less,
address size 32) variants.

### How to extend a memory form to address size 32 with any operand

For a form proved at address size 32 with a base register (`enc_ashape_ix32`, `opAt_p4`,
`krAddrIx32_eq`, e.g. S4's read-modify-write forms once they have an address-size-32 version):
replace the operand by `⟨Option.map RegOrRip.reg bo, ix, e⟩` in the predicate and by `mA` in the
`instrEffect` lemma (`krAddrIx32 X b ix e` → `krAddrAny32 X mA`); in the proof, after `obtain ⟨…,
bo, ix, e, rfl⟩ := hS`, `generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *`,
then the three swaps: `enc_ashape_ix32` → `enc_gshape32`, `opAt_p4 (operand_ix …)` + `rw [←
krAddrIx32_eq] at hea` → `operand_any32 … hnrip …`, `cshape_split` → `gshape_split` (`p4_any32.py` +
`p4_norip.py` do it mechanically); a form whose encoder lemma is specific (`enc_ashape_imm32`) needs
its `GShape` twin (`enc_gshape_imm32`). For a read-modify-write form, `operand_any32` gives the one
address used for the load and the store.

### Review round 1

- *Bit counts admitted (I-70 closed).* The 12 `TzcntRM64Any` … `BsrRM16Any` (60 agreeing
  vectors at rip-relative, absolute and index-only operands) are appended to `S_addrAny`.
  `upstreamOpB` no longer flags a bit count at address size 64 with any memory operand, and the
  four bit-count conjuncts read `∀ d m, aw ≠ .W64 → ¬ S_extX (.regular aw w (.tzcnt d (.mem
  m)))` (was `(aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) → …`, which became false: a scratch proof
  `old_tzcnt_guard_false` outside the repository derives `False` from it). `extX_not_upstreamOp`
  still needed `maxHeartbeats 400000` (fails at 200000 with 90 disjuncts; 21 s).
- *Subsumed disjuncts dropped.* The 21 `…A` predicates are no longer disjuncts (90 instead of 99
  + 12); their files stay as proof libraries. Old ⊆ new: a scratch proof `old_le_new` outside the
  repository.
- *Witnesses.* `aaProg` gains `cmp byte [rip + 0x1fefe0], 7` (an immediate after a rip-relative
  displacement) and `mov ebp, [edi*1 + 8]` (base-less, address size 32), 43 bytes; `aaxProg` gains
  `movdqu xmm2, [rip + 0x1fefdb]`. `addrAnyProg_encodes` checks that every instruction of the
  classifier test program encodes.
- *Generators* are committed in `test/hw/s7/tools/`: `gen_batch.py` writes the batch, classifier
  and soundness file; the others are one-off transformations of passes 1-4, kept as the record
  and not meant to be rerun in place. `p3_mkcarry.py` reproduces `AluCarry32A.lean` up to later
  wrapping (review round 2).
- *`as_check`*: for the 55 rip-relative cases, code address 0x401000 + length + disp32 is the GOT
  slot 0x600000 in all 55.

### Review round 2

- `aaProg` gains `tzcnt rax, [rip + 0x1fefcd]` (reads 0x0988078685f40302 at 0x600001, rax becomes
  1, for every choice of the undefined flags; 52 bytes), so an admitted bit count has a Kraken
  step through `headline_ext`; `aaFlags5` fixes the flags of the `cmp` (0xf4 - 7 = 0xed, PF, AF,
  SF set). `headline_extX_addrAnyX_witness` states the low 128 bits of xmm2 after the `movdqu`
  (`aaxXmm2`). The base-less directive is written `mov ebp, [edi*1 + 8]` because GNU `as`
  assembles `[edi + 8]` to the base-register form `67 8b 6f 08`.
- Still without a Kraken step through a headline: the store and read-modify-write forms and the
  aligned SSE moves at the new modes, and the other 11 bit counts (they rest on the classifier
  tests, `addrAnyProg_encodes` and the vectors).

**Integration note (S4 and S7 merges).** The `maxHeartbeats 400000` on `extX_not_upstreamOp` was
removed when S7 was merged on top of S4: the guard is now one lemma per batch
(`KR/Ext/UpstreamOps/{Guard,A,BC}.lean`), and no heartbeat option is raised in those files.

## Round 2 summary

Written after every stage had merged (integration `cc65055`); the figures are the stage sections'.

### Per stage

"Cells" are new cells in the EXTEND-ABC §1.7 sense; cells an earlier predicate already proved are
not counted again. "Variants" are new (cell, mode) variants of cells already proved.

| stage | batches (set) | cells | variants | witnesses through a headline | hardware vectors | new issues |
|---|---|---|---|---|---|---|
| S1 | `S_bitCount` (`S_A`), `S_bmi2` (`S_C`) | 32: `tzcnt lzcnt popcnt bsr` × W64/W32/W16 × `r,r`/`r,[m]` (24), `shlx sarx shrx rorx` × W64/W32 × `r,r` (8) | — | `headline_ext_tzcnt_witness`, `headline_ext_bitCountRun_witness`, `headline_extX_bmi2_witness` | 1,399 (`test/hw/s1/`: 359 + 1,040 BMI2) | none |
| S2 | `S_memIx` (`S_A`) | 0 | 7 (base+index at address size 64, residue (a)) | `headline_ext_memIx_witness` | 35 (`s2/`) | none |
| S3 | `S_bts`, `S_bts16` (`S_A`) | 12: `bts btc` × W64/W32/W16 × register/immediate offset | — | `headline_ext_btsRax_witness`, `headline_ext_btcR11_witness`, `headline_ext_bts16Ax_witness` | 58 (`s3/`) | none; I-8 resolved by the lean-sail bump |
| S4 | `S_rmwAlu`, `S_rmwCarry`, `S_rmwUnary`, `S_rmwShift`, `S_rmwShiftN` (`S_A`) | 162: binary ALU memory 76, `adc`/`sbb` memory 22, unary memory 16, shifts and rotates on memory at W32/W64 28 and at W8/W16 20 | — | `headline_ext_addMem_witness`, `headline_ext_adcMem_witness`, `headline_ext_negMem_witness`, `headline_ext_shlMem_witness`, `headline_ext_rolMem_witness`, and six one-step runs in `KR/Ext/RmwKindsWitness.lean` | 1,532 (`s4/`) | none |
| S4b | `S_rmwShxd` (`S_A`) | 8: `shld shrd [m], r` × W32/W64 × `imm8`/`cl` | — | `headline_ext_shxdMem_witness` | 432 (`s4b/`) | none |
| S5 | `S_memSrc` (`S_A`), `S_mulxMem`, `S_vpadddMem` (`S_C`) | 18 memory-source cells | — | `headline_ext_memSrc_witness`, `headline_ext_imulRmi_witness`, `headline_extX_mulxMem_witness`, `headline_extX_vpm_witness` | 598 (`s5/` 58, `s5/mulx/` 216, `s5/vpaddd/` 324) | none |
| S6 | `S_narrowShift`, `S_narrowCarry`, `S_narrowMul`, `S_narrowImul` (`S_A`) | 24: narrow shifts 10, `adc`/`sbb` 8, one-operand `mul`/`imul` 4, `imul` W16 2 | — | two per batch: `…_sarCl8_…`, `…_shr16_…`, `…_adcHigh_…`, `…_sbbShort_…`, `…_mulHigh_…`, `…_imulDx_…`, `…_imulRR_…`, `…_imulRI_…` (`headline_ext_…_witness`) | 7,793 (`s6/` 6,779, `s6/hint/` 1,014) | none |
| S7 | `S_addrAny` (`S_A`, 90 disjuncts), `S_addrAnyX` (`S_C`, 10 disjuncts) | 0 | 199: at address size 64, 139 rip-relative and base-less variants of 71 cells (39 scalar, 12 bit counts, 20 `Enc.encX`; 142 less the 3 that existed); at address size 32, 21 cells with a base register (with or without an index) and 39 base-less variants | `headline_ext_addrAny_witness`, `headline_extX_addrAnyX_witness` | 668 (`s7/` 468, `s7/vec/` 200) | I-70 (a set-design conflict, closed) |

How the cell counts can be checked: S1 and S5 by the commands of their sections; S3 the 12
predicates of `KR/Sim/Forms/Bts*`; S6 the 10 predicates of `S_narrowShift` and the parameter
types of the other batches (`COp` 2 × 2 widths × 2 kinds, `MOp` 2 × 2, 2); S4 and S4b the
parameter types of their batches (`BOp` 7, `COp` 2, `UOp` 4, `SOp` 7, widths, kinds) less the 6
cells proved before; S7 `test/hw/s7/modes.out`.

### Totals

- **Cells: 256 new** (S1 32, S3 12, S4 162, S4b 8, S5 18, S6 24). By origin:
  - 8 are the planned forms round 1 left unproved: the 4 `bts` forms of A-8 (S3) and
    `vpaddd`/`mulx` with a memory source (S5). All 216 planned forms of EXTEND-ABC are now
    proved.
  - 210 are residue cells of EXTEND-ABC §1.7: `bts` W16 2 (S3), the memory-operand family 170
    (S4, S4b), memory-source cells 14 (S5), narrow register cells 24 (S6). Of the 269 residue
    cells, 59 remain (below).
  - 38 belong to operations that only upstream Kraken has, outside the §1.7 form space: the
    32 of S1 and the 6 `btc` cells of S3.
- **(cell, mode) variants: 206 new.** At address size 64: 7 base+index (S2) and 139
  rip-relative or base-less (S7). This closes the whole mode residue of EXTEND-ABC §1.7 (94
  variants: (a) 7 by S2, (b) and (c) 87 by S7) and adds the rip-relative and base-less variants of
  the 14 scalar memory cells of S5 and the 12 bit-count memory cells of S1 (52). At address size
  32: 60 (S7): 21 cells that had no address-size-32 form, with a base register, and the
  base-less form of all 39 scalar address-size-32 cells.
- **Hardware vectors: 12,515** in round 2 (1,399 + 35 + 58 + 1,532 + 432 + 598 + 7,793 + 668),
  each run on the CPU, through Kraken and through the model. Together with round 1's 3,786 the
  extension directories of `test/hw/` hold 16,301. The vectors that do not agree are all of
  known kinds and none is on a proved cell:
  - S4: 96 `-out` vectors of narrow rotates above the count bound, cells excluded for I-6 (90
    MODEL WRONG, 6 agree by coincidence);
  - S6: 392 `shld`/`shrd` W16 vectors at a masked count above 16, where Kraken's result is
    `undefined` (`kraken-undefined`; the cells are not proved);
  - S7: 7 KRAKEN WRONG, each the second-step `ret` after a `jmp [m]` that pushed nothing (`ret`
    is not an S7 form). The CPU stops with SIGSEGV, `si_code` 128 and address 0 (a #GP, as for a
    non-canonical return address), the model faults, and Kraken returns: the I-1a class
    (`test/hw/s7/run.out`, cases `jmp_m_*`; 4 of them at pass 3, 7 after pass 4);
  - S7 pass 2: 30 `gp-I9` (aligned legacy SSE forms at a misaligned operand: CPU #GP, Kraken has
    no step, the model completes; I-9, no exclusion needed).
- **Statements.** No hypothesis was added to `RefinementFor`. The one existing statement that
  changed is the upstream-operation guard `Ext.not_extX_upstream_ops` (with the Boolean
  `upstreamOpB`), narrowed by S1, S3 and S7 to the forms that stay out. S3 moved the vendored
  lean-sail from v6 `c816ea7a` to `main` `e4745c82` (tag v10); no proof changed.
- **Assumption.** S1 introduced a CPU-feature assumption for `S_ext`/`S_extX`: BMI1, LZCNT,
  POPCNT and BMI2 for 26 of its forms, and for its 6 `bsr` forms that a zero source leaves the
  destination unchanged (Stage S1, "CPU-feature assumption"; DESIGN §3.8, §4.4). Whether to keep
  it is an open decision.

### New issues

No new model or Kraken defect was found in round 2.
- I-8 (`bts` in the model, lean-sail v6 `set_slice_int`) is resolved: S3 vendored lean-sail
  `main`, which contains the upstream fix `aa16711`; the three MODEL WRONG vectors of
  `test/hw/extmisc/` now agree, and `bts`/`btc` are proved (`issues/8-model-bts/`).
- I-70 (S7) was a conflict between S7's new bit-count forms and S1's guard, not a defect; closed
  in S7 review round 1 by narrowing the guard (`issues/70-bitcount-anymode-upstream-ops/`).
- The S7 KRAKEN WRONG vectors are the known I-1a class (above). The S4 MODEL WRONG vectors are
  the known I-6, now also shown for 8- and 16-bit rotates on memory and by `imm8` as well as
  `cl`. The S7 `gp-I9` vectors are the known I-9.

### Not done

From the stages' not-done lists, with the estimate the stage gave and the round that did it.

| item | cells or variants | stage | estimate then; outcome |
|---|---|---|---|
| `xchg` r,r and `[m], r`, W8-W64 | 4 + 4 cells | S1 | about a day for r,r; LOCK not examined. Round 3 T1 (no LOCK assumption needed) |
| `rorx shlx shrx sarx` with a memory source | 8 cells | S1 | about a day. Round 3 T2 |
| `vmovaps`, `vmovdqa` | 10 cells | S1 | not started. Round 3 T2; the ymm stores (I-7) round 4 P4 |
| `bts`/`btc` with a memory base, `btc` with a memory source | — | S3 | Round 3 T4 `btc [m], imm8`; `btc [m], r` not in round 3 (I-110, I-111), round 4 P2 at address size 64; `bts [m]` and `btc r, [m]` are not forms (no Kraken AST, no x86 encoding) |
| `shld`/`shrd` W16, register and memory | 4 + 4 cells | S4b, S6 | about a day. Round 3 T4 |
| `movsx`/`movzx`, `mov` W8/W16 r,r, r,imm, r,[m], `cmovcc` W16, `bt` W16, `lea r16`, `push`/`pop` W16 | 4, 4, 2, 1, 2, 1, 2 cells | S6 | about half a day each. Round 3 T3 |
| the 20 `Enc.encX` memory cells at address size 32 | 20 variants | S7 | about a day. Round 3 T2 |
| the 12 bit-count memory cells at address size 32 | 12 + 12 variants | S7 | guarded out. Round 3 T5 |
| the read-modify-write cells of S4 and S4b at the other modes | 170 cells: 340 variants at address size 64, and address size 32 | S4, S4b, S7 | S7's two recipes apply. Round 3 T5 (340 + 340) |
| eip-relative operands | — | S7 | not possible: no Kraken encoding |
| a Kraken step through a headline for the store and read-modify-write forms and the aligned SSE moves at the new modes, and for 11 of the 12 bit counts there | — | S7 | they rest on the classifier tests, `addrAnyProg_encodes` and the vectors |

The §1.7 residue cells that remained, 59, by row (EXTEND-ABC §1.7): one-operand `mul`/`imul` on
memory at W8/W16 (4); 2/3-operand `imul` W16 with a memory source (2); 8- and 16-bit rotates by
`cl`, register and memory (16; I-6); `shld`/`shrd` W16 (8); `movsx` r16 (2); `movzx` r16 and
r64←r8/r16 (4); `mov` W8/W16 (6); `cmovcc` W16 (2); `setcc [m8]` (1); `push`/`pop` (8); `lea r16`
(1); `bt` W16 (2); `bswap r16` (1; Kraken `undefined`); the ymm stores (2; I-7). **Round 3**
proved 34 of them (stage T3 20, stage T4 14); 25 remain ([EXTEND-3.md](EXTEND-3.md), "Round 3 as
integrated"). **Round 4** proved 24 more (stage P1 the other 6 `push`/`pop` cells; stage P4 the
16 rotates by `cl` and the 2 ymm stores, after fixing I-6 and I-7 in the pinned translator);
`bswap r16` remains ([EXTEND-4.md](EXTEND-4.md), "Round 4 as integrated").
