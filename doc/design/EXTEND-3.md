# Extension round 3

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../../README.md).

**Historical record of extension round 3** (2026-12-09 to 2026-12-10). Its design decisions
(the model step with hand-written semantics `xstepM`, the `bsr r32` zero-source idealisation, and
D-K (a) extended to `Manual/`, I-131) are stated in [DESIGN.md](../DESIGN.md) §10.4, §3.8 and §8;
its results in [RESULTS.md](../RESULTS.md). This record keeps, per stage, what landed with its
numbers, the hardware results, the witnesses and what was not done. The proofs themselves are the
Lean files it names; the text before the condensing commit is in git history.

Round 3 works through the Not-done table of [EXTEND-2.md](EXTEND-2.md) ("Round 2 summary").

**Counting rule** (as EXTEND-ABC §1.7 counts): a cell is operation × width × operand kind at
address size 64, with `cmovcc` one cell per width and operand kind. Addressing-mode and
address-size variants of a memory cell are counted separately, as (cell, mode) variants.

Paths: `KR/` = `KrakenRefinement/`, `Sem` = `.lake/packages/Kraken/Kraken/X64/Semantics.lean`,
`Out/` = `vendor/x86isa/Out/`.

## Round 3 as integrated

Integration branch `ext3-int` (base `5267184`): the stages merged in the order T1, T2, T3, T4,
T5, U2. Where the stage sections and the code disagreed, the code was used.

### What each stage proved

| stage | batches (set) | new cells | new (cell, mode) variants | witnesses through a headline | hardware vectors | new issues |
|---|---|---|---|---|---|---|
| T1 | `S_xchg` (`S_A`) | 8: `xchg r, r` and `xchg [m], r` × W8-W64 | 16: the memory cells rip-relative and base-less at address size 64, base register and base-less at address size 32 | `headline_ext_xchgHigh_witness`, `…_xchgMem_…`, `…_xchgRip_…`, `…_xchgA32_…` | 3,697 (`test/hw/t1/`; 1,877 by the stage, 1,820 `set-*` at the integration), all agree | none |
| T2 | `S_vexA`, `S_addrAny32X` (`S_C`) | 18: `vmovaps`/`vmovdqa` 10, `shlx sarx shrx rorx` with a memory source 8 | 34 at address size 32 (S7's 20 `Enc.encX` memory cells and T2's 14, base register or none) | `headline_extX_vexA_witness`, `headline_extX_a32x_witness` | 1,440 (`t2/vec/` 640, `t2/a32/` 800): 0 fail; 174 `gp-I9` and 48 `I-7`, both known | none (I-9 seen in a second handler family) |
| T3 | `S_t3` (`S_A`, 21 disjuncts) | 20 residue cells: `movzx`/`movsx`, `mov` W8/W16, `cmovcc` W16, `bt` W16, `lea r16`, `setcc [m8]`, `push`/`pop r16` | 0 (the byte store from `ah`..`bh` widens S7's cell) | `headline_ext_movHigh_witness`, `…_movsx_…`, `…_movImm_…`, `…_cmov_…` | 1,193 (`t3/` 1,070, `t3/p2/` 72, `t3/p3/` 51), all agree | none |
| T4 | `S_t4Mul`, `S_t4Shxd16`, `S_t4Shxd16M`, `S_t4BtcM` (`S_A`) | 17: one-operand `mul`/`imul` on memory W8/W16 4, `imul r16, [m]` and `imul r16, [m], imm` 2, `shld`/`shrd` W16 register 4 and memory 4, `btc [m], imm8` W16/W32/W64 3 | 0 | `headline_ext_t4Mul_witness`, `…_t4Shxd16_…`, `…_t4Shxd16M_…`, `…_t4BtcM_…` | 914 (`t4/`): 717 agree, 188 `kraken-undefined`, 9 MODEL WRONG probes on `btc [m], r` (not proved) | I-110, I-111 (model) |
| T5 | `S_rmwAny`, `S_rmwAny32`, `S_bitCountAny32` (`S_A`) | 0 | 704: 340 (170 read-modify-write cells × {rip-relative, base-less}) + 340 (the same at address size 32 × {base register, base-less}) + 24 (12 bit counts at address size 32 × {base register, base-less}) | `headline_ext_rmwAny_witness_0`…`_5`, `headline_ext_rmwAny32_witness_0`…`_5`, `headline_ext_bitCountAny32_witness` | 2,700 (`t5/`): 2,698 agree, 2 probes (1 agree, 1 COMMON-MODE: a read of a code byte, outside data memory) | none |
| U2 | `S_D` (new; `S_extM := S_extX ∨ S_D`) | 26 register cells over `xstepM`: 6 legacy (`pshufb`, `palignr`, `pblendw`, three SHA), 7 VEX (`vpsrld` xmm/ymm, `vmovq x, x`, `vmovd`/`vmovq` to and from general registers), 13 EVEX (`vmovdqu32`, `vmovdqa32`, `vprord`, `vpternlogd` at 128/256/512, `vpsrld zmm`) | 0 | `headline_extM_d_witness`, `…_l_…`, `…_e_…` (through `headline_extM`) | 26,154 (`u2/` 26,000, all agree; `u2/align/` 154, 21 differ: I-130) | I-130 (Kraken vs AMD), I-131 (hand code) |

How the counts were checked (each at the integration head):
- T1: `grep -n 'def Xchg\|def S_xchg' KrakenRefinement/Sim/Forms/Xchg.lean
  KrakenRefinement/Sim/Forms/Xchg/*.lean` (four predicates over every width; 4 widths × 2 operand
  kinds);
- T2: `grep -c '=> true' KrakenRefinement/Sim/Forms/VexA.lean` = 18;
  `grep -c '=> true' KrakenRefinement/Sim/Forms/AddrAny32X.lean` = 68, two arms per variant;
- T3: `sed -n '/^def S_t3/,/^$/p' KrakenRefinement/Sim/Forms/T3.lean` lists 21 disjuncts, each
  one cell except `MovStore8R`;
- T4: `grep -c '^def .*B : Instr'` over
  `KrakenRefinement/Sim/Forms/T4/{Classify,ClassifyShxd16,ClassifyShxd16M,ClassifyBtcM}.lean` = 6,
  4, 4, 3;
- T5: `python3 -I test/hw/t5/count.py` (`test/hw/t5/count.out`);
- U2: the 26 rows of the per-form table in `test/hw/u2/run_u2.out`, and the two `awk` commands of
  its section (7 + 19).

**Totals.**
- Cells under `RefinementFor` (`headline_ext`, `headline_extX`): **63 new**. 34 are §1.7
  residue cells (T3 20, T4 14), so the residue goes from 59 to **25**: 8- and 16-bit rotates by
  `cl` (16; I-6), `push imm`, `push [m]`, `pop [m]` at W64 and W16 (6), `bswap r16` (1; Kraken
  `undefined`), the ymm stores (2; I-7). The other 29 belong to operations only upstream Kraken
  has (T1 8, T2 18, T4 3). (Round 4 proved 24 of the 25: the 6 `push`/`pop` cells in stage P1,
  the 16 rotates and the 2 ymm stores in stage P4 after the translator fixes; the residue is now
  `bswap r16` alone. [EXTEND-4.md](EXTEND-4.md), "Round 4 as integrated".)
- Cells under the new `RefinementForM` (`headline_extM`, over `xstepM`): 26 (U2). They are in no
  set of `headline_extX` (`D_not_extX`, `not_extX_u2_ops`).
- (cell, mode) variants: **754 new** (T1 16, T2 34, T5 704).
- Hardware vectors: **36,098** (T1 3,697, T2 1,440, T3 1,193, T4 914, T5 2,700, U2 26,154), each
  run on this CPU (AMD EPYC 9254), through Kraken and through the model (U2: through `xstepM`).
  No vector of a proved cell disagrees.

### Statement changes

Every pre-existing statement is byte-identical except the upstream-operation guard, which the
grown set made false (the round's rules allow exactly this). The changes, all in
`KR/Ext/UpstreamOps.lean` and `KR/Ext/UpstreamOps/Guard.lean`:

- `upstreamOpB` (a `def`): now `!a32ProvedB i && upstreamOpM i`. `upstreamOpM` is the old match
  with `false` arms added for the forms T1, T2, T4 and T5 proved. `a32ProvedB` lists the
  address-size-32 forms of T2 (14 cells) and T5 (12 bit counts), each with no base or a base
  register. `extX_not_upstreamOp`'s statement text is unchanged; its meaning follows `upstreamOpB`.
- `not_extX_upstream_ops`: 22 conjuncts became 32.
  - T5: the four bit-count memory conjuncts `∀ d m, aw ≠ .W64 → ¬ S_extX (.regular aw w (.tzcnt d
    (.mem m)))` (and `lzcnt`, `bsr`, `popcnt`) gained `(aw = .W32 → m.base = some .rip) →`.
  - T4: `∀ m x, ¬ S_extX (.regular aw w (.btc (.mem m) x))` became three conjuncts: a register or
    memory offset; `aw ≠ .W64`; no register base.
  - T1: `∀ d x, ¬ S_extX (.regular aw w (.xchg d x))` became `∀ m x, (aw = .W8 ∨ aw = .W16 ∨ aw =
    .W32 ∧ m.base = some .rip) → ¬ S_extX (.regular aw w (.xchg (.mem m) x))`.
  - T2: the four BMI2 memory conjuncts gained `aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →`;
    the two conjuncts `∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))` (and `vmovdqa`) became ten:
    the ymm stores at every address size, loads and stores at `aw' ≠ .W64` with `aw' ≠ .W32 ∨
    m.base = some .rip` (four), the W512 forms (two) and the memory-to-memory forms (two). No
    lemma checks that the ten cover every form on which `upstreamOpB` is true.
  - Unchanged: the four 8-bit bit-count conjuncts, `btc` with a memory offset, `btc` at 8 bits and
    the four 8/16-bit BMI2 conjuncts.

No hypothesis was added to `RefinementFor`, `R` or any headline. U2 adds statements
(`RefinementForM`, `headline_extX_M`, `headline_extM`) and changes none: `RefinementFor E S →
RefinementForM E S` (`refinementForM_of_refinementFor`).

### New issues

- **I-110** (model, `issues/110-model-btc-bitstring-width/`): `btc [m], r` reads and writes the
  one byte that holds the bit; the CPU and Kraken access the operand-size word. A word that
  straddles into an unmapped page faults on the CPU and in Kraken but not in the model (6 vectors).
- **I-111** (model, `issues/111-model-btc-addr32-wrap/`): `btc [m], r` at address size 32 does not
  wrap the bit address at 2^32; the CPU and Kraken do (3 vectors where the model faults and the
  others complete). The simulation of this form at address size 32 is false.
- **I-130** (Kraken vs AMD, `issues/130-kraken-sha-align-amd/`): Kraken raises #GP for a misaligned
  SHA memory source, as the Intel SDM's Type 4 class says; this Zen 4 CPU completes (21 of 154
  alignment cases). Kraken is the stricter side; memory forms are not proved.
- **I-131** (hand-written semantics, `issues/131-manual-osxsave-xcr0/`): the VEX/EVEX handlers of
  `Manual/` omit the #UD for CR4.OSXSAVE = 0 or XCR0 not enabling the state, and `R` pinned
  OSXSAVE = 0 and XCR0 = 0, so the 20 VEX/EVEX cells of `S_D` were proved in states where the SDM
  and a CPU raise #UD (`osxsave_gap`). Accepted for round 3 as an extension of decision D-K (a);
  closed in round 4 stage S (pin CR4.OSXSAVE = 1, XCR0 = `0x2E7`, `faultM` models the #UD;
  EXTEND-4.md).

No Kraken defect was found: I-130 is a difference between Kraken (which follows the SDM) and this
CPU, on the safe side.

### Integration hand fixes

The union merge concatenates conflict hunks, earlier stage first. Hand fixes (`47a82b7`,
`d0a2ba6`, the T5 merge `99ccace`); no `maxHeartbeats` option was added:
- `upstreamOpM` combines the `false` arms of T1, T2, T4 and T5 under one `=> false`. T5's 24
  address-size-32 bit-count arms went into `a32ProvedB`: as arms of `upstreamOpM` they made the
  `simp [upstreamOpB]` proofs of `KR/Ext/UpstreamOps.lean` exceed the heartbeat limit.
- `ext_not_vex` (`KR/Ext/SetX.lean`) is split into one lemma per batch (`notVex_<batch>`, tactic
  `not_vex_guard`); one proof over all of `S_ext` ran out of heartbeats. `splitOrHyps` and
  `upstream_cases` moved from `Guard.lean` to `SetX.lean`. Statement unchanged.
- `not_extX_upstream_ops` is assembled from helper lemmas (`not_extX_bitcount_out`,
  `not_extX_xchg_out`, T2's `not_extX_bmi2_mem_aw`, `not_extX_vmova_out`, T4's three
  `btc_mem_*_not_extX`); `A_not_upstreamOp`'s lemma list closes once after every stage's lemma.

### Known gaps

- **T3 step coverage.** 4 of the 21 disjuncts of `S_t3` have a Kraken step through
  `headline_ext` (`NarrowMovRR .W8`, `Movsx8R16`, `NarrowMovRI .W8`, `Cmov16RR`; all register
  forms). The other 17 rest on `t3Image_check`, the `*_instrEffect` lemmas and the hardware
  vectors.
- **T4: `btc [m], r` is not proved** (3 cells at address size 64): the proof needs a lemma that
  the model's one-byte store (I-110) equals Kraken's operand-size store of the toggled word. At
  address size 32 the form is false (I-111). Its encoder arm is checked only by G-enc (DESIGN
  §4.3). (Proved in round 4, EXTEND-4 Stage P2: `S_p2BtcMR`, address size 64 with a register
  base; address size 32 stays out for I-111.)
- **T1 flags (closed at the integration).** Of the stage's 1,877 vectors only the 57 `flags`
  vectors started with set flags. The integration added the family `set-*` to
  `test/hw/t1/gen.py`: the other 1,820 again with CF ZF SF OF = 1111. Rerun (`run.sh WORKDIR 12`,
  3 min 19 s): 3,697 of 3,697 agree (`test/hw/t1/run.out`); the self-test catches 366 of 366
  store, 3,503 of 3,503 register and 3,697 of 3,697 flag mutations (`mutate.out`).
- **I-131** (above): closed in round 4 stage S.
- **`bsr r32` with a zero source on Intel CPUs** (DESIGN §3.8, named idealisation): the theorem
  assumes the destination is unchanged, as AMD documents. (Round 4 stage F's
  `test/hw/intel-probe/` was run on an Intel Core i7-12650H on 2026-12-11: unchanged there too.)
- From the stages' Not-done lists: `push imm`/`push [m]`/`pop [m]` at W64 and W16 (6 cells;
  proved in round 4 Stage P1, the memory forms also at address size 32); T3's memory forms at
  address size 32 (variants); the ymm stores (I-7; proved in round 4 Stage P4); address size 16
  everywhere; U2's memory operands (estimate 2-3 days; the 31 memory cells Kraken has proved at
  address size 64 in round 4 Stage P3); eip-relative operands (no Kraken encoding).

### Integration checks

- Statements: two scripts outside the repository compare, at `5267184` and at the integration
  head, (a) the header of every `theorem`, `lemma`, `def`, `abbrev`, `instance`, `structure` and
  `inductive` under `KrakenRefinement/`: 7,513 at the base, of which 2 changed
  (`not_extX_upstream_ops`, `upstreamOpB`) and 1 moved file (`splitOrHyps`); (b) the full
  statements of `headline`, `headline_ext` and `headline_extX`: byte-identical; the bodies of
  `S_xmss`, `S_xmss3a20`, `S_sse`, `S_B`, `S_ext`, `S_extX` identical, and `S_A`, `S_C` the base
  body followed by appended `∨` disjuncts only.
- The gate (`lake build`, `test/headline/Axioms.lean`, `lake build Lockstep3 HwVec ModelSmoke`)
  passes.

## Stage T1 as landed (`S_xchg`)

**Scope.** `xchg` (an upstream Kraken operation, EXTEND-2 stage S1): all 8 cells, `xchg r, r`
and `xchg [m], r` at W8-W64, and the memory cells at every operand S7 covers: 4 cells × 5 modes
= 20 (cell, mode) variants (address size 64: base register, rip-relative, base-less; address size
32: base register, base-less). Batch `S_xchg i := ∃ w, XchgRR w i ∨ XchgMR w i ∨ XchgMRAny w i ∨
XchgMR32Any w i` (`KR/Sim/Forms/Xchg.lean`), appended to `S_A`. `XchgMR` is contained in
`XchgMRAny` and stays so that the set only grows. Operands the encoder refuses are covered only
vacuously through `Encodable`.

**Soundness points.**
- Encodings: `86`/`87 /r` (either field order under `swap`), `90+r` with the accumulator unless
  `noAcc`, `90` and `66 90`; `xchg %eax, %eax` is always `87 c0`, because `90` would not clear the
  upper half of `rax`. `enc_xchg_rr` splits the bytes into these shapes, so every hint is covered.
  Memory: always `86`/`87 /r` (with `67` at address size 32), never `lock`.
- Write order: Kraken writes `d` then `s`, the model the `r/m` field first; `xregs_comm` shows
  the orders agree (different bases commute; equal registers at W16-W64 store the same value; at
  W8 a low and a high byte are disjoint bits).
- Aliasing: when `r` is the base or index of `[m]`, both sides compute the address once from the
  old registers, so load and store hit the same bytes (`sim_storeN_gpr_rip`).
- The dispatcher's only `xchg`-specific fault is #UD for `lock`; alignment checking is off in user
  mode. No hypothesis beyond `InstrSimFor Enc.enc`.

**Classifier and guard.** `xchgB` (`KR/Sim/Forms/Xchg/Classify.lean`, `xchgB_sound`);
`Ext/Xchg.lean` checks `xchgProg` (15 instructions) and `xchgAnyProg` (8) and `xchgB_rejects` (a
`rip` base at address size 32, memory at address size 16, `mov`). `upstreamOpB` gains four `false`
patterns; `xchg_not_upstreamOp` is a four-line proof by cases because `upstream_guard` does not
reach the `Option.map` base of `XchgMR32Any`.

**Witnesses** (laid out at 0x401000; bytes byte-identical to GNU `as`, `xchgImage_check`,
`xchgAnyImage_check`):
- `headline_ext_xchgHigh_witness`: `xchg ah, al`, rax = 0x…3412 gives 0x…1234;
- `headline_ext_xchgMem_witness`: `xchg [rbx], ebx`, rbx = 0x600000, `01 02 03 04` there: stores
  `00 00 60 00`, rbx = 0x04030201;
- `headline_ext_xchgRip_witness`: `xchg [rip + 0x1feff9], rax` (address 0x600000) stores `11 × 8`
  and loads 0x0807060504030201;
- `headline_ext_xchgA32_witness`: `xchg [ebp*1 + 0x600010], rbp` at address size 32 with rbp =
  0xfffffffffffffff0 (the 32-bit sum wraps to 0x600000): stores `f0 ff × 7`, loads
  0x0807060504030201.

**Hardware** (`test/hw/t1/`). 1,877 vectors by the stage, all agree: `rr8` 338, `rr16`/`rr32`/
`rr64` 383 each, `both16`/`32`/`64` 29 each, `rrsp*` 72, `mem*` 100, `alias*` 18, `mode*` 32,
`malias*` 24, `flags` 57. The `rr*`, `rrsp*`, `mem*`, `alias*` and `mode*` families (1,709) ran
before the proofs; `malias*` after pass 2; `flags` and `both*` (144) in the review close-out.
Self-test at the stage: stores 192 of 192, registers 1,777 of 1,777 (the other 100 change no
register), flags 1,877 of 1,877; `hw.py` gained the `reg` mutation. The stored `run.out` now holds
the 3,697-vector rerun ("Known gaps" above).

**Other.** No defect; no issue was opened. No new CPU feature. Encoder unchanged, so no
G-enc rows (S1 already has `xchg` rows in `test/genc/s1/Rows.lean`). Each new file elaborates in
under 3 s; `Ext/UpstreamOps/A.lean` takes 7.2 s (`lake env lean`) and 8.1 s in `lake build`.

**History.** Pass 1 proved `XchgRR` and `XchgMR` with a guard conjunct for the rest; pass 2
appended `XchgMRAny` and `XchgMR32Any` and narrowed the conjunct again (a scratch proof outside
the repository, `old_xchg_guard_false`, derives `False` from pass 1's conjunct).

**Not done.** Nothing of T1's list. Eip-relative operands have no Kraken encoding (S7).

## Stage T2 as landed

**What is proved.** Batch `S_vexA` (`KR/Sim/Forms/VexA.lean`) in `S_C`, 18 new cells
(`grep -c '=> true'` = 18: 4 register-register, 4 load, 2 store, 6 `shxOp`, 2 `rorx`):
- `vmovaps`/`vmovdqa` (upstream Kraken only, EXTEND-ABC §1.6), 10 cells: xmm and ymm
  register-register at every address size (load and store opcodes, VEX2 and VEX3), xmm and ymm
  loads and xmm stores at any address-size-64 operand. The ymm stores stay out (I-7).
- `shlx`/`sarx`/`shrx`/`rorx` with a memory source at 64 and 32 bits, 8 cells, every
  address-size-64 operand.

**Alignment.** Kraken's aligned moves return `.gp_unaligned` on a misaligned address; the model's
handlers (`vendor/x86isa/Out/MoveVex.lean`) check nothing at `rflags.AC = 0` and complete (I-9).
Kraken refusing a step the model takes is allowed by `RefinementFor`, so nothing is excluded.

**Guard.** `upstreamOpB` narrowed by the 18 cells (`vexA_not_upstreamOp`); the six conjuncts of
`not_extX_upstream_ops` that became false were replaced ("Statement changes" above).
`addrAnyX_le_extX` needed `true_or`; statement unchanged.

**Witness** (`KR/Ext/VexAWitness.lean`). `vexAProg` has one instruction per cell;
`headline_extX_vexA_witness` runs `shlx r8, [rip + 0x1feff7], rdx`, `rorx r10d, [rcx*4 + 8],
37`, `vmovaps xmm2, [0x600000]`, `vmovdqa xmm3, xmm2` from rdx = 68, rcx = 0x180000: r8 =
0x8078685F40302810, r10 = 0x48605C50, xmm3 = `aaxXmm2` (values computed independently in Python).

**Hardware** (`test/hw/t2/vec/`, before the proofs; `EmitT2.lean`, S7's `sse_any_hw.c`,
`check_t2.py` with an independent Python restatement). 640 cases: 80 register-register, 224
`vmovaps`/`vmovdqa` memory, 336 BMI2 memory, each memory case at 7 operands and offsets 0, 4,
16, 32. Result `{'agree': 528, 'gp-I9': 84, 'I-7': 28, 'FAIL': 0}`; the self-test makes 556
fail. `gp-I9`: CPU #GP, Kraken `gp_unaligned`, model completes. Every BMI2 memory case agrees.
No new CPU feature (DESIGN §3.8).

### Item 3 (pass 2): the `Enc.encX` memory forms at address size 32

**What is proved.** Batch `S_addrAny32X` (`KR/Sim/Forms/AddrAny32X.lean`) in `S_C` after
`S_vexA`: 34 address-size-32 variants (`67` prefix), each with a base register or none (no
rip-relative operand exists at address size 32): S7's 20 cells of `S_addrAnyX` (SSE moves,
`paddd`, `pshufd`, `vmovups`/`vmovdqu`, `vpaddd`, `mulx`) and T2's 14 memory cells. Variants, not
new cells. `grep -c '=> true'` = 68, two arms per variant.

**Recipe** (cited by `test/hw/t2/tools/conv32.py`). The handlers read their operand at
`p4 = (adr == 67)`; everything else is the address-size-64 proof. `test/hw/t2/tools/twin67.py`
generates the `67` twins of the address-size-64 lemmas (`KR/Model/Lib/Vec67Vex.lean`,
`KR/Model/Lib/Sse67.lean`, with the prefix scans for `67 F3`); decode is `decode_vex_m67`,
`decode_sse_m67`, `rorxMem_front32`; the effective address is S7's `operand_any32` against
`krAddrAny32`. With no rip-relative operand the immediate's length does not move the address
(`effective_addr_nib`). `conv32.py` drafts each form file from its address-size-64 file; the
drafts were finished by hand.

**Guard.** `upstreamOpB` became `!a32ProvedB i && upstreamOpM i` (as arms of the one match the 14
× 2 patterns pushed the `simp [upstreamOpB]` proofs over the heartbeat limit). Eight conjuncts
gained `aw ≠ .W32 ∨ m.base = some .rip`; four more name the W512 and memory-to-memory
`vmovaps`/`vmovdqa` forms that pass 1's replacement no longer named.

**Witness.** `headline_extX_a32x_witness`: `shlx r8, [ecx*4], rdx`; `rorx r10d, [esi + 8], 37`;
`vmovaps xmm2, [0x600000]`; `movdqu xmm3, [esi]`, from rcx = 0xFFFFFFFF00180000, rsi =
0x5A5A5A5A00600000 (garbage upper halves), rdx = 68: r8 = 0x8078685F40302810, r10 = 0x48605C50,
xmm2 and xmm3 `aaxXmm2`.

**Hardware** (`test/hw/t2/a32/`, before the proofs). 40 form rows × 5 operands (including a wrap
past 2^32) × 4 offsets = 800. Result `{'agree': 690, 'gp-I9': 90, 'I-7': 20, 'FAIL': 0}`; the
self-test makes 710 fail. The VEX aligned moves are a second handler family with the I-9
behaviour (recorded under I-9). Neither T2 run compares `rflags`, so that the BMI2 memory forms
keep the flags is proved against the model but not observed on the CPU.

**Not done.** The ymm stores of `vmovaps`/`vmovdqa` (and `vmovups`/`vmovdqu`), I-7; address size
16 and the 8/16-bit BMI2 forms (no encoding; guarded). No new issue.

## Stage T3 as landed

**Scope.** The narrow and small register forms S6 did not do (EXTEND-2, "Not done") and
neighbouring §1.7 residue cells. Batch `S_t3` (`KR/Sim/Forms/T3.lean`) in `S_A`, a `def` with 21
disjuncts (pass 1: 9, pass 2: 12 appended):

| Predicate | Form | Encoding (`Enc.enc`) |
|---|---|---|
| `Movzx8R64`, `Movzx16R64` | `movzx r64, r8` / `r64, r16`, any address size | `REX.W [REX.R/B] 0F B6/B7 /r` |
| `Movzx8R16`, `Movsx8R16` | `movzx`/`movsx r16, r8`, `ah`..`bh` included | `66 [REX] 0F B6/BE /r` |
| `NarrowMovRR .W8`, `.W16` | `mov r, r` at 8 (with `ah`..`bh`) and 16 bits | `[66] [REX] 88/89 /r`; `swap` `8A/8B` |
| `NarrowMovLoad .W8`, `.W16` | `mov r, [b + ix + e]`, address size 64 | `[66] [REX] 8A/8B /r` |
| `Cmov16RR` | `cmovcc r16, r16`, 16 conditions | `66 [REX] 0F 40+cc /r` |
| `NarrowMovRI .W8`, `.W16` (pass 2) | `mov r, imm`, any address size | `B0+r ib`, `66 [REX] B8+r iw` |
| `Movzx8M16`, `Movsx8M16` (pass 2) | `movzx`/`movsx r16, byte [m]`, any address-size-64 operand | `66 [REX] 0F B6/BE /r` |
| `Cmov16M` (pass 2) | `cmovcc r16, word [m]` | `66 [REX] 0F 40+cc /r` |
| `Bt.BtRR16`, `Bt.BtRI16` (pass 2) | `bt r16, r16`, `bt r16, imm8` | `66 [REX] 0F A3 /r`, `0F BA /4 ib` |
| `Lea16` (pass 2) | `lea r16, m` | `66 [REX] 8D /r` |
| `SetccM` (pass 2) | `setcc byte [m]` | `[REX] 0F 90+cc /0` |
| `Push16`, `Pop16` (pass 2) | `push r16`, `pop r16` (`pop sp` excluded, as `pop rsp` is) | `66 [41] 50+r`, `58+r` |
| `MovStore8R` (pass 2) | `mov byte [m], r8`, `ah`..`bh` included (widens S7's `MovStore8Any`; not a new cell) | `[REX] 88 /r` |

**Counts.** 20 new cells (pass 1: 9, pass 2: 11). This finishes the §1.7 rows `movsx` r16 (2 of
2), `movzx` (4 of 4), `mov` W8/W16 (6 of 6), `cmovcc` W16 (2 of 2), `setcc [m8]`, `lea r16`, `bt`
W16 (2 of 2), and 2 of the 8 `push`/`pop` cells. The residue goes from 59 to 39.

**Witnesses** (`Ext/T3Witness.lean`, a 22-instruction image GNU `as --64` also emits):
`headline_ext_movHigh_witness` (`mov ah, bl`), `headline_ext_movsx_witness` (`movsx cx, dh`, dh
= 0x80), `headline_ext_movImm_witness` (`mov ah, 0x80`: rax 0x1111111111111111 becomes
0x1111111111118011), `headline_ext_cmov_witness` (review round 1; `cmovne r10w, dx`, zf clear:
r10 0x5555555555555555 becomes 0x5555555555551234). `t3_start_R` builds only states with empty
data memory, so no load, store, push or pop is stepped (the gap S7 also records).

**Hardware.** `test/hw/t3/` (written before the pass-1 proofs): 1,070 vectors, all agree, per
form `mov r,r` 55 + 30, `mov r,[m]` 38 + 21, `movzx`/`movsx r16` 60 + 60, `movzx r64` 36 + 30,
`cmov r16` 176, `movzx`/`movsx r16, [m8]` 9 + 9, `mov r, imm` 36 + 42, `cmovcc r16, [m]` 145,
`bt r16, r16` 82, `bt r16, imm8` 64, `lea r16` 36, `setcc [m8]` 129, `push`/`pop r16` 6 + 6.
`t3/p2/`: 72 (rip-relative, absolute, base-less modes), all agree. `t3/p3/`: 51 (`mov byte [m],
r8` 29, `setcc [m8]` 12, `lea r16` 10), all agree; written after the `MovStore8R` proof, in the
same commit (0399091). No T3 vector stores through a rip-relative or absolute operand; those
modes of `SetccM` and `MovStore8R` rest on S7's mode lemmas and vectors.

**Other.** No disagreement, no issue. Encoder, model and Kraken unchanged (no G-enc rows); no new
CPU feature.

**Not done.**
- The other 6 `push`/`pop` cells (`push imm`, `push [m]`, `pop [m]` at W64 and W16). (Proved in
  round 4, EXTEND-4 Stage P1: `S_p1`, and `S_p1a32` at address size 32.)
- The memory forms at address size 32 (mode variants, not cells).
- `mov byte [m], ah` with a REX-requiring operand has no encoding, so it is not a gap.

## Stage T4 as landed

**Scope asked.** (1) One-operand `mul`/`imul` on memory at W8/W16 and `imul` at W16 with a
memory source (6 cells); (2) `shld`/`shrd` at W16, register and memory, by imm8 and `cl` (8);
(3) `btc` with a memory destination, and `bts` with a memory base and `btc` with a memory source
if Kraken has them.

**Landed: 17 cells in `S_A`.** Every memory cell has one addressing variant: a register base at
address size 64, with or without an index (S5's operand).

| batch | cells | encodings |
|---|---|---|
| `S_t4Mul` (pass 1) | `mul`/`imul byte [m]`, `mul`/`imul word [m]`, `imul r16, word [m]`, `imul r16, word [m], imm` (6) | `[REX] F6 /4 /5`, `66 [REX] F7 /4 /5`, `66 0F AF`, `66 6B ib` / `69 iw` |
| `S_t4Shxd16` (pass 2) | `shld`/`shrd r16, r16` by imm8 and `cl` (4) | `66 [REX] 0F A4/A5/AC/AD` |
| `S_t4Shxd16M` (pass 3) | `shld`/`shrd word [m], r16` by imm8 and `cl` (4) | same |
| `S_t4BtcM` (pass 3) | `btc word/dword/qword [m], imm8` (3) | `[66] [REX.W] 0F BA /7 ib` |

**Count above 16.** For `shld`/`shrd` W16 the count splits into 0, 1, 2..16 and 17..31 (masked).
Above 16 Kraken's status and value are `undefined` (read as "every status and value"), and the
proof instantiates them with the six flags the model writes and the low word of its `undef_read`
draw.

**Guard.** `btc` is an upstream operation, so `upstreamOpB` gains three `false` arms and the
conjunct `∀ m x, ¬ S_extX (.btc (.mem m) x)` is replaced by `btc_mem_reg_not_extX`,
`btc_mem_aw_not_extX`, `btc_mem_nobase_not_extX`. `S_t4Mul` admits no upstream operation.

**Witnesses** (values computed independently in Python, bytes equal to GNU `as`):
- `headline_ext_t4Mul_witness`: a Kraken run through all seven directives of `t4MulProg`, every
  cell at least once.
- `headline_ext_t4Shxd16_witness`: `shld ax, cx, 4`, `shld dx, si, cl`, `shrd bx, dx, cl`, `shrd
  r9w, r10w, 20` (the last above 16, so any value).
- `headline_ext_t4Shxd16M_witness`: `shld word [rsi], cx, 4`, `shld word [rsi + 2], dx, cl`, `shrd
  word [rsi + r8*2 + 2], bx, cl`, `shrd word [rsi + 6], r10w, 20` from `34 12 78 56 bc 9a f0 de`,
  cl = 0x21 (masked to 1): stores 0x234A, 0xACF1, 0x4D5E, then any word at 0x600006.
- `headline_ext_t4BtcM_witness`: `btc word [rsi], 3`, `btc dword [rsi + 4], 33`, `btc qword [rsi +
  r8*8], 255` from `34 12 00 00 ef cd ab 89 ef cd ab 89 67 45 23 01`: stores 0x123C, 0x89ABCDED,
  0x8123456789ABCDEF (bits 3, 1, 63; GNU `as` rejects `-1` as the imm8, hence 255).
The independent values and assembler output of the four witnesses are described in
`test/hw/t4/WITNESSES.md`.

**Encoder.** `Enc.btcAnyOp` now also emits `btc [m], r` (`0F BB /r`) and `btc [m], imm8` (`0F BA
/7 ib`), needed for the hardware vectors of part (3); register forms are unchanged. The `btc [m],
r` arm emits a form in no instruction set and is checked only by G-enc (DESIGN §4.3).
`test/genc/t4/`: 3,630 rows, 3,564 equal to GNU as and to LLVM MC, 33 cause F4 (absolute address
at address size 32), 33 not encoded (`64(%rip)` without a label), 0 differ
(`doc/evidence/genc.md`, "Stage T4").

**Hardware** (`test/hw/t4/`, `run.sh WORKDIR 12`): 914 vectors.
- Proved cells agree: `mulm8`, `imulm8`, `mulm16`, `imulm16` 28 each, `imul16rm` 23, `imul16rmi`
  40, plus a page-fault probe per one-operand cell (all sides fault).
- `shld`/`shrd` W16 (4 × 134): 87 agree each; 47 each above count 16 are `kraken-undefined`, the
  model's `undef_read` value equal to the CPU off the undefined bits.
- `btc [m], imm8`: 26 agree at each width, plus a heap-end probe each.
- `btc [m], r`: 98 agree (offsets up to ±2^34 bits); 6 MODEL WRONG probes (I-110), 6 more agree.
  At address size 32: 5 agree, 3 MODEL WRONG (I-111).
- Self-test: stores 301 of 301, flags 772 of 772. No vector shows a Kraken defect.
- The model's outcome on the nine probes, by Lean evaluation, is in `test/hw/t4/issues/i110.out`
  and `i111.out`.

**Model defects found** (both in `btc [m], r`, both by reading the Sail translation): I-110 and
I-111 ("New issues" above).

**Not done** (17 of the 20 planned cells landed):
- `btc [m], r` at W16/W32/W64, address size 64: the proof needs the lemma above (I-110). (Proved
  in round 4, EXTEND-4 Stage P2: `S_p2BtcMR`, with a register base; the lemma is
  `Model.P2.wrN_one_btc`.)
- `bts` with a memory base and `btc` with a memory source are not forms: Kraken's `bt`/`bts`
  take a register base, and x86 has no `btc r, m`.
- `btc [m], r`, `btc [m]` at address size 32 or without a register base, and `btc byte [m]` stay
  outside every set.

## Stage T5 as landed (`S_rmwAny`, `S_rmwAny32`, `S_bitCountAny32`)

Three items, all landed: (1) the read-modify-write cells of S4 and S4b at the other
address-size-64 modes, rip-relative and base-less (pass 1, `S_rmwAny`); (2) the same cells at
address size 32 with any operand (pass 2, `S_rmwAny32`); (3) the 12 bit-count memory cells at
address size 32 (pass 3, `S_bitCountAny32`). Hardware in `test/hw/t5/`, all agree. The one
statement change is pass 3's guard narrowing.

### What is proved

**Pass 1, `S_rmwAny`** (`Sim/Forms/RmwAny.lean`), six sub-batches, each over any `mA : AddrExpr`
at address size 64 (base + optional index, rip-relative, absolute, index-only):

| sub-batch | predicates (`Sim/Forms/RmwAny/`) | S4/S4b original | cells |
|---|---|---|---|
| `S_rmwAluAny` | `BopMRAny`, `BopRMAny`, `BopMIAny` | `S_rmwAlu` | 80 |
| `S_rmwCarryAny` | `CopMRAny`, `CopRMAny`, `CopMIAny` | `S_rmwCarry` | 24 |
| `S_rmwUnaryAny` | `UopMAny` | `S_rmwUnary` | 16 |
| `S_rmwShiftAny` | `SopMAny`, W32/W64 | `S_rmwShift` | 28 |
| `S_rmwShiftNAny` | `SopMNAny`, W8/W16, with S4's `NCount` | `S_rmwShiftN` | 20 |
| `S_rmwShxdAny` | `ShxdMAny`, W32/W64 | `S_rmwShxd` | 8 |

The predicates admit unencodable shapes (a `rip` base with an index, an `rsp` index), closed by
contradiction from the failed encoding (`ff_gshape`). The narrow rotates keep S4's count side
condition (I-6). `rmwAnyProg` (180 instructions, all 176 cells) is checked by kernel evaluation
(`rmwAnyProg_classified`, `rmwAnyProg_encodes`, `rmwAnyB_rejects`).

**How.** S7's recipe ("How to extend a memory form to all modes") applied to S4: Kraken's load
and store use the one address `kAny` (`krAddrAny`); the model's immediate forms need `_k` twins
that take the effective address at the immediate count the handler passes (it matters only for a
rip-relative operand). The proofs are S4's, transformed by the scripts in `test/hw/t5/tools/`
(`anyify.py`, `encfix.py`, `ktwin.py`, `proofany.py`, later `mk67.py`, `enc32.py`, `sim32.py`,
`norip32.py`, `batch32.py`, `bc67.py`, `bc32sim.py`), with a few hand edits; they are a record of
how the files were made, not meant to be rerun in place.

### Shared files (all edits are appends)

Each pass appended one import and one disjunct to `S_A` in `Ext/Set.lean`, one `exact` to
`instrSim_A` in `HeadlineExt.lean`, one lemma to the `upstream_cases` list of `A_not_upstreamOp`
(`Ext/UpstreamOps/A.lean`), check lines to `test/headline/Axioms.lean` (45, 46 and 64) and the
root import. Pass 3 also edited `Guard.lean` and `UpstreamOps.lean` (below).

### Counts (EXTEND-ABC §1.7)

`python3 -I test/hw/t5/count.py` (`count.out`, read from the programs the classifiers check):
- pass 1: 176 cells (ALU 80, carry 24, unary 16, group 2 W32/W64 28, W8/W16 20, `shld`/`shrd`
  8), none new; 6 were already at every address-size-64 operand in S7's `S_addrAny`, so **340 new
  variants** (170 × {rip-relative, base-less});
- pass 2: the same 176 at address size 32; 6 of them were in `S_addrAny`, so **340 new variants**
  (170 × {base register, base-less});
- pass 3: 12 cells (4 operations × 64, 32, 16 bits), **24 new variants**.
This closes EXTEND-2's Not-done row "the read-modify-write cells of S4 and S4b at the other
modes" and its bit-count row.

### Hardware vectors (`test/hw/t5/`, written before the proofs)

2,700 cases (`gen.py`, run through the s4 tooling). Modes: address size 64 `rip` (the GOT slot
through `F@GOTPCREL(%rip)`), `abs`, `ix1`, `ix8x`, `ix2x`; address size 32 `a32b`, `a32i`,
`a32n`, `a32x` (the 32-bit wrap) and `a32xx` (the upper half of r13 dropped).
- **2,698 of 2,698 `-in` cases agree**: every cell at every mode (176 per address-size-64 mode,
  188 per address-size-32 mode). The address-size-32 rows: 1,322 read-modify-write vectors
  (`alu` 700, `sh` 462, `shd` 80, `un` 80) and 60 bit-count vectors, including the 32-bit wrap and
  a dropped upper half; rerun in pass 3, `run.out` reproduced.
- Two `ripc` probes (`end(%rip)`, the byte after the instruction): `addl $5, end(%rip)` faults
  on all sides (agree); `cmpl $5, end(%rip)`: the CPU reads the code byte, the model and Kraken
  refuse (COMMON-MODE: code bytes are not data memory, `CodeDisjoint`; same kind as the
  page-granularity vector of `doc/evidence/hw-model.md`).
- Self-test: stores 1,792 of 1,792, flags 2,698 of 2,698.

### Witness through `headline_ext` (`Ext/RmwAnyWitness.lean`)

Each witness program has one directive per family, every operand addressing 0x600000 (holding
`01 00 00 00`), bytes equal to GNU `as`; each step stores 6, 6, -1, 8, 8 and 0x10 for every
choice of the undefined flags.
- `headline_ext_rmwAny_witness_0` … `_5` (45 bytes): `add dword [rip + 0x1feffa], eax`; `adc
  dword [0x600000], 5`; `neg dword [rcx*8 + 0x10]`; `shl dword [rip + 0x1fefe4], 3`; `rol byte
  [r13*4 - 8], 3`; `shld dword [rip + 0x1fefd3], eax, 4`.
- `headline_ext_rmwAny32_witness_0` … `_5` (`Ext/RmwAny32Witness.lean`, 42 bytes, address size
  32): `add dword [ebx - 0x10], eax` (rbx = 0xffffffff00600010); `adc dword [0x600000], 5`; `neg
  dword [ecx*8 + 0x10]` (rcx = 0x1000bfffe; the 64-bit sum 0x800600000 wraps); `shl dword [esi +
  edi*2 + 4], 3`; `rol byte [r13d*4 - 8], 3`; `shld dword [ebx], eax, 4`.
- `headline_ext_bitCountAny32_witness` (`Ext/BitCount32Witness.lean`, 38 bytes): `tzcnt rax,
  [ebx - 0x10]` (rbx = 0xffffffff00600011, count 1); `lzcnt edx, [0x600004]` (0x88078685, count
  0); `popcnt si, [ecx*8 + 0x10]` (rcx = 0x1000bffff, wraps; 0x8a09, 5); `bsr r9, [r13d*4 - 8]`
  (r13 = 0xffffffff00180002; 0x88078685f4030281, 63).

### Pass 2: item 2, the same cells at address size 32 (`S_rmwAny32`)

`BopMRAny32` … `ShxdMAny32` (`Sim/Forms/RmwAny32/`), any operand with `mA.base ≠ some .rip`. A
`rip` base at address size 32 has no Kraken encoding (`ff_gshape32`, checked by
`rmwAny32_rip_unencodable`), so the conjunct removes no encodable instruction. The predicates
still admit an `rsp` index, closed from the failed encoding as in pass 1. The model's `_67` twins
take `adr = 67` (the effective address is the 64-bit sum truncated to 32 bits); Kraken uses
`krAddrAny32`. No existing statement changed.

### Pass 3: item 3, the 12 bit-count memory cells at address size 32 (`S_bitCountAny32`)

`TzcntRM64Any32` … `BsrRM16Any32` (`Sim/Forms/BitCount32/Forms.lean`), encoded `67 [66] [F3]
[REX] 0F op`, any operand but `rip` (`bitCountAny32_rip_unencodable`). **Guard narrowed**: the
four bit-count conjuncts of `not_extX_upstream_ops` gained `(aw = .W32 → m.base = some .rip) →`
(a scratch proof outside the repository, `old_tzcnt_guard_false`, derives `False` from the old
one with `tzcnt rax, [rbx]` at address size 32); `upstreamOpB` stops flagging the twelve cells
with a base register or none (24 patterns). A first attempt put four `rip` patterns at the top of
`upstreamOpB`; `simp [upstreamOpB]` then ran out of heartbeats. Two docstrings that said these
forms stay out were corrected.

### Not done

Nothing of T5's three items. No new issue: the hardware run found no disagreement.

## Stage U2 as landed (hand-written SDM semantics)

**Why.** The x86isa model has no semantics for `pshufb`, `palignr`, `pblendw`, the SHA
instructions (the two-byte decoder sends `0F 38`/`0F 3A` to an `x86_model_error`), VEX
`vmovd`/`vmovq` and `vpsrld` by an immediate ("Opcode Unimplemented in x86isa!"), and every EVEX
instruction. U2 writes their semantics by hand from the Intel SDM, compares it four ways, and adds
a step that uses it where the model fails. The vendored model is not edited.

### What landed

| file | content |
|---|---|
| `KR/Manual/Sdm.lean` | The data part of each instruction's SDM Operation section, statement by statement, with its pseudocode quoted (felixcloutier.com, the December 2023 SDM; SHA Σ0, Σ1, σ0, σ1, Ch, Maj from FIPS 180-4 §4.1.2). |
| `KR/Manual/Decode.lean` | `decodeM`: the intercepted byte patterns (below). |
| `KR/Manual/Exec.lean` | `execM pc d`: the faults, the data operation (legacy: bits 511:128 kept; VEX/EVEX: bits above the width cleared; a 32-bit general-register destination zero-extended), then `rip := pc + length`. |
| `KR/Manual/Step.lean` | `interceptM`, `manualStep`, `xstepM σ := match xstep σ with some σ' => some σ' | none => manualStep σ`, `runNM`, `runNM_of_runN`. |
| `KR/Manual/Statement.lean` | `StepSimForM`, `RefinementForM`, `InstrSimForM`, `refinementForM_of_refinementFor`, the reduction lemmas. |
| `KR/Manual/Agree.lean` | Kraken's data operations equal the transcription for every input. |
| `KR/HeadlineExtM.lean` | `headline_extX_M`, `headline_extM : RefinementForM Enc.encX S_extM`, `headline_extX_M_of_extM`. |
| `KR/Manual/SetD.lean` | `S_D`, `S_extM := S_extX ∨ S_D`, `instrSimM_D`, `dB` (`dB_sound`), `D_not_extX`. |
| `KR/Manual/Sim/*.lean`, `Witness*.lean` | The per-form simulations over `xstepM` and the three witnesses. |
| `KR/Ext/UpstreamOps/U2.lean` | `not_extX_u2_ops`: no instruction of `S_extX` has one of the 14 operations. |
| `KR/Encoder/Vex.lean` | `u2Forms`: encoder arms for the 26 register forms (`subps`/`addps` stay `none`). |

**Design choice.** `xstepM` runs the model first and the manual semantics only where the model
fails on an intercepted pattern (rejected: intercept first, which would let a manual handler
override a model step and change the meaning of existing statements). Hence `RefinementFor E S →
RefinementForM E S`. `git diff 5267184 -- KrakenRefinement.lean KrakenRefinement | grep '^-' |
grep -v '^---'` prints only the three lines of the old `avxForms` `none` arm.

### The intercepted patterns (register operands only, ModRM.mod = 11)

| encoding | bytes | operation (`MOp`) | forms |
|---|---|---|---|
| legacy | `66 [REX 40-47] 0F 38 00 /r` | `pshufb` | xmm, xmm |
| legacy | `66 [REX] 0F 3A 0F /r ib` | `palignr` | xmm, xmm, imm8 |
| legacy | `66 [REX] 0F 3A 0E /r ib` | `pblendw` | xmm, xmm, imm8 |
| legacy | `[REX] 0F 38 CB /r` | `sha256rnds2` (implicit xmm0) | xmm, xmm |
| legacy | `[REX] 0F 38 CC /r`, `CD /r` | `sha256msg1`, `sha256msg2` | xmm, xmm |
| VEX | `VEX.128.66.0F.W0/W1 6E /r`, vvvv = 1111 | `vmovd`/`vmovq` xmm ← r32/r64 | 2 |
| VEX | `VEX.128.66.0F.W0/W1 7E /r`, vvvv = 1111 | `vmovd`/`vmovq` r32/r64 ← xmm | 2 |
| VEX | `VEX.128.F3.0F.W0 7E /r` and `VEX.128.66.0F.W0 D6 /r`, vvvv = 1111 | `vmovq` xmm ← xmm | 1 |
| VEX | `VEX.128/256.66.0F.W0 72 /2 ib` | `vpsrld` xmm/ymm by imm8 (destination in vvvv) | 2 |
| EVEX | `EVEX.128/256/512.F3.0F.W0 6F`/`7F /r` | `vmovdqu32` | 3 |
| EVEX | `EVEX.128/256/512.66.0F.W0 6F`/`7F /r` | `vmovdqa32` | 3 |
| EVEX | `EVEX.128/256/512.66.0F.W0 72 /0 ib` | `vprord` | 3 |
| EVEX | `EVEX.512.66.0F.W0 72 /2 ib` | `vpsrld` zmm | 1 |
| EVEX | `EVEX.128/256/512.66.0F3A.W0 25 /r ib` | `vpternlogd` | 3 |

26 cells (operation × width × operand kind): 6 legacy, 7 VEX, 13 EVEX. Count: the 26 rows of the
per-form table in `test/hw/u2/run_u2.out` (`awk '/^form/{f=1;next} /^TOTAL/{f=0} f'
test/hw/u2/run_u2.out | wc -l`). C4 VEX requires map `0F` and X̄ = 1; EVEX requires P0[3:2] =
00, P1[2] = 1, z = 0, b = 0, aaa = 000, L'L ≠ 11, W = 0, and vvvv = 1111 with V' = 1 where vvvv
encodes no register. Anything else, including every memory operand, falls through to the model,
whose step fails. `test/u2/Guards.lean` checks 9 positive and 16 negative byte strings.

**Faults.** Legacy (Type 4): #NM if CR0.TS; #UD if CR0.EM, CR4.OSFXSR = 0 or the CPUID flag is 0.
VEX/EVEX: #NM if CR0.TS; #UD if the CPUID flag is 0. The CPUID flags come from the model's
`feature_flags_fn`, which reports every feature. The VEX/EVEX #UD for CR4.OSXSAVE = 0 or XCR0 was
not modelled at this stage (I-131; closed in round 4 stage S).

### Comparisons

- **(a) Transcription.** Every function quotes its SDM pseudocode. Disclosure: Kraken's helper
  definitions (`Semantics.lean` lines 186-300) had been read before, so (a) is not independent of
  Kraken; (b) is.
- **(b) Independent reference.** A separate agent wrote a Python reference from the SDM rev 093
  PDF (outside the repository) without seeing the Lean; the handlers were committed (f478760)
  before it was read. `test/u2/ref/run.sh`: 33 operations × 10,000 cases = 330,000, 0
  disagreements (`test/u2/ref/run.out`, including every other register, rflags and rip); self-test
  33 of 33. The reference's 15 ambiguity notes that concern intercepted forms agree with the Lean
  reading (SHA `+` modulo 2^32; SHA upper bits kept; 7F with a register destination is the copy
  form; 32-bit destination zero-extended; `vpsrld` by ≥ 32 gives 0; rotate count modulo 32).
- **(c) Hardware.** `test/hw/u2/run_u2.sh` (AMD EPYC 9254): 1,000 cases per form, 26,000 in all,
  random zmm0-31 and general registers, the first 256 of each immediate form sweeping every
  immediate, `swap` and `vex3` hints mixed in. CPU = Kraken (full register file), the CPU keeps
  the six status flags (review round 1), `xstepM` reaches Kraken's registers, and the model alone
  fails: 26,000 of 26,000 on all four. Self-test: 24,740 of 26,000 differ without the instruction
  (the rest are no-ops on their inputs). `test/hw/u2/align/run_align.out`: 154 memory-form cases,
  Kraken = CPU on 133; the 21 misaligned SHA cases differ (I-130).
- **(d) SHA-256 known answers.** `test/u2/sha/ShaKat.lean` computes SHA-256 with only the
  transcribed instructions and a dword `paddd`, and checks "abc", the 448-bit message, the empty
  message and one million 'a' by `#guard`; the same sequence in C on this CPU (`sha_hw.out`): all
  four right.
- **(e) Proof.** `Manual/Agree.lean`: `shuffleBytes_eq_pshufb128`, `alignBytes_eq_palignr128`,
  `blendWords_eq_pblendw128`, `rounds2_eq`, `msg1_eq`, `msg2_eq`, and at every width `prord_eq`,
  `psrld_eq`, `ternaryLogic_eq_pternlogd`.

**Encoder.** `test/genc/u2/`: 2,009 rows; GNU as 2.42 and LLVM MC agree on 2,000 under the row's
hint (192 `swap` rows of `vmovdqu32`/`vmovdqa32` byte-equal to the encoder's `7F` bytes), and the 9
control rows are `enc-none,asm-accepts` by design. The first run found that both assemblers write
`vmovq xmm, xmm` as `66 0F D6` when only that form fits the two-byte VEX prefix; the encoder now
does the same, and `D6` was added to the intercepted patterns (after reading the reference,
prompted by G-enc).

### Pass 2: the VEX forms proved over `xstepM` (`S_D`, `headline_extM`)

`S_D` holds the seven VEX cells, every address size and register, `C5` and `C4`: `VexPsrldRI` (2,
`instrSimM_vexPsrldRI`), `VexMovqRR` (1), `VexMovGpr` (4). Each proof: (1) the model fails on the
bytes; (2) `interceptM` decodes them; (3) `execM` under `UserMode64` raises no fault (CR0 =
`0x80050033`, CR4 = `0x620` at this stage) and writes what Kraken writes. `headline_extM`
combines `S_extX` and `S_D`. Witness `headline_extM_d_witness`: `dProg` (every one of the seven
cells) from `startD` to `dPost`, whose literals are this CPU's values (`test/u2/witness/dw.c`,
`dw.out`); bytes are GNU `as`'s.

### Pass 3: the legacy and EVEX forms proved over `xstepM`

`S_D` gains `SseShufRR` (3), `ShaRR` (3), `EvexMovRR` (6), `EvexProrRI` (3), `EvexPsrldZ` (1),
`EvexTernRRI` (3): 19 cells, so all 26 are in `S_D` (`awk … | grep -c "i = .avx"` gives 19).
Legacy forms take registers 0-15, EVEX forms 0-31. The model's failure on every EVEX instruction
is proved over all 1,374 `chk_exc_fn` sites of the three EVEX dispatchers (`evex_decode_err`).
Witnesses `headline_extM_l_witness` (`lProg`, the six legacy cells, `palignr` by 20 bytes) and
`headline_extM_e_witness` (`eProg`, the 13 EVEX cells, `vprord` by 0, 5, 37); their post-state
literals are this CPU's values (`lw.c`, `ew.c`). `extMB_cases` had listed zmm `vpsrld` and xmm
`vprord` as rejected; both moved to the accepted list.

### Kraken/CPU disagreements

I-130 only (memory forms, not intercepted and not proved). No disagreement on any register form.

### Deviation from the SDM (decision needed)

I-131 (review round 1): see "New issues" above. At the time the options were: accept (D-K (a)
extended), prove the cells under a separate pin with OSXSAVE = 1 and XCR0 = 0xE7 (about a day),
or stop intercepting VEX/EVEX. Round 4 stage S took the second, with XCR0 = `0x2E7`.

### Not done

- Memory operands for the 14 operations (estimate then 2-3 days: effective addresses, alignment
  #GP, #SS/#PF and canonical checks, a second hardware campaign). (Proved in round 4, EXTEND-4
  Stage P3, at address size 64: 31 cells, every memory form Kraken has; address size 32, EVEX
  `disp8*N` and broadcast stay out.)
- EVEX masking, broadcast and rounding (Kraken has no such forms); EVEX `vpsrld` at 128/256 bits
  (only with registers 16-31, which Kraken's encoder does not use); `addps`/`subps`,
  `adcx`/`adox` (out of scope).
