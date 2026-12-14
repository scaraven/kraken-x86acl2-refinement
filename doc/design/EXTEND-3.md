# Extension round 3

This document was written with Claude (Anthropic) under the direction of the repository's author;
see the [README](../../README.md).

**Historical record of extension round 3** (2026-12-09 to 2026-12-10). Its design decisions
(the model step with hand-written semantics `xstepM`, the `bsr r32` zero-source idealisation, and
D-K (a) extended to `Manual/`, I-131) are stated in [DESIGN.md](../DESIGN.md) §10.4, §3.8 and §8;
its results in [RESULTS.md](../RESULTS.md).

Round 3 works through the Not-done table of [EXTEND-2.md](EXTEND-2.md) ("Round 2 summary"). The
first section below states the round as integrated; then each stage has its own "as landed"
section, written by the stage.

**Counting rule** (CONTEXT.md of the round, as EXTEND-ABC §1.7 counts): a cell is operation ×
width × operand kind at address size 64, with `cmovcc` one cell per width and operand kind.
Addressing-mode and address-size variants of a memory cell are counted separately, as (cell,
mode) variants.

Paths: `KR/` = `KrakenRefinement/`, `Sem` = `.lake/packages/Kraken/Kraken/X64/Semantics.lean`,
`Out/` = `vendor/x86isa/Out/`.

## Round 3 as integrated

Integration branch `ext3-int` (base `5267184`): the stages merged in the order T1, T2, T3, T4,
T5, U2. This section takes its figures from the stage sections below and from the code; where
they disagree, it says which it used.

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
- T1: `grep -n 'def Xchg\|def S_xchg' KrakenRefinement/Sim/Forms/Xchg.lean KrakenRefinement/Sim/Forms/Xchg/*.lean`
  (four predicates over every width; 4 widths × 2 operand kinds);
- T2: `grep -c '=> true' KrakenRefinement/Sim/Forms/VexA.lean` = 18;
  `grep -c '=> true' KrakenRefinement/Sim/Forms/AddrAny32X.lean` = 68, two arms per variant;
- T3: `sed -n '/^def S_t3/,/^$/p' KrakenRefinement/Sim/Forms/T3.lean` lists 21 disjuncts, each
  one cell except `MovStore8R`;
- T4: `grep -c '^def .*B : Instr'` over `KrakenRefinement/Sim/Forms/T4/{Classify,ClassifyShxd16,ClassifyShxd16M,ClassifyBtcM}.lean`
  = 6, 4, 4, 3;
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
grown set made false (CONTEXT.md allows exactly this). The check is in "Integration checks"
below. The changes, all in `KR/Ext/UpstreamOps.lean` and `KR/Ext/UpstreamOps/Guard.lean`:

- `upstreamOpB` (a `def`): now `!a32ProvedB i && upstreamOpM i`. `upstreamOpM` is the old match
  with `false` arms added for the forms T1, T2, T4 and T5 proved (T1: `xchg` with two registers,
  memory at address size 64, memory with no base or a base register at address size 32; T2: BMI2
  with a memory source and `vmovaps`/`vmovdqa` register-register, loads and xmm stores at address
  size 64; T4: `btc [reg + ix + e], imm` at address size 64, W16/W32/W64). `a32ProvedB` lists the
  address-size-32 forms of T2 (14 cells) and T5 (12 bit counts), each with no base or a base
  register. `extX_not_upstreamOp`'s statement text is unchanged; its meaning follows `upstreamOpB`.
- `not_extX_upstream_ops`: 22 conjuncts became 32.
  - T5: the four bit-count memory conjuncts `∀ d m, aw ≠ .W64 → ¬ S_extX (.regular aw w (.tzcnt d
    (.mem m)))` (and `lzcnt`, `bsr`, `popcnt`) gained `(aw = .W32 → m.base = some .rip) →`.
  - T4: `∀ m x, ¬ S_extX (.regular aw w (.btc (.mem m) x))` became three conjuncts: `∀ m r, ¬ S_extX
    (.regular aw w (.btc (.mem m) (.regOrMem r)))`; `aw ≠ .W64 → ∀ m x, ¬ S_extX (.regular aw w
    (.btc (.mem m) x))`; `∀ m x, (∀ b, m.base ≠ some (.reg b)) → ¬ S_extX (.regular aw w (.btc
    (.mem m) x))`.
  - T1: `∀ d x, ¬ S_extX (.regular aw w (.xchg d x))` became `∀ m x, (aw = .W8 ∨ aw = .W16 ∨ aw =
    .W32 ∧ m.base = some .rip) → ¬ S_extX (.regular aw w (.xchg (.mem m) x))`.
  - T2: the four BMI2 memory conjuncts `∀ d m c, ¬ S_extX (.regular aw w (.shlx d (.mem m) c))`
    (and `shrx`, `sarx`, `rorx`) gained `aw ≠ .W64 → (aw ≠ .W32 ∨ m.base = some .rip) →`; the two
    conjuncts `∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))` (and `vmovdqa`) became ten: the ymm
    stores at every address size, loads and stores at `aw' ≠ .W64` with `aw' ≠ .W32 ∨ m.base =
    some .rip` (four), the W512 forms (two) and the memory-to-memory forms (two).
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
  `Manual/` omit the #UD for CR4.OSXSAVE = 0 or XCR0 not enabling the state, and `R` pins
  OSXSAVE = 0 and XCR0 = 0, so the 20 VEX/EVEX cells of `S_D` are proved in states where the SDM
  and a CPU raise #UD (`osxsave_gap`). **Open, user decision.** (Closed in round 4 stage S: the
  pin is CR4.OSXSAVE = 1, XCR0 = `0x2E7`, and `faultM` models the #UD; EXTEND-4.md.) The coordinator recommends
  accepting it this round as an extension of decision D-K (a), and switching `UserMode64` next
  round to what Linux sets for a user process: CR4.OSXSAVE = 1 and XCR0 = 0xE7.

No Kraken defect was found: I-130 is a difference between Kraken (which follows the SDM) and this
CPU, on the safe side.

### Integration hand fixes

The union merge concatenates conflict hunks, earlier stage first. Four places needed a hand fix
(`47a82b7`, `d0a2ba6`, and the T5 merge `99ccace`):
- **Guard match.** `upstreamOpM` combines the `false` arms of T1, T2, T4 and T5 in one group with
  one `=> false`. T5's twelve address-size-32 bit-count patterns (24 arms) went into
  `a32ProvedB`, not `upstreamOpM`: as arms of `upstreamOpM` they made the `simp [upstreamOpB]`
  proofs of `KR/Ext/UpstreamOps.lean` exceed the default heartbeat limit.
- **`ext_not_vex`** (`KR/Ext/SetX.lean`) is split into one lemma per batch, `notVex_<batch>` (by
  the tactic `not_vex_guard`), and `ext_not_vex` combines them; one proof over all of `S_ext` ran
  out of heartbeats with the round-3 batches. `splitOrHyps` and `upstream_cases` moved from
  `Guard.lean` to `SetX.lean`, which `ext_not_vex` needs and `Guard.lean` imports. Statement
  unchanged.
- **`not_extX_upstream_ops`** gets the helper lemmas `not_extX_bitcount_out` (its eight bit-count
  conjuncts) and `not_extX_xchg_out` (the `xchg` conjunct), next to T2's `not_extX_bmi2_mem_aw`,
  `not_extX_vmova_out` and T4's three `btc_mem_*_not_extX`; the theorem assembles them.
- **`A_not_upstreamOp`**'s lemma list closes once after every stage's lemma.
No `maxHeartbeats` option was added.

### Known gaps

- **T3 step coverage.** 4 of the 21 disjuncts of `S_t3` have a Kraken step through
  `headline_ext` (`NarrowMovRR .W8`, `Movsx8R16`, `NarrowMovRI .W8`, `Cmov16RR`; all register
  forms). The other 17 rest on `t3Image_check`, the `*_instrEffect` lemmas and the hardware
  vectors. (The brief for this section said 3 of 21; the code and the T3 section have the fourth,
  `headline_ext_cmov_witness`, from T3's review round 1. This section uses the code.)
- **T4: `btc [m], r` is not proved** (3 cells at address size 64): the proof needs a lemma that
  the model's one-byte store (I-110) equals Kraken's operand-size store of the toggled word. At
  address size 32 the form is false (I-111). It stays out (`not_extX_upstream_ops`). Its encoder
  arm exists and is checked only by G-enc (DESIGN §4.3). (Proved in round 4, EXTEND-4 Stage P2:
  `S_p2BtcMR`, address size 64 with a register base; address size 32 stays out for I-111.)
- **T1 flags (closed at the integration).** Of the stage's 1,877 vectors, the 1,820 outside the
  `flags` family started with CF ZF SF OF clear; only the 57 `flags` vectors (one per encoding
  shape, at 1111, 1010 and 0101) showed that `xchg` keeps set flags. (The brief for this section
  said every T1 vector started with the flags clear; `test/hw/t1/cases.tsv` had the 57.) The
  integration added the family `set-*` to `test/hw/t1/gen.py`: each of the 1,820 vectors again,
  started with CF ZF SF OF = 1111. The whole file was rerun on this CPU (`run.sh WORKDIR 12`,
  3 min 19 s): 3,697 of 3,697 agree (`test/hw/t1/run.out`); the self-test catches 366 of 366
  store, 3,503 of 3,503 register and 3,697 of 3,697 flag mutations (`mutate.out`). The stage's
  1,877 rows are unchanged in `cases.tsv`.
- **I-131** (above) is open. (Closed in round 4 stage S.)
- **`bsr r32` with a zero source on Intel CPUs** (DESIGN §3.8, named idealisation): the theorem
  assumes the destination is unchanged, as AMD documents; Intel may clear its upper half.
  (Round 4 stage F wrote `test/hw/intel-probe/` for this and I-130. It was run on an Intel Core
  i7-12650H on 2026-12-11: the destination is unchanged there too; DESIGN §3.8.)
- From the stages' Not-done lists: `push imm`/`push [m]`/`pop [m]` at W64 and W16 (6 cells, T3;
  proved in round 4, EXTEND-4 Stage P1, with the memory forms also at address size 32);
  T3's memory forms at address size 32 (variants); the vector and ymm-store exclusions (I-7; the
  ymm stores proved in round 4, EXTEND-4 Stage P4); address size 16 everywhere; U2's memory
  operands (estimate 2-3 days; the 31 memory cells Kraken has proved at address size 64 in round
  4, EXTEND-4 Stage P3); eip-relative operands (no Kraken encoding).

### Integration checks

- Statements: `python3 -I` on two scripts outside the repository compare, at `5267184` and at the
  integration head, (a) the header (keyword to the first `:=`) of every `theorem`, `lemma`, `def`,
  `abbrev`, `instance`, `structure` and `inductive` under `KrakenRefinement/`: 7,513 at the base,
  of which 2 changed (`not_extX_upstream_ops`, `upstreamOpB`) and 1 moved file (`splitOrHyps`, a
  tactic helper); (b) the full statements of `headline`, `headline_ext` and `headline_extX`:
  byte-identical; and the bodies of `S_xmss`, `S_xmss3a20`, `S_sse`, `S_B`, `S_ext`, `S_extX`
  (identical) and `S_A`, `S_C` (base body followed by appended `∨` disjuncts only).
- The gate (`lake build`, `test/headline/Axioms.lean`, `lake build Lockstep3 HwVec ModelSmoke`)
  passes; its output is in the integration report.

## Stage T1 as landed (`S_xchg`)

This section states the final state of T1 (after both passes and the review close-out). The pass
history is in the last paragraph.

**Scope.** `xchg` is one of the operations upstream Kraken added after the fork (EXTEND-2 stage
S1). Round 2 left all of it out: `xchg r, r` at W8-W64 (4 cells) and `xchg [m], r` at W8-W64
(4 cells). T1 proves all 8 cells, and the memory cells at every operand S7 covers. They form one
batch, `S_xchg`, appended to `S_A`:

| predicate | instruction | file |
|---|---|---|
| `XchgRR w` | `xchg d, s`, any two registers of width `w` (`ah`..`bh` included), any address-size tag | `KR/Sim/Forms/Xchg/Kraken.lean` |
| `XchgMR w` | `xchg [b + ix + e], r`, base register, optional index, address size 64 | `KR/Sim/Forms/Xchg/Kraken.lean` |
| `XchgMRAny w` | `xchg [m], r`, address size 64, any `m : AddrExpr` | `KR/Sim/Forms/Xchg/MRAny.lean` |
| `XchgMR32Any w` | `xchg [m], r`, address size 32, `m = ⟨Option.map RegOrRip.reg bo, ix, e⟩` (base register or none, no `rip`) | `KR/Sim/Forms/Xchg/MR32.lean` |

`S_xchg i := ∃ w, XchgRR w i ∨ XchgMR w i ∨ XchgMRAny w i ∨ XchgMR32Any w i`
(`KR/Sim/Forms/Xchg.lean`). `XchgMR w` is contained in `XchgMRAny w`; it stays so that the set
only grows. Operands the encoder refuses (an `rsp` index; `rip` with an index; `ah` with a REX
register) satisfy the predicates and are covered only vacuously through `Encodable`, as in E8's
`NarrowRR` and S7's `…Any` forms.

**Count.** Every predicate takes every width, so the cells are 4 widths × 2 operand kinds = 8
(`grep -n 'def Xchg\|def S_xchg' KrakenRefinement/Sim/Forms/Xchg.lean
KrakenRefinement/Sim/Forms/Xchg/*.lean`). The memory cells, counted in (cell, mode) variants as S7
counts them: address size 64 {base register (S4's shape), rip-relative, base-less (absolute,
index-only)} and address size 32 {base register (with or without an index), base-less}: 4 cells ×
5 = 20 variants. Pass 1 proved the 4 base-register variants at address size 64; pass 2 the other
16.

**Encodings.** `Enc.xchgOp` (unchanged) emits, for two registers:
- `86`/`87 /r` with `s` in `reg` and `d` in `rm`, or with the fields exchanged under the hint
  `swap`;
- `90+r` at W16-W64 when one operand is the accumulator, unless the hint is `noAcc`. The
  exception is `xchg %eax, %eax`, which is always `87 c0`, because `90` would not clear the upper
  half of `rax`;
- `90` for `xchg %rax, %rax`, and `66 90` for `xchg %ax, %ax`.

For a memory operand the encoder always emits `86`/`87 /r` (with `67` at address size 32), never a
`lock` prefix. `enc_xchg_rr` (`KR/Sim/Forms/Xchg/Enc.lean`) splits the register bytes into these
four shapes, and `instrSim_xchgRR` proves each shape, so every hint is covered: the default,
`swap`, `noAcc`, and both. `enc_xchg_mA` (`MRAny.lean`) gives the memory bytes for any operand and
address size.

**The model.** `x86_xchg` (vendor `vendor/x86isa/Out/Exchange.lean`) behaves as follows
(`KR/Model/Forms/Xchg/Exec.lean`, `Exec32.lean`):
- for `90` without REX.B it only advances `rip` (`xchg_nop_run`);
- otherwise it reads the `r/m` operand (or the accumulator), then the `reg` operand (or `r` with
  REX.B). It writes `r/m` first and `reg` second (`xchg_rr_run`, `xchg_acc_run`);
- for memory, it stores at the address it loaded from, then writes the loaded value to the
  register (`xchg_mem_run`; `xchg_mem_run67` at address size 32, where the handler's `p4?` is
  `true`: that changes only the effective address, and the segment register is the same,
  `select_segment_register_pf67`).

The dispatcher's only `xchg`-specific fault is `#UD` for a `lock` prefix (`dispatch_xchg`,
`dispatch_xchg_acc` take `_get_prefixes_lck pf = 0`, which the decode lemmas supply). The handler
asks for an alignment check, but alignment checking is off in user mode
(`alignment_checking_enabled_p_run`). So LOCK, the model's path and alignment add no hypothesis.

**Kraken.** `.xchg dst src` reads `dst` (`a`) and `src` (`b`), writes `b` to `dst`, then writes
`a` to `src` (`KR/Sim/Forms/Xchg/Kraken.lean`):
- registers: `xregs m d s = (m.set d (m.get s)).set s (m.get d)` (`xchg_rr_instrEffect`);
- memory: Kraken computes the address once, before either write, loads there, stores `src` at
  the same address, and then writes the loaded value (`xchg_mr_all`; `xchg_mA_all` at
  `krAddrAny`, `xchg_mA32_all` at `krAddrAny32`, the 32-bit sum zero-extended).

**Write order.** Kraken writes `d` first and `s` second. The model writes the `r/m` field first.
The two orders differ when the model writes `s` first: under `swap`, and in the `90+r` form when
`s` is the accumulator. `xregs_comm` shows that both orders give the same registers:
- writes to different base registers commute (`set_set_comm`);
- at W16-W64, two registers with the same base are equal (`d = s`), so both writes store the same
  value;
- at W8, a low byte and a high byte of one register (`al`/`ah` and so on) are disjoint bits
  (`set_low_high_comm`, from `mergeHigh8_mergeLow8`).

The `nop` encodings need `xregs_self`: `xchg r, r` at W16 and W64 leaves every register as it
was. `xchg %eax, %eax` is not a `nop`: both sides zero-extend (`87 c0`, `XchgRR` W32).

**Aliasing.** In `xchg [m], r`, `r` may be the base or the index of `[m]`. Both sides compute
the address once, from the registers before the instruction (at address size 32, the 32-bit sum
of their low halves). The model writes `r` last, after the store; Kraken's store uses the address
it computed from the old registers. So the load and the store hit the same bytes on both sides.
The step lemma for "store, then one GPR, then `rip`" is `sim_storeN_gpr_rip`
(`KR/Sim/Forms/Xchg/MR.lean`). A rip-relative address is relative to the end of the instruction on
both sides (`mem_decode_any` takes the effective address at `k = 0`: no bytes follow the
displacement).

**Proofs and reused libraries.**
- `instrSim_xchgRR` (`RR.lean`), `instrSim_xchgMR` (`MR.lean`), `instrSim_xchgMRAny`
  (`MRAny.lean`), `instrSim_xchgMR32Any` (`MR32.lean`); none has a hypothesis beyond
  `InstrSimFor Enc.enc`.
- S4: `mem_decode`, `enc_ashape_ix`, `ncorr_enc_all`, `loadW_all`/`storeW_all`, `kA`, `nxt`,
  `rbAcc_wsz`, `MemAgree.loadN`. S7: `enc_gshape`/`enc_gshape32`, `operand_any`/`operand_any32`,
  `gshape_split`, `decode_one`/`decode_one32`, from which `mem_decode_any`/`mem_decode_any32`.
- E8: `NCorr` and `rr_decode`. The new `rr_decode_all` is `rr_decode` at every width, with REX.W
  exactly at W64.
- S1: `pre_scan` and `fde_pre_plain_run`, for the no-ModRM `90+r` decode (`acc_decode_x`).
- `sim_gpr2_rip` (pop) and `sim_rip` (cmov) for the register ends.

**Set, classifier, guard.**
- `S_xchg` is appended to `S_A`, and `instrSim_xchg` to `instrSim_A`. These are the only edits to
  `Ext/Set.lean` and `HeadlineExt.lean`, so the set only grows.
- `xchgB` (`Sim/Forms/Xchg/Classify.lean`, imports only Kraken) mirrors `S_xchg`: `xchg` with two
  registers, with any memory operand at address size 64, or at address size 32 with a base
  register or none. `xchgB_sound` proves it sound. `xchg_le_ext` is proved by `ext_embed`, so it
  does not depend on where the disjunct sits.
- `Ext/Xchg.lean` checks the classifier on `xchgProg` (15 instructions: every cell and every
  register encoding) and `xchgAnyProg` (8 instructions: rip-relative, absolute, index-only with
  scale 1 and 8 at address size 64; base, base+index, absolute and index-only at address size 32;
  the register as the index in three of them). `xchgB_rejects` lists the neighbours that stay out:
  a `rip` base at address size 32, `xchg` with a memory operand at address size 16 (with base and
  without), and `mov`.
- `upstreamOpB` (`Ext/UpstreamOps/Guard.lean`) is `false` on four `xchg` patterns: two registers
  at any address size; memory at address size 64; memory at address size 32 with no base; with a
  base register. `xchg_not_upstreamOp` (`Ext/UpstreamOps/A.lean`, appended with its name in the
  `upstream_cases` list) is a four-line proof by cases instead of `upstream_guard`, whose case
  splitting does not reach the `Option.map` base of `XchgMR32Any`.
- The guard conjunct `∀ d x, ¬ S_extX (.regular aw w (.xchg d x))` of `not_extX_upstream_ops`
  became false. Its replacement is the exact complement of what is proved:
  `∀ m x, (aw = .W8 ∨ aw = .W16 ∨ aw = .W32 ∧ m.base = some .rip) → ¬ S_extX (.regular aw w
  (.xchg (.mem m) x))`. No other existing statement changed.

**Witnesses.** Both programs are laid out at 0x401000, and the encoder's bytes
(`xchgImage_check`, `xchgAnyImage_check`, kernel) are byte-identical to GNU `as` on the listings
in the files' headers (`as --64 xchg.s -o xchg.o && objdump -d -M intel xchg.o`); the bytes
disassemble back to the same instructions. `headline_ext` is applied to four concrete one-step
Kraken runs:
- `headline_ext_xchgHigh_witness` (`Ext/XchgWitness.lean`): `xchg ah, al` with rax = 0x…3412
  gives rax = 0x…1234;
- `headline_ext_xchgMem_witness`: `xchg [rbx], ebx` with rbx = 0x600000 and `01 02 03 04` at
  0x600000 stores `00 00 60 00` there and gives rbx = 0x04030201;
- `headline_ext_xchgRip_witness` (`Ext/XchgAnyWitness.lean`): `xchg [rip + 0x1feff9], rax` at
  0x401000 (the address is 0x401007 + 0x1feff9 = 0x600000) stores `11 × 8` and loads
  0x0807060504030201 into rax;
- `headline_ext_xchgA32_witness`: `xchg [ebp*1 + 0x600010], rbp` at address size 32 with rbp =
  0xfffffffffffffff0: the register is the index, and the 32-bit sum 0xfffffff0 + 0x600010 wraps
  to 0x600000. It stores `f0 ff × 7` there and loads 0x0807060504030201 into rbp.

All four, the image checks and `progIn_ext_of_xchg` are in `test/headline/Axioms.lean`, the
witnesses with a concrete `SailChoice` instance.

**Hardware.** `test/hw/t1/`: `gen.py` writes `cases.tsv`; `run.sh WORKDIR [SHARDS] > run.out`
also writes `cmp.jsonl.gz` and `mutate.out`; `summary.py` tabulates the results. 1,877 vectors,
all agree (CPU = Kraken = the model): `run.out`, "vectors: 1877 of 1877 cases",
`{"agree": 1877}`. By family:
- `rr8` 338: every ordered pair of `al cl dl bl ah ch dh bh bpl sil dil r8b r9b r12b r15b`
  except a high byte against a register that needs REX (no encoding); default and `swap`;
- `rr16`/`rr32`/`rr64` 383 each: the 15 × 15 ordered pairs without `rsp` (default hint),
  `swap` for every accumulator pair and the pairs of 10 other registers, `noAcc` for every
  accumulator pair. This covers `90+r`, `66 90`, `90` and `87 c0`;
- `both16`/`both32`/`both64` 29 each: `swap` and `noAcc` together on every pair with the
  accumulator;
- `rrsp*` 72: `rsp` (`spl` at W8) against `rax`, `rcx` and `r9` at each width, both orders,
  all three hints;
- `mem*` 100: four memory shapes at each width, both operand orders;
- `alias*` 18: the register is the base or the index, including `xchg %rsp, (%rsp)`,
  `xchg %ah, 8(%rax)`, `xchg %rcx, 0x10(%rdx,%rcx,1)`;
- `mode*` 32: rip-relative, absolute, index-only and address-size-32 operands;
- `malias*` 24: those operands with the register the base or the index (`xchg %rcx,
  0x10(,%rcx,1)`, `xchg %r13, -0x8(,%r13,8)`, `xchg %rdi, (%edi)` with the upper half of rdi set,
  `xchg %r8, -0x4(%esi,%r8d,4)`, `xchg %rsi, -0x4(%esi,%r8d,4)`, `xchg %rbp, 0x600010(,%ebp,1)`,
  each at W8-W64);
- `flags` 57: one vector per encoding shape (`86`/`87 /r`, `swap`, both hints, `90+r`, `90`,
  `66 90`, `87 c0`, memory, rip-relative, address size 32) started with CF ZF SF OF = 1111, 1010
  and 0101. Every other family starts with these four clear, so this family is what shows that
  `xchg` keeps set flags.

Order: the `rr*`, `rrsp*`, `mem*`, `alias*` and `mode*` families (1,709 vectors) ran on the CPU
before the proofs. `malias*` (24) ran after the pass-2 proofs, and `flags` and `both*` (144) were
added in the review close-out; all agree.

Self-test (`mutate.out`, `hw.py compare --mutate`): a stored byte flipped in the model's result is
caught in 192 of 192 vectors with a store; bit 8 of a register the model wrote is flipped and
caught in 1,777 of 1,777 vectors (in the other 100 the exchange changes no register: a W8, W16 or
W64 register with itself, or a low and a high byte that hold the same value); a flag flipped is
caught in 1,877 of 1,877. `hw.py` gained the `reg` mutation for this.

(Integration note: `run.out`, `cmp.jsonl.gz` and `mutate.out` now hold the rerun with the 1,820
`set-*` vectors added at the integration, 3,697 in all; the figures in this section are the
stage's. See "Round 3 as integrated", "Known gaps".)

**Defects.** None. The hardware, the model and Kraken agree on every vector, including the
aliasing, high-byte and set-flag cases. No issue was opened (I-80 and up are unused).

**CPU features.** None new. `xchg` is base x86-64.

**G-enc.** The encoder did not change, so G-enc gains no rows. S1 already has `xchg` rows in
`test/genc/s1/Rows.lean`, default hint. The witness programs are checked against GNU `as` as above.

**Files.**
- `KR/Model/Forms/Xchg/{Exec,Exec32}.lean`;
- `KR/Sim/Forms/Xchg/{Kraken,Enc,RR,MR,MRAny,MR32,Classify,Sound}.lean` and
  `KR/Sim/Forms/Xchg.lean`;
- `KR/Ext/Xchg.lean`, `KR/Ext/XchgWitness.lean`, `KR/Ext/XchgAnyWitness.lean`;
- appends to `KR/Ext/Set.lean`, `KR/HeadlineExt.lean`, `KR/Ext/UpstreamOps/A.lean`,
  `test/headline/Axioms.lean` and the root `KrakenRefinement.lean`;
- edits to `upstreamOpB` (`KR/Ext/UpstreamOps/Guard.lean`), `not_extX_upstream_ops`
  (`KR/Ext/UpstreamOps.lean`) and docstrings of the guard files, as described above;
- `test/hw/t1/`, and the `reg` mutation in `test/hw/hw.py`.

Each new file elaborates in under 3 s on its own (`lake env lean`). `Ext/UpstreamOps/A.lean`, the
whole group-A guard, takes 7.2 s with `lake env lean` and 8.1 s in `lake build` (close-out
measurement, shared host).

**History.** Pass 1 proved `XchgRR` and `XchgMR` (the base-register variant at address size 64),
with the guard conjunct `∀ m x, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) → …` and two `upstreamOpB`
patterns; it rejected the rip-relative, absolute and address-size-32 operands. Pass 2 appended
`XchgMRAny` and `XchgMR32Any` to `S_xchg` (T1's own file; no shared set file changed), narrowed
the conjunct again to the one above (a scratch proof outside the repository, `old_xchg_guard_false`,
derives `False` from pass 1's conjunct with a rip-relative `xchg`) and restated `xchgB_rejects`.
The review close-out added the `flags` and `both*` vectors and the flag self-test.

**Not done.** Nothing of T1's list. Eip-relative operands have no Kraken encoding (S7).

## Stage T2 as landed

**What is proved.** Batch `S_vexA` (`KR/Sim/Forms/VexA.lean`), appended to `S_C`
(`KR/Ext/SetX.lean`) with its arm in `instrSim_C` (`KR/HeadlineExtX.lean`), so in
`headline_extX : RefinementFor Enc.encX S_extX`. 18 new cells:

* `vmovaps`/`vmovdqa`, the AVX aligned moves that only upstream Kraken has (EXTEND-ABC §1.6),
  10 cells (`KR/Sim/Forms/VexA/Move.lean`): xmm and ymm register-register at every address size
  (`VexMovARR`; both the load opcode `28`/`6F` and the store opcode `29`/`7F` encodings, VEX2 and
  VEX3), xmm and ymm loads (`VexMovALoadAny`) and xmm stores (`VexMovAStoreAny`) with any
  address-size-64 operand: base (+ index) + displacement, rip-relative, absolute, index only.
  The ymm stores stay out (I-7: the model stores 16 bytes and zeroes the next 16, as for
  `vmovups`/`vmovdqu`).
* `shlx`/`sarx`/`shrx`/`rorx` with a memory source at 64 and 32 bits, 8 cells
  (`KR/Sim/Forms/VexA/Bmi2Mem.lean`, `Bmi2MAny`), every address-size-64 operand.

Count: `grep -c '=> true' KrakenRefinement/Sim/Forms/VexA.lean` prints 18, one classifier arm per
cell (4 register-register, 4 load, 2 store, 6 `shxOp`, 2 `rorx`). Each of the 14 memory cells is
proved at all four address-size-64 modes, so T2 adds no separate mode variants.

**Alignment.** Kraken's `vmovaps`/`vmovdqa` pass `checkAlign := true` to `loadAvx`/`storeAvx`
(`Sem`, `.vmovaps`/`.vmovdqa`), which return `.gp_unaligned` (no step under `Effects.All`) when
the address is not a multiple of 16 (xmm) or 32 (ymm). The model's
`x86_vmovaps_vmovapd_vmovdqa_vex_a/_b` (`vendor/x86isa/Out/MoveVex.lean`) differ from the `vmovups` handlers
only in `inst_ac? := true`, which checks nothing at `rflags.AC = 0` (`UserMode64`): the model
completes a misaligned access (I-9, recorded in round 1 for `movaps`/`movdqa`). Kraken refusing
a step the model takes is allowed by `RefinementFor` (it constrains only the steps Kraken takes),
so nothing is excluded. The load simulations keep the alignment fact Kraken's step implies
(`loadAvx_all`, `loadAvx_all256C`) but do not need it. No Kraken bug: the CPU raises #GP on every
misaligned case and Kraken refuses each of them (below).

**Model side.** `KR/Model/Forms/Vex/MoveA.lean`: `dispatch_vmova` (opcodes `28`/`29` at pp 0,
`6F`/`7F` at pp 1 reach `chk_exc_fn ":LEGACY" ":TYPE-1"` and the aligned handlers) and the
`vmova_*_run` lemmas, copies of E15's `vmov_*_run` with the handler renamed
(`operand_zmm_mem_run_ac`: the operand read for either `inst_ac?`).
`KR/Model/Forms/Vex/ShxMem.lean`:
`shx64_exec_run`/`shx32_exec_run` and `rorx64_exec_run`/`rorx32_exec_run` with a memory operand
(`OperandRead`, and `OperandRead1` for `rorx`, whose effective address is computed at immediate
length `1#3`), and `vex3_decode_sib_run3` (map `0F3A` with a SIB byte; S1 had only the register
case). `KR/Sim/Forms/VexA/EncT.lean`: `enc_vexMemAnyT`, S7's `enc_vexMemAny` with a tail after
the operand (the `rorx` immediate). `rorxMem_frontAny` is the map-`0F3A` fetch/decode/dispatch
with any memory operand; the immediate byte is read after the displacement.

**Guard.** The guard match (`upstreamOpB` then; `upstreamOpM` since pass 2,
`KR/Ext/UpstreamOps/Guard.lean`) is narrowed by the 18 cells;
`vexA_not_upstreamOp` (`KR/Ext/UpstreamOps/BC.lean`) is appended to `C_not_upstreamOp`. The
guard statement `not_extX_upstream_ops` had six conjuncts that became false; they are replaced by
the narrower true ones (stated and proved as `not_extX_bmi2_mem_aw` and `not_extX_vmova_out`, in
`KR/Ext/UpstreamOps.lean`). As of pass 1 (the pass-2 Guard paragraph below gives the statement
as landed): `∀ d m c, ¬ S_extX (.regular aw w (.shlx d (.mem m) c))` (and `shrx`, `sarx`, `rorx`)
gained the hypothesis `aw ≠ .W64`; `∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))` (and
`vmovdqa`) became the ymm stores at every address size plus the memory forms (either direction)
at `aw' ≠ .W64`. The 8- and 16-bit BMI2 conjuncts are unchanged. `addrAnyX_le_extX`
(`KR/Ext/AddrAnyX.lean`) needed `true_or` now that `S_addrAnyX` is no longer the last disjunct of
`S_C`; its statement is unchanged.

**Witness** (`KR/Ext/VexAWitness.lean`). `vexAProg` has one instruction of each of the 18 cells
(memory operands cycling through rip-relative, absolute, index only with r12 and base + index);
`vexAProg_classified` and `vexAB_rejects` (ymm stores, address size 32, `sarx` at 16 bits) are
checked by kernel evaluation. `headline_extX_vexA_witness` applies `headline_extX` to a four-
directive program at 0x401000 (bytes from `Enc.encX`, `tvaImage_checkX`):
`shlx r8, [rip + 0x1feff7], rdx`, `rorx r10d, [rcx*4 + 8], 37`, `vmovaps xmm2, [0x600000]`,
`vmovdqa xmm3, xmm2`, from rdx = 68, rcx = 0x180000 and the 16 bytes `msBytes` at 0x600000. Its
conclusion includes r8 = 0x8078685F40302810, r10 = 0x48605C50 and the low 128 bits of xmm3
(`aaxXmm2`), values computed independently in Python.

**Hardware** (`test/hw/t2/vec/`, written before the proofs). `run.sh WORKDIR > run.out`:
`EmitT2.lean` emits each case with Kraken's result (`Instr.interp`) and the model's (`runModel`);
`sse_any_hw.c` (S7's runner, unchanged) runs the bytes on this machine's CPU; `check_t2.py`
compares the three with an independent Python restatement of every case and has a `--mutate`
self-test. 640 cases: 80 register-register (2 mnemonics × xmm/ymm × 5 register pairs × the
load and store opcode × VEX2/VEX3), 224 `vmovaps`/`vmovdqa` memory cases (xmm/ymm load and store
of each mnemonic) and 336 BMI2 memory cases (`shlx`/`shrx`/`sarx` at 64 and 32 bits, `rorx` at 64
and 32 bits with three immediates each), each memory case at 7 operands (S7's rip-relative,
absolute, `rcx*8`, `r9*1`, `r12*2`, plus `[rsi]` and `[r13 + rcx*8 - 16]`) and buffer offsets
0, 4, 16, 32. Count: `grep -vc '^#' test/hw/t2/vec/run.out` prints 640. Result (the last lines of
`run.out`): `{'agree': 528, 'gp-I9': 84, 'I-7': 28, 'FAIL': 0}`; the self-test makes 556 fail.
`gp-I9` (84): a misaligned aligned move; the CPU raises #GP (SIGSEGV, si_code 128), Kraken
returns `gp_unaligned`, the model completes (I-9). `I-7` (28): an aligned ymm store; CPU and
Kraken agree, the model writes 16 bytes and zeroes (excluded). Every BMI2 memory case agrees.
The CPU-feature assumption is unchanged (§3.8 of `doc/DESIGN.md`: BMI1, LZCNT, POPCNT, BMI2;
`vmovaps`/`vmovdqa` are AVX, which every VEX form of `S_C` already needs).

### Item 3 (pass 2): the `Enc.encX` memory forms at address size 32

**What is proved.** Batch `S_addrAny32X` (`KR/Sim/Forms/AddrAny32X.lean`), appended to `S_C` after
`S_vexA` with its arm in `instrSim_C`: 34 address-size-32 variants (`Instr.avx .W32 …`,
`Instr.regular .W32 …`; the encoder's `67` prefix first), each with a base register or none, any
index, any displacement (there is no rip-relative operand at address size 32: the encoder
refuses it, and the predicates state the base as `Option.map RegOrRip.reg bo`):
* of S7's 20 cells of `S_addrAnyX`: `movups`/`movaps`/`movdqu`/`movdqa` loads and stores
  (`SseMovLoadA32`, `SseMovStoreA32`), `paddd`, `pshufd` (`SseArithMA32`), `vmovups`/`vmovdqu` xmm
  and ymm loads and xmm stores (`VexMovLoad32`, `VexMovStore32`), `vpaddd` xmm/ymm
  (`VpadddMXA32`, `VpadddMYA32`), `mulx` r64/r32 (`MulxM64A32`, `MulxM32A32`);
* of this stage's 14 memory cells: `vmovaps`/`vmovdqa` xmm and ymm loads and xmm stores
  (`VexMovALoad32`, `VexMovAStore32`), `shlx`/`sarx`/`shrx`/`rorx` at 64 and 32 bits
  (`Bmi2MA32`).

These are address-size variants of existing cells, not new cells (§1.7 counting): stage T2's new
cells are the 18 of `S_vexA`.

Count: `grep -c '=> true' KrakenRefinement/Sim/Forms/AddrAny32X.lean` prints 68, two classifier
arms per variant (no base; a base register). Each row theorem (`instrSim_*A32Any`, `…X32`) is
stated over every `mA : AddrExpr`; the batch predicates are their restriction to a non-rip base by
`instrSim_mono` (the encoder lemma supplies `mA.base ≠ some .rip` inside the proof).

**Encoder side** (`KR/Sim/Lib/AddrAny32X.lean`). `memMod32_ff`: `Enc.memMod .W32` emits
`addrPre = [0x67]`, no forced REX, and the S7 shape `GShape` with the displacement literal
`dispA32 A v` (S7 pass 4's `enc_ashape_ix32` for `Enc.withModRM`'s head); `enc_sseMemAny32` and
`enc_vexMemAny32` (with a tail, for `pshufd`'s and `rorx`'s immediate) give
`GShape L ad ([0x67] ++ …)` and `A.base ≠ some .rip`.

**Model side.** The handlers read their operand at `p4 = (adr == 67)`; everything else is the
address-size-64 proof. `test/hw/t2/tools/twin67.py` generates the `67` twins of the
address-size-64 lemmas (`hadr : _get_prefixes_adr pf = 0x67#8`, the effective address at
`p4 = true`, `select_segment_register_pf67`): `KR/Model/Lib/Vec67Vex.lean` (VEX decode of maps
0F/0F38/0F3A with and without SIB, `vmov*`/`vmova*` load and store, `vpaddd`, `mulx`,
`shx`/`rorx`) and `KR/Model/Lib/Sse67.lean` (legacy SSE load/store, `paddd`, `pshufd`, and the
prefix vector `pfAF3` of `67 F3` with its scans `pre67_F3_run`, `pre67_F3_rex_run`; S4 had `67`,
`67 REX`, `67 66`, `67 66 REX`). Decode: `decode_vex_m67` (`KR/Sim/Lib/Vec67Decode.lean`, maps
1/2 after `67`), `decode_sse_m67` (`KR/Sim/Lib/Sse67Decode.lean`) and, for `rorx` (map 0F3A,
always `C4`), `rorxMem_front32` (`KR/Sim/Forms/AddrAny32X/Bmi2.lean`). The effective address is
`operand_any32` (S7 pass 4), `krAddrAny32` on Kraken's side. With no rip-relative operand the
immediate's length does not move the address (`effective_addr_nib`, used for `pshufd` and
`rorx`). `test/hw/t2/tools/conv32.py` drafts each form file from its S7/T2 address-size-64 file;
the drafts were finished by hand.

**Guard.** `S_addrAny32X` admits upstream operations (`vmovaps`/`vmovdqa`, BMI2), so
`upstreamOpB` (`KR/Ext/UpstreamOps/Guard.lean`) became `!a32ProvedB i && upstreamOpM i`:
`upstreamOpM` is the previous match unchanged, `a32ProvedB` matches the 14 cells × 2 base kinds
(added as arms of the one match, they pushed the `simp [upstreamOpB]` proofs of
`not_extX_upstream_ops` over the heartbeat limit). Eight conjuncts of `not_extX_upstream_ops`
said "at `aw ≠ .W64`" and became false at address size 32: four BMI2 and four
`vmovaps`/`vmovdqa` memory forms, the same eight in its parts `not_extX_bmi2_mem_aw` and
`not_extX_vmova_out`. Each gained the hypothesis `aw ≠ .W32 ∨ m.base = some .rip`, so the
address-size-16 forms and the rip-relative operand at address size 32 stay excluded. Every other
pre-existing conjunct is byte-identical. Four more conjuncts name exclusions the base statement's
`∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))` had and pass 1's replacement no longer named: the
W512 forms (`∀ d s : AvxRegOrMem .W512`) and the memory-to-memory forms (`∀ m m'`, any address
size), for both mnemonics. `not_extX_vmova_out` thus has ten conjuncts, meant to cover every
`vmovaps`/`vmovdqa` form on which `upstreamOpB` is true; no lemma checks that coverage.
`C_not_upstreamOp` gained `addrAny32X_not_upstreamOp`, which combines one lemma per form group
(`a32_*_not_upstreamOp`, `KR/Ext/UpstreamOps/BC.lean`; the BMI2 one by
`rintro … <;> cases bo <;> rfl`, as `upstream_guard` would split every register).
`vexA_le_extX` now uses `true_or` and `or_true` (its statement is unchanged).

**Witness** (`KR/Ext/AddrAny32XWitness.lean`). `a32xProg` (all 34 variants, `a32xProg_classified`)
and `addrAny32XB_rejects` (rip-relative at address size 32, ymm stores, address size 16, `mulx`
at 16 bits), by kernel evaluation. `headline_extX_a32x_witness` applies `headline_extX` to
`shlx r8, [ecx*4], rdx`; `rorx r10d, [esi + 8], 37`; `vmovaps xmm2, [0x600000]`;
`movdqu xmm3, [esi]` (bytes from `Enc.encX`, `tvbImage_checkX`; `objdump` decodes them to these
four), from rcx = 0xFFFFFFFF00180000, rsi = 0x5A5A5A5A00600000 (garbage in the upper halves),
rdx = 68: r8 = 0x8078685F40302810, r10 = 0x48605C50, xmm2 and xmm3 low 128 bits `aaxXmm2`.

**Hardware** (`test/hw/t2/a32/`, before the proofs). `run.sh WORKDIR > run.out`: `EmitA32.lean`
(Kraken's and the model's results), `a32_hw.c` (S7's runner with the address registers carrying
garbage in their upper halves), `check_a32.py` (independent restatement). 40 form rows × 5
operands (`[esi]`, `[r13d + ecx*8 - 16]`, `[disp32]`, `[r9d + b + 0x100]` wrapping past 2^32,
`[r12d*2 + 0x40 - b]`) × offsets 0, 4, 16, 32: `grep -vc '^#' test/hw/t2/a32/run.out` prints 800.
Result: `{'agree': 690, 'gp-I9': 90, 'I-7': 20, 'FAIL': 0}`; the self-test makes 710 fail.
`gp-I9`: misaligned `movaps`/`movdqa`/`paddd`/`pshufd`/`vmovaps`/`vmovdqa` (CPU #GP, Kraken
refuses, the model completes, I-9; the VEX aligned moves are a second handler family with this
behaviour, recorded under I-9); `I-7`: the `vmovaps`/`vmovdqa` ymm stores (excluded; the
`vmovups`/`vmovdqu` ymm stores, also excluded, have no address-size-32 vector). Neither run
compares `rflags`: the runners report zmm0-15, the buffer and eight general registers, so that
the BMI2 memory forms leave the flags unchanged is proved against the model but not observed on
the CPU.

**Not done.**
* `vmovaps`/`vmovdqa` (and `vmovups`/`vmovdqu`) ymm stores: excluded (I-7) at every address size.
* Address size 16 and the 8/16-bit BMI2 forms: no encoding in `Enc.encX`; guarded.
* No new issue: neither hardware run found a Kraken or model defect beyond I-7 and I-9.

## Stage T3 as landed

**Scope.** The narrow and small register forms that S6 did not do (EXTEND-2, "Not done"), and the
neighbouring `mov`, `movzx`/`movsx`, `cmovcc`, `bt`, `lea`, `setcc` and `push`/`pop` cells of the
§1.7 residue. Batch `S_t3` (`KR/Sim/Forms/T3.lean`) is appended to `S_A`. It is a `def` with 21
disjuncts. T3 landed in two passes; pass 2 appended its 12 disjuncts after pass 1's 9, so the
batch only grew.

| Predicate | Form | Encoding (`Enc.enc`) | Proof |
|---|---|---|---|
| `Movzx8R64` | `movzx r64, r8` (low byte of any of the 16 registers; any address size) | `REX.W [REX.R/B] 0F B6 /r` | `Sim/Forms/NarrowMovx/Forms.lean` |
| `Movzx16R64` | `movzx r64, r16` | `REX.W 0F B7 /r` | same |
| `Movzx8R16` | `movzx r16, r8`, every byte register including `ah`..`bh` | `66 [REX] 0F B6 /r` | same; model `movzx16_exec_run` |
| `Movsx8R16` | `movsx r16, r8`, every byte register | `66 [REX] 0F BE /r` | same; model `movsx16_exec_run` |
| `NarrowMovRR .W8`, `.W16` | `mov r, r` at 8 bits (including `ah`..`bh`) and 16 bits | `[66] [REX] 88/89 /r`; under `swap` `8A/8B /r` | `Sim/Forms/NarrowMov/Forms.lean`; model `nmov_mr_exec_run`, `nmov_rm_exec_run` |
| `NarrowMovLoad .W8`, `.W16` | `mov r, [b + ix + e]` at 8 bits (including `ah`..`bh`) and 16 bits, address size 64, every base, index and displacement | `[66] [REX] 8A/8B /r` | same; model `nmov_rm_exec_run` |
| `Cmov16RR` | `cmovcc r16, r16`, all 16 conditions | `66 [REX] 0F 40+cc /r` | `Sim/Forms/NarrowMov/Cmov.lean`; model `ncmov16_exec_run` |
| `NarrowMovRI .W8`, `.W16` (pass 2) | `mov r, imm` at 8 bits (including `ah`..`bh`) and 16 bits, every immediate the encoder admits, any address size | `B0+r ib`, `66 [REX] B8+r iw` | `Sim/Forms/NarrowMov/MovRI.lean`; model `nmovoi_exec_run` (`Model/Forms/NarrowMov/MovOI.lean`) |
| `Movzx8M16`, `Movsx8M16` (pass 2) | `movzx`/`movsx r16, byte [m]`, any operand at address size 64 | `66 [REX] 0F B6/BE /r` | `Sim/Forms/NarrowMovx/Mem.lean`; pass 1's model lemmas through `rme_size1_run` |
| `Cmov16M` (pass 2) | `cmovcc r16, word [m]`, all 16 conditions, any operand at address size 64 | `66 [REX] 0F 40+cc /r` | `Sim/Forms/NarrowMov/CmovMem.lean`; model `ncmov16m_exec_run` |
| `Bt.BtRR16`, `Bt.BtRI16` (pass 2) | `bt r16, r16` and `bt r16, imm8`, any address size | `66 [REX] 0F A3 /r`, `66 [REX] 0F BA /4 ib` | `Sim/Forms/Bt/Forms16.lean`; model `bt16_a3_exec_run`, `bt16_ba_exec_run` |
| `Lea16` (pass 2) | `lea r16, m`, any operand at address size 64 | `66 [REX] 8D /r` | `Sim/Forms/NarrowMov/Lea16.lean`; model `lea16_exec_run` |
| `SetccM` (pass 2) | `setcc byte [m]`, all 16 conditions, any operand at address size 64 | `[REX] 0F 90+cc /0` | `Sim/Forms/NarrowMov/SetccMem.lean`; model `setcc_mem_exec_run` |
| `Push16`, `Pop16` (pass 2) | `push r16`, `pop r16` (`pop sp` excluded by `¬ PopToRsp`, as `pop rsp` is), any address size | `66 [41] 50+r`, `66 [41] 58+r` | `Sim/Forms/NarrowMov/Push16.lean`, `Pop16.lean`; model `push16_exec_run`, `pop16_exec_run` |
| `MovStore8R` (pass 2) | `mov byte [m], r8` from any byte register, `ah`..`bh` included, any operand at address size 64 | `[REX] 88 /r` | `Sim/Forms/NarrowMov/Store8.lean`; model `mov_store8r_exec_run` |

The pass-2 memory forms use S7's any-operand lemmas (`enc_gshape`, `operand_any`). The `0F`
memory forms decode with S1's `decode_mem` (prefix `66`, or none for `setcc`); the one-byte forms
with `decode_one`. `MovStore8R` widens S7's `MovStore8Any` (low bytes only) to the high bytes; it
is not a new cell.

The classifier is `t3B` (`Sim/Forms/T3/Classify.lean`) and its soundness proof is `t3B_sound`. The
embedding is `t3_le_ext` (`Ext/T3.lean`, by `ext_embed`). `t3Prog_classified` checks the test
program and `t3B_rejects` checks the neighbouring forms. The witness is `Ext/T3Witness.lean`: a
22-instruction image whose bytes GNU `as --64` also emits. `headline_ext_movHigh_witness` applies
`headline_ext` to one Kraken step of `mov ah, bl`. `headline_ext_movsx_witness` applies it to one
step of `movsx cx, dh` with dh = 0x80. `headline_ext_movImm_witness` (pass 2) applies it to one
step of `mov ah, 0x80` (rax 0x1111111111111111 becomes 0x1111111111118011).
`headline_ext_cmov_witness` (review round 1) applies it to one step of `cmovne r10w, dx` with zf
clear (r10 0x5555555555555555 becomes 0x5555555555551234). So 4 of the 21 disjuncts have a Kraken
step through `headline_ext` (`NarrowMovRR .W8`, `Movsx8R16`, `NarrowMovRI .W8`, `Cmov16RR`), all
register forms. `t3_start_R` builds only states with empty data memory, so no load, store, push or
pop is stepped. For the other 17 disjuncts non-vacuity rests on `t3Image_check` (the form encodes),
on the `*_instrEffect` lemmas (each an `Iff` to a plainly satisfiable condition) and on the
hardware vectors (Kraken's step returns `ok`), not on a Lean run. S7 records the same gap in
EXTEND-2. The upstream-operation guard gains `t3_not_upstreamOp`, appended to `A_not_upstreamOp`.

**Counts.** 20 new cells: 9 in pass 1 and 11 in pass 2.
- Pass 1: `movzx` r64←r8, r64←r16 and r16←r8, `movsx` r16←r8, `mov` W8/W16 `r,r` and `r,[m]`
  (4), and `cmovcc` W16 `r,r`.
- Pass 2: `mov` W8/W16 `r,imm` (2), `movzx` r16←[m8], `movsx` r16←[m8], `cmovcc` W16 `r,[m]`,
  `bt` W16 with a register and an immediate offset (2), `lea r16`, `setcc [m8]`, and `push r16` and
  `pop r16` (2 of the 8 cells of the `push`/`pop` row).

This finishes the §1.7 rows `movsx` r16 (2 of 2), `movzx` (4 of 4), `mov` W8/W16 (6 of 6),
`cmovcc` W16 (2 of 2), `setcc [m8]`, `lea r16` and `bt` W16 (2 of 2). The residue goes from 59 to
39 cells. Commands:
- `sed -n '/^def S_t3/,/^$/p' KrakenRefinement/Sim/Forms/T3.lean` lists 21 disjuncts. Each is one
  cell except `MovStore8R`.
- Hardware vectors: `grep -vc '^#' test/hw/t3/cases.tsv` gives 1070, `test/hw/t3/p2/cases.tsv` 72
  and `test/hw/t3/p3/cases.tsv` 51. The per-cell counts are at the end of each directory's
  `run.out`.

**Hardware.** `test/hw/t3/` was written before the pass-1 proofs. It has 1070 one-instruction
vectors, and CPU, Kraken and the executed model agree on all 1070 (`test/hw/t3/run.out`; run with
`test/hw/t3/run.sh`, generator `gen.py`). They cover every form T3 lists: `mov r,r` 55 + 30,
`mov r,[m]` 38 + 21, `movzx`/`movsx r16` 60 + 60, `movzx r64` 36 + 30, `cmov r16` 176,
`movzx`/`movsx r16, [m8]` 9 + 9, `mov r, imm` W8/W16 36 + 42, `cmovcc r16, [m]` 145, `bt r16, r16`
82 and `bt r16, imm8` 64, `lea r16` 36, `setcc [m8]` 129, and `push`/`pop r16` 6 + 6 (`pushw %sp`
and `popw %sp` included). The vectors include the high-byte registers (`ah`..`bh`) as source and
destination, `ah` with a base of `rsi`/`rdi` (a REX prefix cannot encode `ah`), and the cmov
condition both true and false. Pass 2 adds two sweeps on the addressing modes the pass-1 file did
not use (rip-relative, absolute, and the base-less index modes of S7):
- `test/hw/t3/p2/` (`gen.py`, `run.sh`): 72 vectors, `movzx`/`movsx r16, [m8]` 16 + 16 and
  `cmovcc r16, [m]` 40 (`cmovo`/`cmovno`, flags all clear and all set). All 72 agree.
- `test/hw/t3/p3/` (`gen.py`, `run.sh`): 51 vectors, `mov byte [m], r8` 29 (ah, bh, ch, dh, sil,
  r9b, al; the high bytes only on modes with no REX prefix, since the others cannot be encoded),
  `setcc [m8]` 12 and `lea r16` 10. All 51 agree. Unlike the other two directories, p3 was
  written after the `MovStore8R` proof, in the same commit (0399091); `setcc [m8]` and `lea r16`
  had pass-1 base+disp vectors before their proofs.

No T3 vector stores through a rip-relative or absolute operand: `setcc [m8]` runs on base+disp,
base+index and the base-less index modes, and the byte store on base+disp, base+index (`bix0`) and
the base-less index modes. For those two modes, `SetccM` and `MovStore8R` rest on S7's mode lemmas
(`operand_any`) and S7's own vectors. "Cover every form T3 lists" above holds per cell, not per
addressing mode.

**No disagreement, no new issue.** No vector shows Kraken, the model or the CPU disagreeing, so T3
records no issue (`issues/` is unchanged).

**Not done:**
- The other 6 cells of the `push`/`pop` row: `push imm`, `push [m]` and `pop [m]` at W64, and
  `push imm16`, `push word [m]` and `pop word [m]`. They have no hardware vectors yet. The memory
  forms need a read-modify-stack variant of `push16_exec_run`/`pop16_exec_run`. (Proved in round
  4, EXTEND-4 Stage P1: `S_p1`, and `S_p1a32` at address size 32.)
- The memory forms at address size 32 (`lea r16`, `setcc [m8]`, `movzx`/`movsx r16, [m8]`,
  `cmovcc r16, [m]`, a byte store from `ah`..`bh`). §1.7 counts cells at address size 64, so
  these are mode variants, not cells.
- `mov byte [m], ah` with a REX-requiring operand (a base or index in r8..r15) cannot be encoded,
  so it is not a gap.

**Encoder, model, Kraken.** None of them changed (no G-enc rows). The upstream-ops files changed
only by the append above. T3 needs no new CPU feature.

## Stage T4 as landed

**Scope asked.** (1) One-operand `mul`/`imul` on memory at W8/W16 (4 cells) and two-/three-operand
`imul` at W16 with a memory source (2 cells); (2) `shld`/`shrd` at W16, register and memory, by
imm8 and `cl` (8 cells); (3) `btc` with a memory destination (`btc [m], imm8`, `btc [m], r`),
and `bts` with a memory base and `btc` with a memory source if Kraken has those forms.

**Landed: 17 cells, all in `S_A` (pass 1: 6, pass 2: 4, pass 3: 7).** Counting: every memory
cell below has exactly one addressing variant, `[b + e]` or `[b + x*s + e]` with a register base
at address size 64 (no rip-relative, absolute or index-only mode, no address size 32), so the 17
cells are also 17 (cell, addressing-mode, address-size) variants; 13 of them have a memory operand
(6 `mul`/`imul`, 4 `shld`/`shrd`, 3 `btc`).

**Pass 1: 6 cells, batch `S_t4Mul` (appended to `S_A`).**

| cell | predicate | encoding | model lemma | simulation |
|---|---|---|---|---|
| `mul byte [m]` | `NarrowMulM .mul .W8` | `[REX] F6 /4` | `Model.T4.nmul8m_exec_run` | `instrSim_nmulM8 .mul` |
| `imul byte [m]` | `NarrowMulM .imul .W8` | `[REX] F6 /5` | `Model.T4.nimul8m_exec_run` | `instrSim_nmulM8 .imul` |
| `mul word [m]` | `NarrowMulM .mul .W16` | `66 [REX] F7 /4` | `Model.T4.nmul16m_exec_run` | `instrSim_nmulM16 .mul` |
| `imul word [m]` | `NarrowMulM .imul .W16` | `66 [REX] F7 /5` | `Model.T4.nimul16m_exec_run` | `instrSim_nmulM16 .imul` |
| `imul r16, word [m]` | `ImulRM16` | `66 [REX] 0F AF /r` | `Model.T4.nimul_rm16m_exec_run` | `instrSim_imulRM16` |
| `imul r16, word [m], imm` | `ImulRMI16` | `66 [REX] 6B /r ib`, `66 [REX] 69 /r iw` (every hint) | `Model.T4.nimul_rmi16m_exec_run` | `instrSim_imulRMI16` |

The memory operand is S5's: `[b + e]` or `[b + x*s + e]` with a register base at address size 64
(`memR b ix e`; an index `rsp` is not encodable, so the proof is vacuous there). Count command:
`grep -c '^def .*B : Instr' KrakenRefinement/Sim/Forms/T4/Classify.lean` = 6, one classifier per
disjunct of `S_t4Mul` (`KrakenRefinement/Sim/Forms/T4.lean`).

Files: `Model/Forms/T4/{MulM,ImulM}.lean` (model handlers after decode: twins of S6's register
lemmas taking S5's `OperandRead` and the displacement length), `Sim/Forms/T4/{MulM,ImulM}.lean`
(Kraken effects by `Iff.rfl`; the proofs join S5's memory-source recipe with S6's narrow register
writes), `Sim/Forms/T4.lean` (`S_t4Mul`, `instrSim_t4Mul`), `Sim/Forms/T4/{Classify,Sound}.lean`,
`Ext/T4Mul.lean` (embedding by `ext_embed`, test program, `t4MulB_rejects`),
`Ext/T4MulWitness.lean` (`headline_ext_t4Mul_witness`: a Kraken run through all seven directives
of `t4MulProg`, every cell at least once, register values computed independently in Python from
the x86 definitions and checked by kernel evaluation). Shared-file appends: one import and one
disjunct in `Ext/Set.lean`, one import and one `exact` in `HeadlineExt.lean`,
`t4Mul_not_upstreamOp` in `Ext/UpstreamOps/A.lean` (no guard narrowed: no upstream operation
is admitted), the axiom checks in `test/headline/Axioms.lean`, the root imports.

**Pass 2: 4 more cells, batch `S_t4Shxd16` (appended to `S_A` after `S_t4Mul`).** `shld`/`shrd`
with a 16-bit register destination and a 16-bit register source, by imm8 and by `cl`, at every
count (no side condition on the count):

| cell | predicate | encoding | model lemma | simulation |
|---|---|---|---|---|
| `shld r16, r16, imm8` | `ShxdI16 true` | `66 [REX] 0F A4 /r ib` | `Model.T4.shxd16_ib_exec_run` | `instrSim_shxdI16 true` |
| `shld r16, r16, cl` | `ShxdCL16 true` | `66 [REX] 0F A5 /r` | `Model.T4.shxd16_cl_exec_run` | `instrSim_shxdCL16 true` |
| `shrd r16, r16, imm8` | `ShxdI16 false` | `66 [REX] 0F AC /r ib` | `Model.T4.shxd16_ib_exec_run` | `instrSim_shxdI16 false` |
| `shrd r16, r16, cl` | `ShxdCL16 false` | `66 [REX] 0F AD /r` | `Model.T4.shxd16_cl_exec_run` | `instrSim_shxdCL16 false` |

The count splits four ways (`Sim.T4.shxd16_sim`): masked count 0 (nothing changes), 1 (OF
defined), 2..16 (OF and AF undefined in both), 17..31. Above 16 Kraken's status and value are
`undefined`, which `Effects.All` reads as "for every status and every 16-bit value"; the model's
`shld_spec_16`/`shrd_spec_16` returns `result_undefined? = true` and `x86_shld_shrd` writes
`undef_read`. The exec lemma exposes the model's choice state after the draw as an existential
(`cs0`, `v`), and the proof instantiates Kraken's universally quantified status with the six
flags the model writes and Kraken's value with the low word of the model's draw. Count command:
`grep -c '^def .*B : Instr' KrakenRefinement/Sim/Forms/T4/ClassifyShxd16.lean` = 4, one
classifier per disjunct of `S_t4Shxd16` (`KrakenRefinement/Sim/Forms/T4/Shxd16Forms.lean`).

Files: `Model/Forms/T4/Shxd16Spec.lean` (spec lemmas `shld16_spec_*`, `shrd16_spec_*` at the
four count classes), `Model/Forms/T4/Shxd16.lean` (the handler after decode, imm8 and `cl`),
`Sim/Forms/T4/Shxd16K.lean` (Kraken effects by `Iff.rfl`), `Sim/Forms/T4/Shxd16.lean`
(`shxd16_sim`), `Sim/Forms/T4/Shxd16Start.lean` (fetch and decode from the encoder's bytes),
`Sim/Forms/T4/Shxd16Forms.lean` (`S_t4Shxd16`, `instrSim_t4Shxd16`),
`Sim/Forms/T4/{ClassifyShxd16,SoundShxd16}.lean`, `Ext/T4Shxd16.lean` (embedding, test program,
`t4Shxd16B_rejects`), `Ext/T4Shxd16Witness.lean` (`headline_ext_t4Shxd16_witness`: a Kraken run
through `shld ax, cx, 4`, `shld dx, si, cl`, `shrd bx, dx, cl` and `shrd r9w, r10w, 20`, the
last at a count above 16, so Kraken's result there is any value; register values computed
independently in Python, `test/hw/t4/wit2/w.py`, and the bytes checked against GNU `as`).
Shared-file appends as for `S_t4Mul`: import and disjunct in `Ext/Set.lean`, import and `exact`
in `HeadlineExt.lean`, `t4Shxd16_not_upstreamOp` in `Ext/UpstreamOps/A.lean`, axiom checks, root
imports.

**Pass 3: 4 more cells, batch `S_t4Shxd16M` (appended to `S_A` after `S_t4Shxd16`).**
`shld`/`shrd` with a 16-bit memory destination `[b + ix + e]` (register base, optional index,
address size 64) and a 16-bit register source, by imm8 and by `cl`, at every count:

| cell | predicate | encoding | model lemma | simulation |
|---|---|---|---|---|
| `shld word [m], r16, imm8` | `ShxdMI16 true` | `66 [REX] 0F A4 /r ib` | `Model.T4.rmw_shxd16_ib_run` | `instrSim_shxdMI16 true` |
| `shld word [m], r16, cl` | `ShxdMCL16 true` | `66 [REX] 0F A5 /r` | `Model.T4.rmw_shxd16_cl_run` | `instrSim_shxdMCL16 true` |
| `shrd word [m], r16, imm8` | `ShxdMI16 false` | `66 [REX] 0F AC /r ib` | `Model.T4.rmw_shxd16_ib_run` | `instrSim_shxdMI16 false` |
| `shrd word [m], r16, cl` | `ShxdMCL16 false` | `66 [REX] 0F AD /r` | `Model.T4.rmw_shxd16_cl_run` | `instrSim_shxdMCL16 false` |

The model lemmas are S4b's `rmw_shxd_ib_run`/`rmw_shxd_cl_run` at operand size 2 for every spec
result `(res, u, out, undef)`: the run is a `WurStore` (flags, then the 2-byte store at the
effective address) of the low word of some `v` with `u = false → v = res`; for `u = true` (count
above 16) `v` is the handler's `undef_read` draw, and the draw's advance of the choice state is
absorbed by `WurStore`'s existential final choice state. Kraken's side is `ShxdKOut16`
(`Sim/Forms/T4/Shxd16MK.lean`): S4b's `ShxdKOut` up to count 16, every status and every word
above 16; `shxd16_mem_all` derives it from Kraken's `.shld`/`.shrd`; `xagree16` matches the
model's spec (pass 2's `shxd16_spec_*`) against it for every count below 32, and the simulation
(`instrSim_shxdM16`, `Sim/Forms/T4/Shxd16M.lean`) is S4b's `instrSim_shxdM` with BitCount's
`decode_mem` under prefix `66` and S4b's `rmw_finish_wur`. Count command:
`grep -c '^def .*B : Instr' KrakenRefinement/Sim/Forms/T4/ClassifyShxd16M.lean` = 4, one per
disjunct of `S_t4Shxd16M`. Hardware: the `shld16m`/`shrd16m` rows of `test/hw/t4/run.out`
(pass 1, imm8 and `cl`, with and without an index): 87 agree each, 47 each above count 16
`kraken-undefined` with the model's `undef_read` value equal to the CPU off the undefined bits.

Files: `Model/Forms/T4/Shxd16M.lean`, `Sim/Forms/T4/{Shxd16MK,Shxd16M,ClassifyShxd16M,
SoundShxd16M}.lean`, `Ext/T4Shxd16M.lean` (embedding, test program, `t4Shxd16MB_rejects`:
register form, 32-bit memory form, address size 32, no base), `Ext/T4Shxd16MWitness.lean`
(`headline_ext_t4Shxd16M_witness`: `shld word [rsi], cx, 4`, `shld word [rsi + 2], dx, cl`,
`shrd word [rsi + r8*2 + 2], bx, cl`, `shrd word [rsi + 6], r10w, 20` from memory
`34 12 78 56 bc 9a f0 de`, cl = 0x21 (masked to 1); Kraken stores 0x234A, 0xACF1, 0x4D5E and
then any word at 0x600006; values computed independently in Python, `test/hw/t4/wit3/w.py`, bytes
equal to GNU `as`). Shared-file appends as before (`Ext/Set.lean`, `HeadlineExt.lean`,
`t4Shxd16M_not_upstreamOp` in `Ext/UpstreamOps/A.lean`, axiom checks, root imports).

**Pass 3, continued: 3 cells, batch `S_t4BtcM` (appended to `S_A` after `S_t4Shxd16M`).**
`btc` with a memory destination `[b + ix + e]` (register base, optional index, address size 64)
and an imm8 bit offset:

| cell | predicate | encoding | model lemma | simulation |
|---|---|---|---|---|
| `btc word [m], imm8` | `BtcMI .W16` | `66 [REX] 0F BA /7 ib` | `Model.T4.rmw_btc_ba_run` (size 2) | `instrSim_btcMI .W16` |
| `btc dword [m], imm8` | `BtcMI .W32` | `[REX] 0F BA /7 ib` | `Model.T4.rmw_btc_ba_run` (size 4) | `instrSim_btcMI .W32` |
| `btc qword [m], imm8` | `BtcMI .W64` | `REX.W 0F BA /7 ib` | `Model.T4.rmw_btc_ba_run` (size 8) | `instrSim_btcMI .W64` |

`btc` is an operation upstream Kraken added, so the guard is narrowed as stages S1 and S3 did:
`upstreamOpB` (`Ext/UpstreamOps/Guard.lean`) gains three `false` arms (`btc [reg + ix + e], imm`
at address size 64, widths 16/32/64), and the conjunct `∀ m x, ¬ S_extX (.btc (.mem m) x)` of
`not_extX_upstream_ops` is replaced by the three true guards `btc_mem_reg_not_extX` (register or
memory offset), `btc_mem_aw_not_extX` (address size other than 64) and `btc_mem_nobase_not_extX`
(no register base); the 8-bit conjunct is unchanged. The model lemma (`Model/Forms/T4/BtcM.lean`) runs
`x86_bt_bts_btr_btc_0f_ba` on memory: load, imm8 fetch after the displacement, CF from bit
`imm8 mod 8·sz`, four drawn flags (existential with the final choice state), store of the word
with that bit complemented (`btc_val`). The model computes the effective address with one
immediate byte; off rip-relative addressing that changes nothing (`Model.Sse.effective_addr_imm`).
Kraken (`btcm_all`, `Sim/Forms/T4/BtcMK.lean`): the generic arm of `.btc` (an immediate offset is
not bit-string addressed): load, toggle bit `imm mod width`, every status with CF the old bit and
ZF kept, store; the simulated outcome takes the model's four drawn bits. The simulation
(`instrSim_btcMI`, `Sim/Forms/T4/BtcM.lean`) uses BitCount's `decode_mem` with prefix `[]` or
`66` and `rmw_finish_res` (S4's `rmw_finish_st` with the model's result state given). Count
command: `grep -c '^def .*B : Instr' KrakenRefinement/Sim/Forms/T4/ClassifyBtcM.lean` = 3.
Hardware: the `btc [m], imm8` rows of `test/hw/t4/run.out` (pass 1): 26 agree at each width.
Witness `headline_ext_t4BtcM_witness` (`Ext/T4BtcMWitness.lean`, through `headline_ext`): `btc word [rsi], 3`,
`btc dword [rsi + 4], 33`, `btc qword [rsi + r8*8], 255` from memory
`34 12 00 00 ef cd ab 89 ef cd ab 89 67 45 23 01`; Kraken stores 0x123C, 0x89ABCDED and
0x8123456789ABCDEF (bits 3, 1, 63); values computed independently in Python, `test/hw/t4/wit4/w.py`,
bytes equal to GNU `as` (which rejects `-1` as the imm8, hence 255). Shared-file appends: import
and disjunct in `Ext/Set.lean`, import and `exact` in `HeadlineExt.lean`, `t4BtcM_not_upstreamOp`
in `Ext/UpstreamOps/A.lean`, axiom checks, root imports; plus the guard narrowing above. The
independent values and assembler output of all four witnesses are in `test/hw/t4/wit1..wit4`
(`test/hw/t4/WITNESSES.md`).

**Encoder.** `Enc.btcAnyOp` (`Encoder/Core.lean`): the `btc` arm now also emits `btc [m], r`
(`0F BB /r`) and `btc [m], imm8` (`0F BA /7 ib`); register destinations still go through S3's
`Enc.btcOp` unchanged (the S3 proofs build unmodified). It was needed for the hardware vectors of
part (3). The `btc [m], imm8` arm is now proved (`S_t4BtcM`); the `btc [m], r` arm emits a form in
no instruction set, with two recorded model defects (I-110, I-111), and is checked only by G-enc
(DESIGN §4.3). G-enc rows: `test/genc/t4/` (`BtcMem.lean`, `btcm_check.py`, `btcm_check.out`): 3,630
rows, 3,564 equal to GNU as and to LLVM MC, 33 cause F4 (absolute address at address size 32),
33 not encoded (`64(%rip)` without a label, shared `memMod`), 0 differ (`doc/evidence/genc.md`,
section "Stage T4").

**Hardware vectors** (`test/hw/t4/`: `gen.py` → `cases.tsv`, `run.sh`, `summarize.py`,
`run.out`, `cmp.jsonl.gz`, `mutate.out`). 914 one-instruction vectors, CPU vs Kraken vs the
executed model. Command: `test/hw/t4/run.sh WORKDIR 12` (repo root). Result (`run.out`):
* every row of a proved cell agrees: `mulm8` 28, `imulm8` 28, `mulm16` 28, `imulm16` 28,
  `imul16rm` 23, `imul16rmi` 40, plus one page-fault probe per one-operand cell (all three sides
  fault);
* `shld`/`shrd` W16 (4 × 134): 87 agree each; the 47 each at a masked count above 16 are
  `kraken-undefined` (Kraken's value is `undefined`), and in all 188 the model's result is
  `undef_read` and equals the CPU off the undefined bits; no row disagrees;
* `btc [m], imm8` at W16/W32/W64: 26 agree each, plus a heap-end probe each (all sides fault);
* `btc [m], r` at W16/W32/W64: 98 agree (offsets up to ±2^34 bits); 6 MODEL WRONG probes (I-110)
  and 6 further probes agree;
* `btc` at address size 32: 5 agree, 3 MODEL WRONG (I-111);
* the mutation self-test (`mutate.out`) catches every mutated store (301 of 301) and flag
  (772 of 772) among the agreeing rows.
No vector shows a Kraken defect.

**Model defects found** (both in `btc [m], r`, both by reading the Sail translation only):
* I-110 (`issues/110-model-btc-bitstring-width/`): the model reads and writes the one byte that
  holds the bit; the CPU and Kraken the operand-size word. A word straddling into an unmapped page
  faults on the CPU and in Kraken, not in the model (6 vectors). Vacuous for the refinement there
  (Kraken fails), but a proof must relate a 1-byte model store to Kraken's `w`-byte store.
* I-111 (`issues/111-model-btc-addr32-wrap/`): at address size 32 the model does not wrap the bit
  address at 2^32; the CPU and Kraken do (3 vectors where the model faults and the CPU and Kraken
  complete). A simulation proof of that form at address size 32 is false.
The executed model's outcome on the nine probes, by Lean evaluation (`RunT4.lean`'s `#eval` on
`test/hw/t4/issues/i110.tsv`, `i111.tsv`; `test/hw/t4/issues/run.sh`), is in
`test/hw/t4/issues/i110.out` and `i111.out`.

**Not done** (of the 20 cells planned: 17 landed, 3 not):
* `btc [m], r` at W16/W32/W64, address size 64 (3 cells). Vectors agree in range; the proof needs
  a lemma that the model's 1-byte store (I-110) equals Kraken's `w`-byte store of the toggled
  word, and was not written. At address size 32 the form is excluded for I-111. (Proved in round
  4, EXTEND-4 Stage P2: `S_p2BtcMR`, with a register base; the lemma is `Model.P2.wrN_one_btc`.)
* `bts` with a memory base and `btc` with a memory source: not planned, because neither is a form.
  Kraken's `bt`/`bts` take a register base (`base : Reg w`), so a `bts [m]` instruction has no
  Kraken AST; x86 has no `btc r, m` encoding (the `0F BB` memory operand is the bit base).
* `btc [m], r`, `btc [m]` at address size 32 or without a register base, and `btc byte [m]` stay
  outside every instruction set (`not_extX_upstream_ops`, narrowed in pass 3).

## Stage T5 as landed (`S_rmwAny`, `S_rmwAny32`, `S_bitCountAny32`)

Stage T5 had three items:

1. the read-modify-write cells of S4 and S4b at the other address-size-64 modes, rip-relative
   and base-less;
2. the same cells at address size 32 with any operand, if the budget allowed;
3. the 12 bit-count memory cells at address size 32.

**All three items are landed**: item 1 in pass 1 (`S_rmwAny`, the sections up to "Pass 2"),
item 2 in pass 2 (`S_rmwAny32`, section "Pass 2"), item 3 in pass 3 (`S_bitCountAny32`, section
"Pass 3"). Their hardware vectors are in `test/hw/t5/` and all agree.

**The one statement change of the stage** is in pass 3: the upstream-operation guard
`Ext.not_extX_upstream_ops` and `upstreamOpB` are narrowed, because the bit counts at address
size 32 (except with a `rip` base) are now in `S_A`. Passes 1 and 2 change no existing statement.

### What is proved

The new batch is **`S_rmwAny`**, appended to `S_A` (`Sim/Forms/RmwAny.lean`). It has six
sub-batches, one per S4/S4b family. Each takes the parameters of its S4 batch, and each states
its memory operand as **any `mA : AddrExpr`** at address size 64: a base register with an
optional index (the S4 operands), rip-relative, absolute `[disp32]`, and index-only
`[x*s + disp32]`. There is one generic predicate and one `InstrSimFor` theorem per family and
operand kind, quantified over the operation, the width and `mA`, as S4's are. "Any operand"
means any operand `Enc.memMod .W64` encodes: the predicates themselves admit every `mA`, including
shapes with no encoding (a `rip` base with an index, an `rsp` index), which `ff_gshape` closes by
contradiction from the failed encoding, as S4's predicates already do for an `rsp` index. Pass 2
excludes its unencodable `rip` base in the predicate instead (D9 of the defence) but still admits
an `rsp` index, closed by `ff_gshape32` from the failed encoding as here; the asymmetry is not a
soundness matter.

| sub-batch | predicates (`Sim/Forms/RmwAny/`) | S4/S4b original | cells |
|---|---|---|---|
| `S_rmwAluAny` | `BopMRAny`, `BopRMAny`, `BopMIAny` (`Alu.lean`) | `S_rmwAlu` | 80 |
| `S_rmwCarryAny` | `CopMRAny`, `CopRMAny`, `CopMIAny` (`Carry.lean`) | `S_rmwCarry` | 24 |
| `S_rmwUnaryAny` | `UopMAny` (`Unary.lean`) | `S_rmwUnary` | 16 |
| `S_rmwShiftAny` | `SopMAny` (`Shift.lean`), W32/W64 | `S_rmwShift` | 28 |
| `S_rmwShiftNAny` | `SopMNAny` (`ShiftN.lean`), W8/W16, with S4's `NCount` | `S_rmwShiftN` | 20 |
| `S_rmwShxdAny` | `ShxdMAny` (`Shxd.lean`), W32/W64 | `S_rmwShxd` | 8 |

`instrSim_rmwAny` is the one-step simulation. It is the `instrSim_or` chain of the 10 family
theorems: `instrSim_bopMRAny` … `instrSim_shxdMAny`. The narrow rotates keep S4's count side
condition: a literal count within the rotation bound, and no `cl` count (I-6). The classifier is
`rmwAnyB` (`KrakenRefinement/Sim/Forms/RmwAny/Classify.lean`, light: Kraken only). Its soundness is `rmwAnyB_sound`
(`KrakenRefinement/Sim/Forms/RmwAny/Sound.lean`). The sub-classifiers are S4's patterns with `.mem _` for the base-register
pattern. Each soundness lemma names its own disjunct, so soundness does not depend on where
`S_rmwAny` sits in `S_A`. `Ext/RmwAny.lean` has:

- `rmwAny_le_ext`, which embeds the batch in `S_ext` by `ext_embed`;
- `progIn_ext_of_rmwAny`;
- `rmwAnyProg`, 180 instructions that cover every one of the 176 cells. The operands cycle
  through rip-relative, absolute, index-only with a 64-bit and a 32-bit index, and base + index;
- three checks by kernel evaluation:
  - `rmwAnyProg_classified`;
  - `rmwAnyProg_encodes`: every instruction has an encoding;
  - `rmwAnyB_rejects`: the classifier rejects address size 32, the narrow rotates by `cl` or past
    their bound, `shld` at 16 bits, register forms and `mov`.

### How (S7's recipe "How to extend a memory form to all modes", applied to S4)

- **Kraken** (`KrakenRefinement/Sim/Forms/RmwAny/Kraken.lean`). `kAny k regs mA` is S7's `krAddrAny` at directive `k`. The
  `…_all` lemmas of S4/S4b are restated over `mA`: `bop_mr_any` … `shxd_mem_any`. The load and
  the store use the one address `kAny`, because Kraken computes both from the same registers and
  the operation writes no register before the store. `kAny_reg` shows that `kAny` is `kA` for a
  base register.
- **Encoder** (`KrakenRefinement/Sim/Forms/RmwAny/Enc.lean`). S4's encoder lemmas are restated over `mA`: `enc_bop_mrAny` …
  `forms_shxdAny`. `ff_gshape` (`KrakenRefinement/Sim/Forms/RmwAny/Decode.lean`) replaces `ff_ashape_ix` and resolves the
  encoder's candidate list to a `GShape`.
- **Decode** (`KrakenRefinement/Sim/Forms/RmwAny/Decode.lean`). `mem_decode_any` is S4's `mem_decode` on S7's `operand_any`.
  It has no no-rip clause, and it states the effective address `hea` for every immediate count
  `k` equal to the tail's length.
- **Model runs with an immediate** (`Model/Forms/RmwAny/ExecK.lean`). The model passes the
  number of immediate bytes to `x86_effective_addr`. This matters only for a rip-relative
  operand, which is relative to the end of the instruction. The `_k` twins `rmw_ei_run_k`,
  `rmw_grp2_ib_run_k`, `rmw_grp2b_ib_run_k`, `rmw_shxd_ib_run_k` and `rmw_shxd_cl_run_k` drop
  S4's `hnr` (no rip base) and take `hea` at the count the handler passes:
  - `bits_of_int isz 3` for `80`/`81`/`83`/`F6`/`F7`;
  - `1#3` for `C0`/`C1 ib`, whose handler passes `0b001#3` after an `if (false || true)`. That
    `if` needs `Bool.false_or`, `BitVec.reduceBEq` and `↓reduceIte` in the simp set;
  - `bits_of_int 1 3` for `0F A4/AC ib`;
  - `bits_of_int 0 3` for `0F A5/AD`.

  The runs without an immediate (`[m],r`, `r,[m]`, the unary `F6`/`F7`/`FE`/`FF`, group 2 by 1 or
  `cl`) already took `hea` at `0#3` without `hnr`, so they are reused unchanged.
- **Proofs.** They are S4's, transformed mechanically by the scripts in `test/hw/t5/tools/`:
  - `anyify.py` replaces the binders and the operand;
  - `encfix.py` rewrites the encoder lemmas;
  - `ktwin.py` writes the `_k` model twins;
  - `proofany.py` makes the proof substitutions.

  A few edits were made by hand: the `hea` arguments of the immediate forms, `GShape` in the
  shift-double `change`, and `krAddrAny` in the shift finishing lemmas. The scripts are the record
  of how the files were made. They are not meant to be rerun in place.

### Shared files (all edits are appends)

- `Ext/Set.lean`: one `import` and the disjunct `∨ Sim.Rmw.S_rmwAny i` at the end of `S_A`.
- `HeadlineExt.lean`: one `import` and `| exact Sim.Rmw.instrSim_rmwAny` at the end of
  `instrSim_A`.
- `Ext/UpstreamOps/A.lean`: `rmwAny_not_upstreamOp` (by `upstream_guard`), appended to the
  `upstream_cases` list of `A_not_upstreamOp`. The statement of `A_not_upstreamOp` is unchanged.
- `test/headline/Axioms.lean`: two imports and 45 `#check_std_axioms`/`#check_axioms_le` lines,
  plus a concrete `SailChoice` instance of the last witness.
- The root `KrakenRefinement.lean`.

No existing statement changed in this pass. `Ext.not_extX_upstream_ops` is untouched by it,
because none of its new forms is an upstream-only operation (pass 3 narrows the guard; see
"Pass 3").

**Overlap.** Six cells were already at every address-size-64 operand in S7's `S_addrAny`:
`XorRM64Any`, `XorMR64Any`, `XorMI8Any`, `CmpMI8Any`, `AdcRM64Any` and `SbbRM64Any`. `S_rmwAny`
covers them again, through its generic predicates. This is harmless.

### Counts (EXTEND-ABC §1.7)

Command: `python3 -I test/hw/t5/count.py`. Its output is stored in `test/hw/t5/count.out`. The
script reads `rmwAnyProg`, which `rmwAnyProg_classified` checks against the classifier, and maps
each instruction to its cell (operation, kind, width; the count kind for group 2 and
`shld`/`shrd`).

- **Cells in `S_rmwAny`: 176.** By family: ALU 80, carry 24, unary 16, group 2 at W32/W64 28,
  group 2 at W8/W16 20, `shld`/`shrd` 8. These are S4's and S4b's 176 cells. 170 of them were new
  at S4/S4b; the other 6 were proved earlier. No cell is new at this stage: every cell was proved
  before with a base-register operand.
- **New (cell, mode) variants: 340.** The 6 cells S7 had at every operand are subtracted, and
  each of the other 170 cells gains its rip-relative and its base-less variant: 170 × 2 = 340.
  This closes EXTEND-2's Not-done row "the read-modify-write cells of S4 and S4b at the other
  modes" for address size 64 (its "340 variants").

### Hardware vectors (`test/hw/t5/`, written before the proofs)

`gen.py` writes `cases.tsv`, 2,700 cases (`grep -c . test/hw/t5/cases.tsv` gives 2701, including
the header). `run.sh` runs them through the s4 tooling (`RunCases.lean`, `runner.c`, `hw.py`),
and `summary.py` tallies them. The stored results are `run.out`, `cmp.jsonl.gz` and `mutate.out`.

- Modes:
  - address size 64: `rip` (the GOT slot through `F@GOTPCREL(%rip)`), `abs`, `ix1`, `ix8x`
    (REX.X index) and `ix2x`;
  - address size 32, for items 2 and 3: `a32b`, `a32i`, `a32n`, `a32x` and `a32xx`. `a32x` is the
    32-bit wrap: `0x600010 + ebp` with rbp = -0x10. In `a32xx` the upper half of r13 is dropped.
- **2,698 of 2,698 `-in` cases agree.** That is CPU = Kraken = model, undefined-aware. Every
  (family, mode) row of `run.out` is all `agree`. Every cell has an agreeing vector at every mode:
  176 per address-size-64 mode and 188 per address-size-32 mode (176 + the 12 bit counts).
- **Two probes, `ripc`, rip-relative near the code** (`end(%rip)`, the byte after the
  instruction):
  - `addl $5, end(%rip)`: the CPU faults (write to the read-only code page), the model faults and
    Kraken fails. This vector agrees.
  - `cmpl $5, end(%rip)`: the CPU reads the code byte, and both the model and Kraken refuse.
    This vector is COMMON-MODE.

  The COMMON-MODE result is the known scope limit, not a defect: code bytes are not data memory
  (`CodeDisjoint`; the `R` relation keeps code out of `dmem`, and the model's app view likewise).
  It is the same kind as the page-granularity COMMON-MODE vector of `doc/evidence/hw-model.md`.
  Kraken and the model agree with each other, and no statement admits such a state.
- **Mutation self-test** (`mutate.out`): every mutated store (1,792) and every mutated flag
  (2,698) is caught.

### Witness through `headline_ext` (`Ext/RmwAnyWitness.lean`)

`rmwAnyWProg` is six directives, one per family, each at an operand S4 did not have. Its 45 bytes
are equal to GNU `as` (`rmwAnyWImage_check`). The operands are:

- rip-relative `add dword [rip + 0x1feffa], eax`;
- absolute `adc dword [0x600000], 5`;
- index-only `neg dword [rcx*8 + 0x10]`;
- rip-relative with an immediate after the displacement `shl dword [rip + 0x1fefe4], 3`
  (`C1 /4 ib`);
- index-only with REX.X `rol byte [r13*4 - 8], 3`;
- rip-relative with an immediate `shld dword [rip + 0x1fefd3], eax, 4`.

Each operand addresses 0x600000. `w_step_k` is one Kraken step of directive `k` from `wStart r k`.
That start state has the four bytes `01 00 00 00` at 0x600000 and the flags clear. The step
stores 6, 6, -1, 8, 8 and 0x10 respectively and reaches directive `k + 1`, for every choice of
the undefined flags. `headline_ext_rmwAny_witness_0` … `_5` apply `headline_ext` to each run
through `rmwAnyW_headline`, with every premise discharged: `ProgIn` from the classifier,
`Encodable`, and `R` by `rTotal`.

### Pass 2: item 2, the same cells at address size 32 (`S_rmwAny32`)

The new batch is **`S_rmwAny32`**, appended to `S_A` after `S_rmwAny` (`Sim/Forms/RmwAny32.lean`).
Its sub-batches are those of `S_rmwAny` at address size 32 (`Instr.regular .W32 w`, encoded
`67 …`), with the same parameters: `BopMRAny32` … `ShxdMAny32` (`Sim/Forms/RmwAny32/`). Each
predicate takes any operand `mA : AddrExpr` with `mA.base ≠ some .rip`: a base register with or
without an index, absolute `[disp32]`, index-only `[x*s + disp32]`. A `rip` base at address size
32 (eip-relative) has no Kraken encoding: `ff_gshape32` (`KrakenRefinement/Sim/Forms/RmwAny32/Decode.lean`) derives
`A.base ≠ some .rip` from any successful address-size-32 encoding, and
`rmwAny32_rip_unencodable` checks one instance by kernel evaluation. So the conjunct loses no
encodable instruction; it removes the `rip` base only. The predicates still admit one shape with no
encoding, an `rsp` index (they constrain `mA.base`, not `mA.idx`): `ff_gshape32` concludes
`AOk A`, which rules out an `rsp` index, from a successful encoding, so that case is closed by
contradiction from the failed encoding, as in pass 1 and S4. S7's address-size-32 predicates
exclude `rip` the same way (`Option.map RegOrRip.reg bo`).

**How** (S7's "How to extend a memory form to address size 32 with any operand", applied to the
pass-1 files):

- **Model** (`Model/Forms/RmwAny/Exec67.lean`, `Shift67.lean`): the 14 runs the pass-1 proofs use
  (`rmw_eg_run`, `rmw_ge_run`, `rmw_ei_run_k`, `rmw_incdec_run`, `rmw_neg_run`, `rmw_not_run`, the
  group-2 runs by 1, `cl` and `ib` at W8 and wider, the two shift-double runs) get `_67` twins: the
  prefix word has `adr = 67`, so the handler's `p4` is `true` and `hea` is taken at `p4 = true`;
  the segment register comes from `select_segment_register_pf67`. The proofs are unchanged
  otherwise (`test/hw/t5/tools/mk67.py`). The model's address-size-32 effective address is the
  64-bit sum truncated to 32 bits and zero-extended.
- **Kraken** (`KrakenRefinement/Sim/Forms/RmwAny32/Kraken.lean`): `kAny32 k regs mA` is `krAddrAny32` (the 32-bit sum,
  zero-extended) at directive `k`; `bop_mr_any32` … `shxd_mem_any32` are the pass-1 lemmas at
  `.W32` with the same proofs. Load and store use the one address `kAny32`.
- **Encoder and decode** (`KrakenRefinement/Sim/Forms/RmwAny32/Decode.lean`, `Enc.lean`): `ff_gshape32` is `ff_gshape` at
  address size 32 (bytes `67 ++ pre ++ REX ++ opc`, the `GShape` of `dispA32 mA`, the
  displacement as its address-size-32 literal; `rip` refused), `ff_one67` its base-less case.
  `mem_decode_any32` is `mem_decode_any` on S7's `operand_any32` and E5's `decode_one32`: `adr =
  67`, and `hea` at `p4 = true` equal to Kraken's `krAddrAny32`, for every immediate count (the
  operand is never rip-relative, so the count does not matter: `effaddr_imm_irrel`). The
  encoder lemmas `enc_bop_mrAny32` … `forms_shxdAny32` are the pass-1 ones at `.W32`
  (`enc32.py`).
- **Forms** (`KrakenRefinement/Sim/Forms/RmwAny32/{Alu,Carry,Unary,Shift,ShiftN,Shxd}.lean`): the pass-1 proofs with the
  substitutions above (`sim32.py`, then `norip32.py` for the no-rip conjunct). The shift-double
  proof was edited by hand: E5's `decode_two32` (prefix word `pfA`) and `operand_any32` in place
  of `decode_two`/`operand_any`, and `shxd_op_factsA` for the mandatory prefix under `pfA`.
- **Batch** (`batch32.py`): `instrSim_rmwAny32`, the classifier `rmwAny32B`
  (`KrakenRefinement/Sim/Forms/RmwAny32/Classify.lean`; each memory pattern of `rmwAnyB` split into `⟨none, _, _⟩` and
  `⟨some (.reg _), _, _⟩`, so a `rip` base is rejected), `rmwAny32B_sound` (each lemma names its
  own disjunct; the no-rip conjunct by `simp` on the matched base). `Ext/RmwAny32.lean`:
  `rmwAny32_le_ext` (`ext_embed`), `progIn_ext_of_rmwAny32`, `rmwAny32Prog` (`rmwAnyProg` at
  address size 32 with `[rbx - 0x10]` for the rip-relative operand: 180 instructions, the 176
  cells), and by kernel evaluation `rmwAny32Prog_classified`, `rmwAny32Prog_encodes`,
  `rmwAny32B_rejects` (a `rip` base at address size 32, address size 64, the narrow rotates by
  `cl` or past their bound, `shld` W16, register forms, `mov`) and `rmwAny32_rip_unencodable`.

**Shared files (appends only):** `Ext/Set.lean` (`import`, `∨ Sim.Rmw.S_rmwAny32 i` at the end of
`S_A`), `HeadlineExt.lean` (`import`, `| exact Sim.Rmw.instrSim_rmwAny32`),
`Ext/UpstreamOps/A.lean` (`rmwAny32_not_upstreamOp` by `upstream_guard`, appended to the
`upstream_cases` list: the line `rmwAny_not_upstreamOp]` becomes `rmwAny_not_upstreamOp,` +
`rmwAny32_not_upstreamOp]`), `test/headline/Axioms.lean` (2 imports, 46 lines and a concrete
`SailChoice` instance of `headline_ext_rmwAny32_witness_0`), the root file. No existing statement
changed in this pass; `Ext.not_extX_upstream_ops` is untouched by it (no form of this pass is an
upstream-only operation; pass 3 narrows the guard, see "Pass 3").

**Counts** (`python3 -I test/hw/t5/count.py`, `count.out`, the lines "address size 32"; read from
`rmwAny32Prog`): 176 cells at address size 32. S7 had 6 of them at address size 32 with any
operand (`XorRM64AAny`, `XorMR64AAny`, `XorMI8AAny`, `CmpMI8AAny`, `AdcRM64AAny`, `SbbRM64AAny`
in `S_addrAny`; `S_rmwAny32` covers them again). **170 new cells at address size 32, 340 new
(cell, mode) variants**: each gains a base-register variant (with or without an index) and a
base-less one (absolute or index-only), as S7 counted its address-size-32 variants. This closes
the address-size-32 part of EXTEND-2's Not-done row "the read-modify-write cells of S4 and S4b at
the other modes".

**Hardware vectors** (written in pass 1, before the proofs): the `a32b`, `a32i`, `a32n`, `a32x`,
`a32xx` rows of `run.out` for the families `alu`, `sh`, `shd`, `un`: 700 + 462 + 80 + 80 = 1,322
vectors, all `agree` (CPU = Kraken = model, undefined-aware), every one of the 176 cells at every
address-size-32 mode, including the 32-bit wrap (`a32x`) and a dropped upper half (`a32b`,
`a32i`, `a32xx`).

**Witness** (`Ext/RmwAny32Witness.lean`): `rmwAny32WProg`, six directives at address size 32,
one per family, 42 bytes equal to GNU `as` (`rmwAny32WImage_check`; `addr32` for the absolute
operand):

- `add dword [ebx - 0x10], eax` with rbx = 0xffffffff00600010 (the upper half dropped);
- `adc dword [0x600000], 5` (absolute);
- `neg dword [ecx*8 + 0x10]` with rcx = 0x1000bfffe (the 64-bit sum 0x800600000 wraps);
- `shl dword [esi + edi*2 + 4], 3` (base and index, `C1 ib`);
- `rol byte [r13d*4 - 8], 3` (index only, REX.X);
- `shld dword [ebx], eax, 4` (base only, `0F A4 ib`).

Each addresses 0x600000 after the truncation; `w32_step_k` is one Kraken step storing 6, 6, -1,
8, 8, 0x10 and reaching directive `k + 1`, for every choice of the undefined flags;
`headline_ext_rmwAny32_witness_0` … `_5` apply `headline_ext` with every premise discharged.

### Pass 3: item 3, the 12 bit-count memory cells at address size 32 (`S_bitCountAny32`)

The new batch is **`S_bitCountAny32`**, appended to `S_A` after `S_rmwAny32`
(`Sim/Forms/BitCount32.lean`): the twelve predicates `TzcntRM64Any32` … `BsrRM16Any32`
(`Sim/Forms/BitCount32/Forms.lean`), `tzcnt`, `lzcnt`, `popcnt`, `bsr` at 64, 32 and 16 bits
with a memory source at address size 32 (`Instr.regular .W32 w`, encoded `67 [66] [F3] [REX] 0F
op`), any operand `mA` with `mA.base ≠ some .rip`, as in pass 2 (S7's `enc_gshape32` derives
`A.base ≠ some .rip` from any successful address-size-32 encoding; `bitCountAny32_rip_unencodable`
checks the four operations with a `rip` base by kernel evaluation as examples).

**How** (the S7 any-operand proofs of `Sim/Forms/AddrAny/BitCount.lean`, at address size 32):

- **Model** (`Model/Forms/BitCount/Exec67.lean`): the prefix vectors `pfAF3`, `pfA66F3` after `67
  F3` and `67 66 F3` with their fields, and the four scans `pre67_F3_run`, `pre67_F3_rex_run`,
  `pre67_66_F3_run`, `pre67_66_F3_rex_run` (E5 had `67` and `67 66`); the 15 `_67` twins of the
  memory-source runs `tzcnt_m64_exec_run` … `bsr0_m16_exec_run` (`adr = 67`, the operand read
  `hrd` at `p4 = true`, `select_segment_register_pf67`; `test/hw/t5/tools/bc67.py`).
- **Decode** (`Sim/Forms/BitCount32/Decode.lean`): `pfAll67` (the four prefix strings after `67`),
  `scan_pre67`, `decode_mem67` (`decode_mem` after `67`, through E5's `fde_pre67_plain_run` and
  `twobyte67_modrm(_sib)_run`), `operand_mem_bytes67` (the read at `p4 = true`, E5's
  `operand_mem67_run`).
- **Forms** (`Sim/Forms/BitCount32/Forms.lean`): the S7 proofs with S7's `enc_gshape32` and
  `operand_any32` (address-size-32 operand facts, Kraken's address `krAddrAny32`), `decode_mem67`
  and the `_67` runs; the macro `bcm_sim_pre32` by hand, the rest by `bc32sim.py`.
- **Batch**: `instrSim_bitCountAny32`; the classifier `bitCountAny32B`
  (`KrakenRefinement/Sim/Forms/BitCount32/Classify.lean`, each cell split into `⟨none, _, _⟩` and `⟨some (.reg _), _, _⟩`, so
  a `rip` base is rejected) and `bitCountAny32B_sound` (`KrakenRefinement/Sim/Forms/BitCount32/Sound.lean`; each case names
  its own disjunct of `S_bitCountAny32`, and the batch enters `S_ext` by `ext_embed`, which does
  not depend on its position). `Ext/BitCount32.lean`: `bitCountAny32_le_ext`,
  `progIn_ext_of_bitCountAny32`, `bitCountAny32Prog` (24 instructions, every cell twice, operands
  `[rbx - 0x10]`, absolute, index-only with a 64-bit and a 32-bit index, base + index), and by
  kernel evaluation `bitCountAny32Prog_classified`, `bitCountAny32Prog_encodes`,
  `bitCountAny32B_rejects` (a `rip` base, 8 bits, address sizes 64 and 16, a register source,
  `add`).

**The upstream-operation guard is narrowed** (the one statement change of this pass; CONTEXT.md
allows it for a guard that the grown set makes false, as S1, S3 and S7 did). Before, the four
bit-count conjuncts of `Ext.not_extX_upstream_ops` read `∀ d m, aw ≠ .W64 → ¬ S_extX
(.regular aw w (.tzcnt d (.mem m)))`; with `S_bitCountAny32` in `S_A` that is false (a scratch
proof `old_tzcnt_guard_false`, outside the repository like the earlier ones, derives `False` from
it with `tzcnt rax, [rbx]` at address size 32; axioms `[propext]`). They now read `∀ d m, aw ≠
.W64 → (aw = .W32 → m.base = some .rip) → ¬ S_extX (…)`: the bit counts with a memory source stay
out at address sizes 16 and 8 and at address size 32 with a `rip` base. `upstreamOpB` stops
flagging the twelve cells at address size 32 with a base register or none (24 patterns
`⟨none, _, _⟩` / `⟨some (.reg _), _, _⟩` in its `false` block), so a `rip` base still falls to
the `true` catch-all. The 8-bit conjuncts and all others are unchanged. The proof of the four
conjuncts splits the operand and closes the `aw = .W32` case with the `rip` hypothesis.
`bitCountAny32_not_upstreamOp` (`Ext/UpstreamOps/A.lean`) is proved by hand, not by
`upstream_guard`: it splits the base and closes the `rip` case by the no-rip conjunct. A first
attempt put four `rip` patterns returning `true` at the top of `upstreamOpB`; `simp [upstreamOpB]`
then ran out of heartbeats on the guard's other conjuncts, so the patterns were moved into the
`false` block instead (no `maxHeartbeats` option added).

**Shared files:** `Ext/Set.lean` (`import`, `∨ Sim.BitCount32.S_bitCountAny32 i` at the end of
`S_A`), `HeadlineExt.lean` (`import`, `| exact Sim.BitCount32.instrSim_bitCountAny32`),
`Ext/UpstreamOps/A.lean` (the lemma, and the list line `rmwAny32_not_upstreamOp]` becomes
`rmwAny32_not_upstreamOp,` + `bitCountAny32_not_upstreamOp]`), `Ext/UpstreamOps/Guard.lean` and
`Ext/UpstreamOps.lean` (the narrowing above, with their docstrings), `test/headline/Axioms.lean`
(2 imports, 64 check lines and a concrete `SailChoice` instance of the witness), the root file; two
docstrings that said the address-size-32 bit counts stay out (`Ext/AddrAny.lean`,
`Sim/Forms/AddrAny/BitCount.lean`) are corrected.

**Counts** (`python3 -I test/hw/t5/count.py`, the "bit counts at address size 32" lines of
`count.out`, read from `bitCountAny32Prog`): 12 cells (4 operations × widths 64, 32, 16), none
proved at address size 32 before; **24 new (cell, mode) variants** (12 × {base register with or
without an index, base-less}), as S7 counted address-size-32 variants.

**Hardware vectors** (written in pass 1): the `bc a32b`, `a32i`, `a32n`, `a32x`, `a32xx` rows of
`run.out`, 60 vectors (every cell at every address-size-32 mode, including the 32-bit wrap and a
dropped upper half), all `agree`. Rerun in pass 3 on this CPU: `run.out` reproduced (see the
defence).

**Witness** (`Ext/BitCount32Witness.lean`): `bc32Prog`, one directive per operation, 38 bytes
equal to GNU `as` (`bc32Image_check`; `addr32` for the absolute operand):

- `tzcnt rax, [ebx - 0x10]` with rbx = 0xffffffff00600011 (upper half dropped; reads 0x600001,
  count 1);
- `lzcnt edx, [0x600004]` (absolute; 0x88078685, count 0, upper half of rdx cleared);
- `popcnt si, [ecx*8 + 0x10]` with rcx = 0x1000bffff (the 64-bit sum 0x800600008 wraps; 0x8a09,
  5, into the low word of rsi);
- `bsr r9, [r13d*4 - 8]` with r13 = 0xffffffff00180002 (index only, REX.X; 0x88078685f4030281,
  63).

`bc32_run` is a Kraken run through the four directives from `startBC32` (data `msBytes` at
0x600000), not `False` for any choice of the undefined flags; `headline_ext_bitCountAny32_witness`
applies `headline_ext` with every premise discharged and shows the model run is non-empty.

### Not done

| item | cells or variants | blocker, estimate |
|---|---|---|
| ~~item 2: the 176 read-modify-write cells at address size 32~~ | | done in pass 2 (above) |
| ~~item 3: the 12 bit-count memory cells at address size 32~~ | | done in pass 3 (above) |

No new issue: the hardware run found no disagreement, and no form was found false.

**For the coordinator** (files outside this stage's edit list that still describe the guard and
the Not-done list as before T5): `README.md`'s S7 bullet ("narrowed to address size 32 and 8
bits", about line 203); `doc/PORT-KRAKEN-MAIN.md` lines 34-41 (the stages that narrowed
`not_extX_upstream_ops`, without T5); `doc/design/EXTEND-2.md` about line 1742 (Not-done rows
for the bit counts at address size 32 and the read-modify-write cells at the other modes, now
closed by T5).

## Stage U2 as landed (hand-written SDM semantics)

**Why.** The x86isa model has no semantics for operations Kraken uses in the SHA-256 code paths
and in the AVX-512 code: legacy `pshufb`, `palignr`, `pblendw` and the SHA instructions (the
model's two-byte decoder sends `0F 38`/`0F 3A` to `unimplemented_three_byte_opcode_decode_and_execute`,
a `x86_model_error`), VEX `vmovd`/`vmovq` and `vpsrld` by an immediate (`vex_0f_execute` ends in
"Opcode Unimplemented in x86isa!"), and every EVEX instruction. On these the model's step fails,
so no refinement statement about them can be proved against the model alone. Stage U2 writes
their semantics by hand from the Intel SDM, compares it four ways, and adds a step that uses it
where the model fails. The vendored model is not edited.

### What landed

| file | content |
|---|---|
| `KR/Manual/Sdm.lean` | The data part of each instruction's SDM Operation section, transcribed statement by statement, each with its pseudocode quoted. SDM text: felixcloutier.com, the December 2023 SDM; the SHA functions Σ0, Σ1, σ0, σ1, Ch, Maj from FIPS 180-4 §4.1.2. |
| `KR/Manual/Decode.lean` | `decodeM`: the intercepted byte patterns (below), to `MDec` (operation, encoding, `KL`, `reg`, `rm`, `vvvv`, `imm8`, length). |
| `KR/Manual/Exec.lean` | `execM pc d : SailM Unit`: the faults, the data operation on `zmms` (legacy: bits 511:128 kept; VEX/EVEX: bits above the operation width cleared) or the general register (`rgfi`/`write_rgfi`; a 32-bit destination zero-extended), then `rip := pc + length`. The move pseudocode is quoted here. |
| `KR/Manual/Step.lean` | `interceptM`, `manualStep`, `xstepM σ := match xstep σ with some σ' => some σ' | none => manualStep σ`, `runNM`; `xstepM_of_not_intercepted`, `xstepM_of_xstep`, `runNM_of_runN`. |
| `KR/Manual/Statement.lean` | `StepSimForM`, `RefinementForM`, `InstrSimForM` (the existing statements with `runN` replaced by `runNM`), `refinementForM_of_refinementFor`, `instrSimM_of_instrSim`, the reduction `refinementM_of_stepSimM`, `stepSimM_of_instrSimM`, `instrSimM_or`, `instrSimM_mono`, `refinementForM_mono`. |
| `KR/Manual/Agree.lean` | Kraken's data operations equal the transcription for every input (table below). |
| `KR/HeadlineExtM.lean` | `headline_extX_M : RefinementForM Enc.encX S_extX` (from `headline_extX`); `headline_extM : RefinementForM Enc.encX S_extM` (pass 2, below) and `headline_extX_M_of_extM`. |
| `KR/Manual/SetD.lean` | `S_D` (the batches proved over `xstepM`, append-only), `S_extM := S_extX ∨ S_D`, `instrSimM_D`, the classifier `dB` (`dB_sound`), `D_not_extX` (no `S_D` instruction is in `S_extX`). |
| `KR/Manual/Sim/*.lean` | The per-form simulations over `xstepM` (pass 2): `Common.lean` (model failure, `interceptM`, `execM` under `UserMode64`, `sim_zmm_ripM`), `VexDecode.lean` (`decodeM` on the encoder's VEX bytes), `Zmm.lean`, `VexDispatch.lean`, `Vpsrld.lean`, `Vmovq.lean`, `VmovGpr.lean`; (pass 3) `LegacyDispatch.lean`, `Legacy.lean` (the six legacy cells), `EvexDispatch.lean` (the model fails on every EVEX instruction), `EvexDecode.lean`, `Evex.lean` (the 13 EVEX cells). |
| `KR/Manual/Witness.lean`, `WitnessLegacy.lean`, `WitnessEvex.lean` | `headline_extM_d_witness`, `headline_extM_l_witness`, `headline_extM_e_witness`: laid-out programs through the 7 VEX, 6 legacy and 13 EVEX cells, carried to `runNM` by `headline_extM`. |
| `KR/Ext/UpstreamOps/U2.lean` | `not_extX_u2_ops`: no instruction of `S_extX` has one of the 14 operations, so the new encoder arms change no program `headline_extX` covers. |
| `KR/Encoder/Vex.lean` | `u2Forms`: encoder arms for the 26 register forms; the `avxForms` arm that returned `none` for them now calls it (`subps`/`addps` stay `none`). |

**Design choice.** `xstepM` runs the model first and uses the manual semantics only where the model
fails on an intercepted pattern (rejected alternative: intercept first, which would let a manual
handler override a model step and change the meaning of existing statements). Hence a successful
model run is an `xstepM` run (`runNM_of_runN`), and `RefinementFor E S → RefinementForM E S` for
every encoder and set. Every existing statement is unchanged: the only pre-existing Lean files changed are the root
`KrakenRefinement.lean` (imports) and `KrakenRefinement/Encoder/Vex.lean` (the `avxForms` arm), and
`git diff 5267184 -- KrakenRefinement.lean KrakenRefinement | grep '^-' | grep -v '^---'` prints
only the three lines of the old `avxForms` `none` arm.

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

That is 26 cells (operation × width × operand kind, as EXTEND-ABC §1.7 counts them): 6 legacy, 7
VEX, 13 EVEX. Count: the 26 rows of the per-form table in `test/hw/u2/run_u2.out`
(`awk '/^form/{f=1;next} /^TOTAL/{f=0} f' test/hw/u2/run_u2.out | wc -l`). The C4 VEX prefix
requires map `0F` and X̄ = 1; EVEX requires P0[3:2] = 00, P1[2] = 1, z = 0, b = 0, aaa = 000,
L'L ≠ 11, W = 0, and vvvv = 1111 with V' = 1 where vvvv encodes no register. Anything else,
including every memory operand, LOCK and any other prefix order, is not intercepted: it falls
through to the model, whose step fails (`none`), as the CPU's #UD does for the reserved cases.
`test/u2/Guards.lean` checks 9 positive and 16 negative byte strings by `decide`.

**Faults.** For a register operand the SDM's classes reduce to: legacy (Type 4) #NM if CR0.TS,
#UD if CR0.EM, CR4.OSFXSR = 0 or the CPUID flag is 0; VEX/EVEX #NM if CR0.TS, #UD if the CPUID flag
is 0. `execM` raises them with `x86_fault`. **Not modelled, a deviation from the SDM (I-131):** the
VEX/EVEX #UD for CR4.OSXSAVE = 0 or XCR0 not enabling the state. The state has both (CR4.OSXSAVE is
bit 18 of `ctrs[4]`, XCR0 is `ctrs[16]`), and `UserMode64` pins both to 0, so the 20 VEX/EVEX
cells are proved in states where the SDM raises #UD (`osxsave_gap` pins this); the 6 legacy cells
are unaffected. This extends decision D-K (a), taken for the model's own VEX path, to hand-written
code and to EVEX; whether to accept it or to prove the cells under a separate pin with
OSXSAVE = 1, XCR0 = 0xE7 is an open decision (issues/131-manual-osxsave-xcr0). The CPUID flags come from the model's `feature_flags_fn`, which reports every feature.

### Comparisons

**(a) Transcription.** Every function in `Sdm.lean` and every move in `Exec.lean` quotes its SDM
pseudocode. Disclosure: before writing the transcription I had read Kraken's helper definitions
(`Semantics.lean` lines 186-300: `shuffleBytes`, `alignBytes`, `blendWords`, `Sha256.*`), so the
transcription is not independent of Kraken; comparison (b) is.

**(b) Independent reference.** A separate agent wrote `sdm-ref/ref.py` (Python, standard library,
from the SDM rev 093 PDF, cross-checked with the December 2023 web text; not committed here, it is
outside the repository) without seeing the Lean. The handlers were committed (f478760) before
`ref.py` was read. `test/u2/ref/RefCmp.lean` runs `manualStep` (decode, faults, handler, on a
model state from random registers) and `cmp.py` evaluates `ref.py` on the same operands:
`test/u2/ref/run.sh` (ten seeds × 1,000 cases; the first 256 cases of each seed take every
immediate). Result in `test/u2/ref/run.out`: 33 operations × 10,000 cases = 330,000, 0 disagreements (every `side` column ok); self-test 33 of 33 flipped results reported. The `side` column also checks that
every other register, rflags and rip are as expected. Self-test: one flipped Lean result per
operation is reported for every operation.

Disagreements resolved: none were found. The reference agent's README lists 15 places where the
SDM text is ambiguous; the ones that concern intercepted forms agree with the Lean reading (SHA
`+` modulo 2^32; SHA upper bits kept as for all legacy SSE; 7F with a register destination is the
register-copy form, upper bits cleared; a 32-bit general-register destination is zero-extended,
which the Lean writes and the reference leaves to the caller; `vpsrld` by imm8 ≥ 32 gives 0;
rotate count modulo 32).

**(c) Hardware.** `test/hw/u2/run_u2.sh` (AMD EPYC 9254, Zen 4): 1,000 cases per form, 26,000 in
all, each with random zmm0-31 and general registers (structured values one time in two), the
first 256 of each immediate form sweeping every immediate (so `palignr` 0/15/16/31/32+, every
`pblendw` mask, every `vprord` count, `vpsrld` counts ≥ 32 and all 256 `vpternlogd` immediates),
`swap` and `vex3` hints mixed in (the `7F` and `D6` opcodes, C4 prefixes). Per case the CPU's
full register file (hash of zmm0-31 and the 16 general registers) equals Kraken's, the CPU keeps the
six status flags (preset all set or all clear by seed parity, read back with `pushfq`; added in
review round 1), `xstepM` reaches
Kraken's registers with rip advanced and rflags kept, and the model alone fails: 26,000 of 26,000
on all four counts (`test/hw/u2/run_u2.out`). Self-test: run without the instruction, 24,740 of
the 26,000 cases differ (the rest are no-ops on their inputs, such as a move of a register onto
itself or a zero source). Misaligned `vmovdqa32` and the other memory forms (outside the manual
semantics): `test/hw/u2/align/run_align.out`, 154 cases, Kraken = CPU on 133; the 21 misaligned
SHA cases differ (I-130).

**(d) SHA-256 known answers.** `test/u2/sha/ShaKat.lean` computes SHA-256 with only the
transcribed `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2` and a
dword `paddd` (no `pshufd`: `palignr x, x, 8` replaces it), and checks by `#guard` "abc", the
448-bit message, the empty message and one million 'a' (FIPS 180-4 / NIST examples). The same
sequence in C intrinsics on this CPU (`test/u2/sha/sha_hw.c`, `sha_hw.out`): all four digests
right.

**(e) Proof of agreement with Kraken.** `Manual/Agree.lean` proves, for every input, that the data
operation of each Kraken instruction equals the transcription: `shuffleBytes_eq_pshufb128`,
`alignBytes_eq_palignr128`, `blendWords_eq_pblendw128`, `rounds2_eq`, `msg1_eq`, `msg2_eq`, and at
every width `prord_eq`, `psrld_eq`, `ternaryLogic_eq_pternlogd`.

**Encoder.** `test/genc/u2/` (`check.py` on `Rows.lean`): 2,009 rows (the six legacy operations
over 48 register pairs and seven immediates, the VEX moves with all 16 general registers, `vmovq`
and `vpsrld` over 48 pairs with `{vex3}` rows, the EVEX operations at three widths over 96 triples
of registers 0-31, 192 rows of `vmovdqu32`/`vmovdqa32` register moves at three widths under the
`swap` hint, written `vmovdqu32.s`/`vmovdqa32.s` so that both assemblers emit the `7F` form, and 9
control rows). GNU as 2.42 and LLVM MC: 2,000 agree under the row's hint (the 192 `swap` rows
byte-equal to the encoder's `7F` bytes), and the 9 control rows (memory operands, xmm16+ in VEX-only forms, EVEX `vpsrld` xmm) are
`enc-none,asm-accepts` by design. The first run found that both assemblers write `vmovq xmm, xmm`
as `66 0F D6` when only that form fits the two-byte VEX prefix; the encoder now does the same
(and `D6` was added to the intercepted patterns, with the same SDM pseudocode as `F3 0F 7E`;
this was after reading `ref.py`, prompted by G-enc).

### Pass 2: the VEX forms proved over `xstepM` (`S_D`, `headline_extM`)

`S_D` holds the seven VEX cells (of the 26 with manual semantics), each simulated against `xstepM`
(`InstrSimForM Enc.encX`), every address size, every register (registers 16-31 have no VEX
encoding, so `Encodable` excludes them), both `C5` and `C4` prefixes:

| batch | cells | theorem |
|---|---|---|
| `VexPsrldRI`: `vpsrld x, x, imm` / `vpsrld y, y, imm` (`VEX.128/256.66.0F.W0 72 /2 ib`), any immediate | 2 | `instrSimM_vexPsrldRI` |
| `VexMovqRR`: `vmovq x, x` (`F3 0F 7E` or `66 0F D6`, as the encoder picks) | 1 | `instrSimM_vexMovqRR` |
| `VexMovGpr`: `vmovd x, r32`, `vmovq x, r64` (`66 0F 6E`), `vmovd r32, x`, `vmovq r64, x` (`66 0F 7E`) | 4 | `instrSimM_vexMovGpr` |

Count command: `awk '/^def (VexPsrldRI|VexMovqRR|VexMovGpr)/,/^$/' KrakenRefinement/Manual/Sim/*.lean
| grep -c "i = .avx"` counts the disjuncts of the three predicates: 7 (2 + 1 + 4).

Each proof has three parts: (1) the model fails on the bytes: `decode_vex` reaches
`vex_0f_execute`, whose branches for `72`, `6E`, `7E`, `D6` all end in `x86_model_error "Opcode
Unimplemented in x86isa!"` or a #UD fault (`dispatch_vpsrld`, `dispatch_vmov_error`); (2)
`interceptM` decodes the fetched bytes (`decodeM_vex` and the ModRM/VEX field lemmas, checked by
`decide`); (3) `execM` under `UserMode64` raises no fault (`faultM_user`: CR0 = `0x80050033`, CR4 =
`0x620`, every feature present) and writes what Kraken writes (`psrld_eq` for `vpsrld`; bit
lemmas for the moves). `headline_extM : RefinementForM Enc.encX S_extM` combines `S_extX` (through
`instrSimM_of_instrSim instrSim_extX`) and `S_D`; `headline_extX_M_of_extM` recovers
`headline_extX_M` by monotonicity. Every existing statement is byte-identical; the new arms are
appended. Witness: `dProg` (two `vpsrld`, both `vmovq x, x` encodings, `vmovd x, r32`,
`vmovq r64, x`, `vmovq x, r64`, `vmovd r32, x`: every one of the seven cells) runs in Kraken from
`startD` to `dPost` (`d_steps`), and `headline_extM_d_witness` carries the run to `runNM`. The
literals of `dPost` are this CPU's values (`test/u2/witness/dw.c`, `dw.out`). The bytes of `dProg`
are GNU `as`'s (`dImage_checkX`). Hardware vectors
for these forms are `test/hw/u2/run_u2.out` (rows `vpsrld-x`, `vpsrld-y`, the `vmovq` and
`vmovd` rows: 1,000 each, CPU = Kraken = manual, model fails).

### Pass 3: the legacy and EVEX forms proved over `xstepM`

`S_D` gains six batches (appended), so all 26 cells with manual semantics are proved:

| batch | cells | theorem |
|---|---|---|
| `SseShufRR`: `pshufb x, x`, `palignr x, x, imm`, `pblendw x, x, imm` (`66 [REX] 0F 38 00`, `0F 3A 0F`, `0F 3A 0E`) | 3 | `instrSimM_sseShufRR` |
| `ShaRR`: `sha256rnds2 x, x` (implicit `xmm0`), `sha256msg1 x, x`, `sha256msg2 x, x` (`[REX] 0F 38 CB/CC/CD`) | 3 | `instrSimM_shaRR` |
| `EvexMovRR`: `vmovdqu32`, `vmovdqa32` register to register at xmm, ymm, zmm (`6F`, or `7F` under `swap`) | 6 | `instrSimM_evexMovRR` |
| `EvexProrRI`: `vprord` at xmm, ymm, zmm, any immediate | 3 | `instrSimM_evexProrRI` |
| `EvexPsrldZ`: `vpsrld zmm, zmm, imm` | 1 | `instrSimM_evexPsrldZ` |
| `EvexTernRRI`: `vpternlogd` at xmm, ymm, zmm, any immediate | 3 | `instrSimM_evexTernRRI` |

Count command: `awk '/^def (SseShufRR|ShaRR|EvexMovRR|EvexProrRI|EvexPsrldZ|EvexTernRRI) /,/^$/'
KrakenRefinement/Manual/Sim/*.lean | grep -c "i = .avx"` gives 19 (3 + 3 + 6 + 3 + 1 + 3); with
pass 2's 7, 26 cells in `S_D`. Legacy forms: every address size, registers 0-15 (16-31 have no
legacy encoding: `Encodable` excludes them). EVEX forms: every address size, registers 0-31.

Proof shape, as in pass 2: (1) the model fails. Legacy: `xstep_none_legacy` runs the model's
prefix scan (no prefix, `66`, with or without REX), its two-byte decoder on `0F 38`/`0F 3A`
(no ModRM: `three_byte_no_modrm`) and `dispatch_three_byte_error`. EVEX: `fde_evex_run` reaches
`evex_decode_and_execute`, and `evex_decode_err` shows it fails in every state for every argument:
`evex_0f_err`, `evex_0f38_err`, `evex_0f3a_err` walk every branch of the three EVEX dispatchers
(1,374 `chk_exc_fn` sites, every leaf `x86_model_error "Opcode Unimplemented in x86isa!"` or a
fault; the extension hooks `ext_evex_*_execute` are `false`). (2) `decodeM` on the encoder's bytes
(`decodeM_legacy` over the four REX cases and six opcodes; `decodeM_evexRR` with the EVEX field
lemmas of `EvexDecode.lean`, checked by `decide` over all register numbers). (3) `execM` writes
what Kraken writes, by the `Agree.lean` lemmas; the rows `instrSimM_legacyRow` and
`instrSimM_evexRow` assemble the three parts.

Witnesses: `lProg` (the six legacy cells, with REX.R, REX.B and both, `palignr` by 20 bytes) and
`eProg` (the 13 EVEX cells, registers from both halves of the file, `vprord` by 0, 5, 37). Their
bytes are GNU `as`'s (`lImage_checkX`, `eImage_checkX`); Kraken runs them to `lPost`/`ePost`,
whose literals are the values this CPU computes for the same inputs (`test/u2/witness/lw.c`,
`ew.c`, with their outputs; a changed digit makes `l_post`/`e_post` fail). `extMB_cases` (pass 2)
listed zmm `vpsrld` and xmm `vprord` among the forms `extMB` rejects; both are now in `S_D`, so the
guard was replaced by the narrower true one (they moved to the accepted list).

### Kraken/CPU disagreements

I-130 (`issues/130-kraken-sha-align-amd/`): Kraken raises #GP for a misaligned SHA memory source,
as the SDM's Type 4 class says; the Zen 4 CPU completes. Kraken is the stricter side; memory forms
are not intercepted and not proved. No disagreement on any register form.

### Deviation from the SDM (decision needed)

I-131 (`issues/131-manual-osxsave-xcr0/`, review round 1): the VEX/EVEX handlers omit the SDM's
#UD for CR4.OSXSAVE = 0 / XCR0 not enabling the state, and `R` pins CR4 = 0x620 (OSXSAVE = 0) and
XCR0 = 0, so the 20 VEX/EVEX cells (7 VEX, 13 EVEX) are proved in states where the SDM, and a CPU,
raise #UD; the 6 legacy cells do not depend on it. `osxsave_gap` (`Manual/Sim/Common.lean`) pins
the gap in Lean. This departs from task Design item 2 ("modelled or not intercepted"): modelling
the fault under the existing pin would make the 20 cells unprovable, and the pin is part of an
existing statement. Options: accept (D-K (a) extended), prove the cells under a separate pin with
OSXSAVE = 1 and XCR0 = 0xE7 (about a day), or stop intercepting VEX/EVEX.

### Not done

- Memory operands for the 14 operations (not intercepted; the model fails on them, so they stay
  out of every proved set). (Proved in round 4, EXTEND-4 Stage P3, at address size 64: 31 cells,
  every memory form Kraken has; address size 32, EVEX `disp8*N` and broadcast stay out.) They need effective addresses, alignment #GP (`vmovdqa32`, legacy
  Type 4, where Kraken and this CPU already differ for the SHA forms, I-130), #SS/#PF and
  canonical checks in the handlers, a second hardware campaign and the S4/S5 memory-operand
  libraries over `xstepM`; estimate 2-3 days.
- EVEX masking, broadcast and rounding (Kraken has no such forms); EVEX `vpsrld` at 128/256 bits
  (Kraken's encoder uses VEX for xmm0-15/ymm0-15, so these arise only with registers 16-31, which
  it does not encode); `addps`/`subps`, `adcx`/`adox` (out of scope).
