# EXTEND-3: round 3 of the extension

Each stage of round 3 adds its own "Stage Tn as landed" section below. Cells are counted as
EXTEND-ABC §1.7 counts them (operation × width × operand kind, at address size 64; a memory cell
counts once whatever its addressing modes).

## Stage T4 as landed

**Scope asked.** (1) One-operand `mul`/`imul` on memory at W8/W16 (4 cells) and two-/three-operand
`imul` at W16 with a memory source (2 cells); (2) `shld`/`shrd` at W16, register and memory, by
imm8 and `cl` (8 cells); (3) `btc` with a memory destination (`btc [m], imm8`, `btc [m], r`),
and `bts` with a memory base and `btc` with a memory source if Kraken has those forms.

**Landed: 10 cells. Pass 1: 6 cells, batch `S_t4Mul` (appended to `S_A`).**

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
independently in Python, `run-T4/wit2/w.py`, and the bytes checked against GNU `as`).
Shared-file appends as for `S_t4Mul`: import and disjunct in `Ext/Set.lean`, import and `exact`
in `HeadlineExt.lean`, `t4Shxd16_not_upstreamOp` in `Ext/UpstreamOps/A.lean`, axiom checks, root
imports.

**Encoder.** `Enc.btcAnyOp` (`Encoder/Core.lean`): the `btc` arm now also emits `btc [m], r`
(`0F BB /r`) and `btc [m], imm8` (`0F BA /7 ib`); register destinations still go through S3's
`Enc.btcOp` unchanged (the S3 proofs build unmodified). It was needed for the hardware vectors of
part (3). G-enc rows: `test/genc/t4/` (`BtcMem.lean`, `btcm_check.py`, `btcm_check.out`): 3,630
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

**Not done** (of the 20 cells planned: 10 landed, 10 not):
* `shld`/`shrd` W16 with a memory destination, imm8 and `cl` (4 cells). The hardware vectors
  agree; the proofs were not written. They reuse the spec lemmas above (`shld16_spec_*`,
  `shrd16_spec_*`) and need the handler lemma on S4b's `ShxdMem` read-modify-write library at
  operand size 2, with the same existential choice state for the count-above-16 store.
* `btc [m], imm8` at W16/W32/W64 (3 cells). Vectors agree; the proof (S4's read-modify-write
  library with the `0F BA /7` dispatch) was not written.
* `btc [m], r` at W16/W32/W64, address size 64 (3 cells). Vectors agree in range; the proof needs
  a lemma that the model's 1-byte store (I-110) equals Kraken's `w`-byte store of the toggled
  word, and was not written. At address size 32 the form is excluded for I-111.
* `bts` with a memory base and `btc` with a memory source: not planned, because neither is a form.
  Kraken's `bt`/`bts` take a register base (`base : Reg w`), so a `bts [m]` instruction has no
  Kraken AST; x86 has no `btc r, m` encoding (the `0F BB` memory operand is the bit base).
* `not_extX_upstream_ops` is unchanged: `btc` with a memory destination stays outside every set.
