# EXTEND-3: round 3 of the extension

Each stage of round 3 adds its own "Stage Tn as landed" section below. Forms are counted as
EXTEND-ABC §1.7 counts cells (operation × width × operand kind; addressing-mode and address-size
variants counted separately).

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
  word, and was not written. At address size 32 the form is excluded for I-111.
* `bts` with a memory base and `btc` with a memory source: not planned, because neither is a form.
  Kraken's `bt`/`bts` take a register base (`base : Reg w`), so a `bts [m]` instruction has no
  Kraken AST; x86 has no `btc r, m` encoding (the `0F BB` memory operand is the bit base).
* `btc [m], r`, `btc [m]` at address size 32 or without a register base, and `btc byte [m]` stay
  outside every instruction set (`not_extX_upstream_ops`, narrowed in pass 3).
