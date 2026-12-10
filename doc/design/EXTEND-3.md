# Extension round 3

One section per stage, each written by its stage. The coordinator reconciles totals.

## Stage T5 as landed (`S_rmwAny`: read-modify-write forms at every address-size-64 operand)

Stage T5 had three items:

1. the read-modify-write cells of S4 and S4b at the other address-size-64 modes, rip-relative
   and base-less;
2. the same cells at address size 32 with any operand, if the budget allowed;
3. the 12 bit-count memory cells at address size 32.

**Item 1 is landed.** Items 2 and 3 are not done (see "Not done" below). Their hardware vectors
are in `test/hw/t5/` and all agree.

### What is proved

The new batch is **`S_rmwAny`**, appended to `S_A` (`Sim/Forms/RmwAny.lean`). It has six
sub-batches, one per S4/S4b family. Each takes the parameters of its S4 batch, and each states
its memory operand as **any `mA : AddrExpr`** at address size 64: a base register with an
optional index (the S4 operands), rip-relative, absolute `[disp32]`, and index-only
`[x*s + disp32]`. There is one generic predicate and one `InstrSimFor` theorem per family and
operand kind, quantified over the operation, the width and `mA`, as S4's are.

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
`rmwAnyB` (`RmwAny/Classify.lean`, light: Kraken only). Its soundness is `rmwAnyB_sound`
(`RmwAny/Sound.lean`). The sub-classifiers are S4's patterns with `.mem _` for the base-register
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

- **Kraken** (`RmwAny/Kraken.lean`). `kAny k regs mA` is S7's `krAddrAny` at directive `k`. The
  `…_all` lemmas of S4/S4b are restated over `mA`: `bop_mr_any` … `shxd_mem_any`. The load and
  the store use the one address `kAny`, because Kraken computes both from the same registers and
  the operation writes no register before the store. `kAny_reg` shows that `kAny` is `kA` for a
  base register.
- **Encoder** (`RmwAny/Enc.lean`). S4's encoder lemmas are restated over `mA`: `enc_bop_mrAny` …
  `forms_shxdAny`. `ff_gshape` (`RmwAny/Decode.lean`) replaces `ff_ashape_ix` and resolves the
  encoder's candidate list to a `GShape`.
- **Decode** (`RmwAny/Decode.lean`). `mem_decode_any` is S4's `mem_decode` on S7's `operand_any`.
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

No existing statement changed. `Ext.not_extX_upstream_ops` is untouched, because none of the new
forms is an upstream-only operation.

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

### Not done

| item | cells or variants | blocker, estimate |
|---|---|---|
| item 2: the 176 read-modify-write cells at address size 32 | 176 cells × {base register with or without an index, base-less} | Each model run needs an `adr = 0x67`, `p4 = true` twin: `rmw_eg_run`, `rmw_ge_run`, `rmw_ei_run`, the grp2 runs (`one`/`cl`/`ib`, W8 and wider) and the shxd runs, about 12 lemmas, as S7's pass 4 did for the loads. On the Kraken and encoder side, `enc_gshape32` and `operand_any32` exist (S7), and the S4 proofs then follow S7's "How to extend a memory form to address size 32 with any operand". Estimate 1-2 days. All the vectors exist and agree (`a32b` … `a32xx` rows of `run.out`). |
| item 3: the 12 bit-count memory cells at address size 32 | 12 cells × {base register, base-less} = 24 variants | The bit-count exec runs (`tzcnt_m64_exec_run` …, `Model/Forms/BitCount/Exec.lean`) fix `adr = 0` and read the operand with `p4 = false`; 12 `p4` twins are needed. `decode_mem` (`BitCount/MemDecode.lean`) needs a `67` + mandatory-prefix version, and the four bit-count conjuncts of `Ext.not_extX_upstream_ops` (`aw ≠ .W64 → ¬ S_extX …`) must be narrowed to exclude address size 32 as well, since they become false once the forms are in `S_extX`; `upstreamOpB` must stop flagging them. Estimate about one day. The vectors exist and agree (`bc a32*` rows, 60 vectors). |

No new issue: the hardware run found no disagreement, and no form was found false.
