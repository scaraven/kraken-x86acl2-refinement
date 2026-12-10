# Extension round 3

One section per stage, each written by its stage. The coordinator reconciles totals.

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
32 (eip-relative) has no Kraken encoding: `ff_gshape32` (`RmwAny32/Decode.lean`) derives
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
- **Kraken** (`RmwAny32/Kraken.lean`): `kAny32 k regs mA` is `krAddrAny32` (the 32-bit sum,
  zero-extended) at directive `k`; `bop_mr_any32` … `shxd_mem_any32` are the pass-1 lemmas at
  `.W32` with the same proofs. Load and store use the one address `kAny32`.
- **Encoder and decode** (`RmwAny32/Decode.lean`, `Enc.lean`): `ff_gshape32` is `ff_gshape` at
  address size 32 (bytes `67 ++ pre ++ REX ++ opc`, the `GShape` of `dispA32 mA`, the
  displacement as its address-size-32 literal; `rip` refused), `ff_one67` its base-less case.
  `mem_decode_any32` is `mem_decode_any` on S7's `operand_any32` and E5's `decode_one32`: `adr =
  67`, and `hea` at `p4 = true` equal to Kraken's `krAddrAny32`, for every immediate count (the
  operand is never rip-relative, so the count does not matter: `effaddr_imm_irrel`). The
  encoder lemmas `enc_bop_mrAny32` … `forms_shxdAny32` are the pass-1 ones at `.W32`
  (`enc32.py`).
- **Forms** (`RmwAny32/{Alu,Carry,Unary,Shift,ShiftN,Shxd}.lean`): the pass-1 proofs with the
  substitutions above (`sim32.py`, then `norip32.py` for the no-rip conjunct). The shift-double
  proof was edited by hand: E5's `decode_two32` (prefix word `pfA`) and `operand_any32` in place
  of `decode_two`/`operand_any`, and `shxd_op_factsA` for the mandatory prefix under `pfA`.
- **Batch** (`batch32.py`): `instrSim_rmwAny32`, the classifier `rmwAny32B`
  (`RmwAny32/Classify.lean`; each memory pattern of `rmwAnyB` split into `⟨none, _, _⟩` and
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
  (`BitCount32/Classify.lean`, each cell split into `⟨none, _, _⟩` and `⟨some (.reg _), _, _⟩`, so
  a `rip` base is rejected) and `bitCountAny32B_sound` (`BitCount32/Sound.lean`; each case names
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
