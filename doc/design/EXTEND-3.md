# EXTEND-3: extension round 3

Round 3 proves more of the EXTEND-ABC §1.7 residue. EXTEND-2's "Round 2 summary" lists what was
left after round 2: 59 residue cells. Cells are counted as EXTEND-ABC §1.7 counts them:
operation × width × operand kind, with `cmovcc` one cell per width and operand kind. Each stage
adds its own section below.

## Stage T3 as landed

**Scope.** The narrow and small register forms that S6 did not do (EXTEND-2, "Not done"), and the
neighbouring `mov` and `cmovcc` cells of the §1.7 residue. Batch `S_t3`
(`KR/Sim/Forms/T3.lean`) is appended to `S_A`. It is a `def` with 9 disjuncts:

| Predicate | Form | Encoding (`Enc.enc`) | Proof |
|---|---|---|---|
| `Movzx8R64` | `movzx r64, r8` (low byte of any of the 16 registers; any address size) | `REX.W [REX.R/B] 0F B6 /r` | `Sim/Forms/NarrowMovx/Forms.lean` |
| `Movzx16R64` | `movzx r64, r16` | `REX.W 0F B7 /r` | same |
| `Movzx8R16` | `movzx r16, r8`, every byte register including `ah`..`bh` | `66 [REX] 0F B6 /r` | same; model `movzx16_exec_run` |
| `Movsx8R16` | `movsx r16, r8`, every byte register | `66 [REX] 0F BE /r` | same; model `movsx16_exec_run` |
| `NarrowMovRR .W8`, `.W16` | `mov r, r` at 8 bits (including `ah`..`bh`) and 16 bits | `[66] [REX] 88/89 /r`; under `swap` `8A/8B /r` | `Sim/Forms/NarrowMov/Forms.lean`; model `nmov_mr_exec_run`, `nmov_rm_exec_run` |
| `NarrowMovLoad .W8`, `.W16` | `mov r, [b + ix + e]` at 8 bits (including `ah`..`bh`) and 16 bits, address size 64, every base, index and displacement | `[66] [REX] 8A/8B /r` | same; model `nmov_rm_exec_run` |
| `Cmov16RR` | `cmovcc r16, r16`, all 16 conditions | `66 [REX] 0F 40+cc /r` | `Sim/Forms/NarrowMov/Cmov.lean`; model `ncmov16_exec_run` |

The classifier is `t3B` (`Sim/Forms/T3/Classify.lean`) and its soundness proof is `t3B_sound`. The
embedding is `t3_le_ext` (`Ext/T3.lean`, by `ext_embed`). `t3Prog_classified` checks the test
program and `t3B_rejects` checks the neighbouring forms. The witness is `Ext/T3Witness.lean`: a
nine-instruction image whose bytes GNU `as --64` also emits. `headline_ext_movHigh_witness` applies
`headline_ext` to one Kraken step of `mov ah, bl`. `headline_ext_movsx_witness` applies it to one
step of `movsx cx, dh` with dh = 0x80. The upstream-operation guard gains
`t3_not_upstreamOp`, appended to `A_not_upstreamOp`.

**Counts.** 9 new cells. They are `movzx` r64←r8, r64←r16 and r16←r8 (3 of the 4 cells of the
`movzx` row), `movsx` r16←r8 (1 of 2), `mov` W8/W16 `r,r` and `r,[m]` (4 of 6), and `cmovcc` W16
`r,r` (1 of 2). The residue goes from 59 to 50 cells. Commands:
- `sed -n '/^def S_t3/,/^$/p' KrakenRefinement/Sim/Forms/T3.lean` lists 9 disjuncts. They are
  8 predicates, and `NarrowMovRR` and `NarrowMovLoad` each appear at 2 widths. Each disjunct is
  one cell.
- Hardware vectors: `grep -vc '^#' test/hw/t3/cases.tsv` gives 1070. The per-cell counts are the
  `cut -f1 test/hw/t3/cases.tsv | grep -v '^#' | sed 's/-.*//' | sort | uniq -c` output, also at
  the end of `test/hw/t3/run.out`.

**Hardware.** `test/hw/t3/` was written before the proofs. It has 1070 one-instruction vectors,
and CPU, Kraken and the executed model agree on all 1070 (`test/hw/t3/run.out`; run with
`test/hw/t3/run.sh`, generator `gen.py`). The vectors cover every form T3 lists, including those
it did not prove: `movzx/movsx r16, [m8]` (9 + 9), `mov r, imm` W8/W16 (36 + 42), `cmovcc r16,
[m]` (145), `bt r16, r16` (82) and `bt r16, imm8` (64), `lea r16` (36), `setcc [m8]` (129), and
`push/pop r16` (6 + 6, `pushw %sp` and `popw %sp` included). The proved cells have 55 + 30
(`mov r,r`), 38 + 21 (`mov r,[m]`), 60 + 60 (`movzx`/`movsx r16`), 36 + 30 (`movzx r64`) and 176
(`cmov r16`) vectors. The vectors include the high-byte registers (`ah`..`bh`) as source and
destination, `ah` with a base of `rsi`/`rdi` (a REX prefix cannot encode `ah`), and the cmov
condition both true and false.

**No disagreement, no new issue.** No vector shows Kraken, the model or the CPU disagreeing, so T3
records no issue (`issues/` is unchanged).

**Not done** (all have hardware vectors that agree, so they are candidates for a later stage):
- `mov r, imm` W8/W16 (`B0+r ib`, `66 B8+r iw`; 2 cells). It needs a size-1/2 variant of
  `movoi32_exec_run` and a 66-prefixed no-ModRM decode lemma, which the repository does not
  have yet.
- `movzx`/`movsx r16, [m8]` (2 cells). They need a `66 0F` memory-operand decode (`decode_two`
  has no 66).
- `cmovcc r16, [m]` (1 cell), for the same reason.
- `bt r16, r16` and `bt r16, imm8` (2 cells). These are the `Bts16` macros of S3 with the `bt`
  model lemmas at size 2.
- `lea r16` (1 cell) and `setcc [m8]` (1 cell).
- `push`/`pop` W16 (the §1.7 `push`/`pop` row). The CPU, Kraken and the model agree on the 12
  vectors, including `pushw %sp`/`popw %sp`, but T3 did not prove them.

**Encoder, model, Kraken.** None of them changed (no G-enc rows). The upstream-ops files changed
only by the append above. T3 needs no new CPU feature.
