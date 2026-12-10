# EXTEND-3: extension round 3

Round 3 proves more of the EXTEND-ABC §1.7 residue. EXTEND-2's "Round 2 summary" lists what was
left after round 2: 59 residue cells. Cells are counted as EXTEND-ABC §1.7 counts them:
operation × width × operand kind, with `cmovcc` one cell per width and operand kind. Each stage
adds its own section below.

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
  forms need a read-modify-stack variant of `push16_exec_run`/`pop16_exec_run`.
- The memory forms at address size 32 (`lea r16`, `setcc [m8]`, `movzx`/`movsx r16, [m8]`,
  `cmovcc r16, [m]`, a byte store from `ah`..`bh`). §1.7 counts cells at address size 64, so
  these are mode variants, not cells.
- `mov byte [m], ah` with a REX-requiring operand (a base or index in r8..r15) cannot be encoded,
  so it is not a gap.

**Encoder, model, Kraken.** None of them changed (no G-enc rows). The upstream-ops files changed
only by the append above. T3 needs no new CPU feature.
