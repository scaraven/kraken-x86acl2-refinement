# Issue 6 (I-6, finding F1): the x86isa model rotates 8- and 16-bit operands wrongly when the count exceeds the width

Status: FIXED LOCALLY in round 4 stage P4 (2026-12-10) by a translator patch, issue I-200
(`issues/200-translator-rotate-mod-width/`, section "Round 4, stage P4" below). Before that:
CONFIRMED in Lean (`test/c2-aluImm/RolI8Finding.lean`, DESIGN §7) and, since 2026-12-08, on
hardware: AMD EPYC 9254 (Zen 4), `doc/evidence/hw-model.md`. Filed upstream as
rems-project/sail-x86-from-acl2#8 (README "Bugs found"); the fix is drafted in I-200, not posted.

## The defect

`rotate_left_bits` and `rotate_right_bits` (`vendor/x86isa/Out/Prelude.lean:370-388`) use the
masked count `m = count & 31` without reducing it modulo the operand width `w`. For `m > w`,
`x >>> (w - m)` (or `x <<< (w - m)`) is a shift by a negative amount. The result is a shift, not a
rotation. The architecture (Intel SDM, ROL/ROR: `tempCOUNT := (COUNT & COUNTMASK) MOD SIZE`)
rotates by `m mod w`. Attribution to the Sail translation rather than ACL2 x86isa is by
inspection only.

## Reproducers (one instruction each; every other GPR 0; start CF, ZF, SF, OF clear, PF and AF drawn by lockstep3's start-state generator)

| instruction | input | CPU (and Kraken) | model, every choice source |
|---|---|---|---|
| `rolb $9, %al` | al = 0x80 | al = 0x01, CF = 1 | al = 0x00, CF = 0 |
| `rorb $9, %al` | al = 0x01 | al = 0x80, CF = 1 | al = 0x00, CF = 0 |
| `rolw $17, %ax` | ax = 0x8000 | ax = 0x0001, CF = 1 | ax = 0x0000, CF = 0 |
| `rorw $255, %ax` | ax = 0x0001 | ax = 0x0002, CF = 0 | ax = 0x0000, CF = 0 |
| `rolb %cl, %al` | al = 0x80, cl = 9 | al = 0x01, CF = 1 | al = 0x00, CF = 0 |
| `rorw %cl, %ax` | ax = 0x0001, cl = 31 | ax = 0x0002, CF = 0 | ax = 0x0000, CF = 0 |

Files (in `test/hw/repro/`):

| file | what |
|---|---|
| `cases.tsv` | the six reproducers (`faults.tsv` beside it holds the fault-path vectors, not I-6) |
| `native.c` | runs each one directly on the CPU (no ptrace) and checks the values above |
| `repro.sh` | runs model, Kraken and the CPU through the vector pipeline, then `native.c` |
| `repro.out` | the output: all 6 MODEL WRONG; native exit status 0; then the `faults.tsv` vectors |

In the full run, all 436 MODEL WRONG vectors are of this kind (8/16-bit `rol`/`ror` with masked
count > width), and Kraken equals the CPU in all of them. The run's one other vector where the
model differs from the CPU is the COMMON-MODE page-granularity artefact of
`doc/evidence/hw-model.md`, not a rotate.

## Effect

None on the headline: no 8- or 16-bit rotate is in the census or in `S_xmss`. `rol r8, imm8` is
also excluded from `S_aluImm` (`doc/evidence/c2-aluImm.md`). It is a defect of the reference
model that the refinement proof and the hardware test both exposed, because Kraken disagreed.

## Stage E7: rcl/rcr on hardware, and the static exclusion (2026-12-08)

`test/hw/rot816/` (EXTEND-ABC "Stage E7 as landed") runs `rol`, `ror`, `rcl`, `rcr` at 8 and 16
bits with literal counts on both sides of the bound. `rcl`/`rcr`, until then wrong by reading
only, are wrong on the CPU too: e.g. `rcr8 out` 34 MODEL WRONG of 36, `rcr16 out` 20 of 20, with
Kraken equal to the CPU in all of them. Every vector at a masked count at most the rotation width
(8, 16; 9, 17 for `rcl`/`rcr`) agrees. The batch `S_rot816` admits only those counts
(`KR/Sim/Forms/Rot816.lean`), and `KR/Sim/Forms/Rot816/Excluded.lean` proves that the model's
rotation primitive equals Kraken's on every operand exactly at them.

## Round 2, stage S4: the same defect on memory operands (2026-12-09)

`test/hw/s4/` runs the 8- and 16-bit rotates with a memory operand. The 96 vectors at a masked
count above the rotation width (`-out`) are 90 MODEL WRONG and 6 agree by coincidence: 40 by `cl`
and 56 by `imm8`, so the defect does not depend on how the count is given. Every vector at a
count within the bound agrees. `S_rmwShiftN` admits the memory rotates by a literal count up to
the bound only, as `S_rot816` does for registers; the narrow rotates by `cl` stay excluded (8
register and 8 memory cells) (`doc/design/EXTEND-2.md`, "Stage S4 as landed").

## Round 4, stage P4: fixed in the translator (2026-12-10)

Stage U1's regeneration at ACL2 master left the defect in place (`test/hw/r4-P4/rot/run-before.out`:
1,356 MODEL WRONG of the 1,408 vectors with a masked count above the rotation width, Kraken equal
to the CPU in all of them). Stage P4 fixed the hand-written primitives in the translator: both now
rotate by `mod(places, width)` (`vendor/translator/local.patch`, commit `f174cbd`, REGEN-2026-NOTES
item 20; the upstream-ready text is I-200). `scripts/regen-model.sh` reproduces the regenerated
`vendor/x86isa` byte-for-byte; the generated-Lean diff is in `doc/design/EXTEND-4.md` ("Stage P4
as landed"): `rotate_left_bits`/`rotate_right_bits` in `Out/Prelude.lean` and the assert line
numbers after them.

* **Hardware** (`test/hw/r4-P4/rot/`): 2,624 vectors, `rol`/`ror`/`rcl`/`rcr` × 8/16 bits ×
  register/memory × `imm8`/`cl`, every masked count and nine larger count bytes, two values each.
  After the fix all 2,624 agree (`run.out`); the mutation self-test catches every mutated vector
  (`mutate.out`).
* **Lean.** The 16 statements of `Sim/Forms/Rot816/Excluded.lean` that proved the old bound exact
  (`*_allOnes_ne`, `*_exact_iff`) and `model_rol8_9` (`test/c2-aluImm/RolI8Finding.lean`) are false
  for the fixed model and were removed; `*_all` (the primitive is Kraken's rotation at every count)
  and `model_rol8_9_fixed` replace them. The cells this issue blocked are proved: `S_rot816X`
  (`S_B`: the 16 register forms, every imm8 count and `cl`) and `S_rmwShiftNAll` (`S_A`: the narrow
  rotates on memory at every count, address size 64 with any operand and 32 with a base register
  or none), with witnesses through `headline_ext` at a count above the width
  (`Ext/Rot816XWitness.lean`: `rol al, cl` with cl = 9, `ror bl, 9`; `Ext/RmwShiftNAllWitness.lean`:
  `rol byte [rsi], cl` with cl = 9). `S_rot816` and `S_rmwShiftN*` keep their old bounds and
  statements.
