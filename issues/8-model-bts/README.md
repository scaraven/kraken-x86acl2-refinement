# Issue 8 (I-8): the x86isa model's `bts` with a register base writes a wrong value

Status: CONFIRMED on hardware (AMD EPYC 9254, Zen 4; stage E4, 2026-12-08); cause by reading.
Not filed anywhere. **Fixed upstream and consumed** (round 2, stage S3): see "Resolution" below. Recorded in `doc/DESIGN.md` §7 and `doc/design/EXTEND-ABC.md` ("Stage E4 as
landed").

## The defect

`bts r/m, r` (`0F AB`, `x86_bts_0f_ab`, `vendor/x86isa/Out/Bit.lean:117-199`) and `bts r/m, imm8`
(`0F BA /5`, `x86_bt_bts_btr_btc_0f_ba`, `Out/Bit.lean:371`) compute the new base as
`changeSlice_int (toNatInt bitbase) bitoffset 1 1` (`Out/Prelude.lean:408-409`), that is
`set_slice_int 1 x low (get_slice_int 1 1 0)`. In lean-sail v6 (`c816ea7a`, the pin until
round 2 stage S3) `set_slice_int len n lo x` was
`BitVec.toInt (BitVec.updateSubrange' (BitVec.ofInt len n) lo len x)`
(v6 `Sail/Common.lean:255-256`): `len` was the width of the whole intermediate value, not of
the slice. With `len = 1` the base was cut to one bit before the update, so the result was 0
or −1, not the base with bit `low` set. (The fixed definition is now at
`vendor/lean-sail/Sail/Common.lean:246-248`; see "Resolution".) The architecture (and Kraken,
`Semantics.lean:913-926`) set the selected bit and keep the others. `btr` (`0F B3`) and `btc`
(`0F BB`) go through the same helper; they are not Kraken operations, so no Kraken program
contains them. `bt` writes no register and is not affected.

Attribution to the Sail translation (or to the lean-sail library's `set_slice_int`) rather than
to ACL2 x86isa is by inspection only.

## Evidence

`test/hw/extmisc/` (cases `bts64_reg`, `bts64_imm`, `bts32_reg`, `bts32_imm` in `cases.tsv`;
`run.out`, `cmp.jsonl.gz`): one-instruction vectors run on the CPU, through Kraken and through
the model.

| case | instruction | start | CPU (= Kraken) | class |
|---|---|---|---|---|
| `bts64_reg` | `bts %rcx, %rax` | rax = 0, rcx = 0x7f | rax = 0x8000000000000000 | MODEL WRONG (rax) |
| `bts64_imm` | `bts $63, %r8` | r8 = 1 | r8 = 0x8000000000000001 | MODEL WRONG (r8) |
| `bts32_reg` | `bts %ecx, %eax` | rax = 0xffffffff00000000, rcx = 0x21 | rax = 0x2 | MODEL WRONG (rax) |
| `bts32_imm` | `bts $0, %r10d` | r10 = all ones | r10 = 0xffffffff | agree (the all-ones base is also the model's −1, cut to 32 bits) |

The CPU column is the architectural result of the start state (bit `offset mod width` set, a
32-bit destination zero-extended); `run.out` records only that the CPU and Kraken agree and that
the model differs in the named register, not the model's value. PF, AF, SF and OF are masked as
undefined in Kraken and the model.

## Handling (until round 2 stage S3)

Static exclusion: `bts` was in no batch predicate of `S_ext` or `S_extX` (EXTEND-ABC §5.1, "Final
coverage": the 4 `bts` cells of A-8 were the planned forms excluded for I-8). `bt` is proved
(`S_bt`, stage E11, 19 further vectors in `test/hw/bt/`, all agree). A patch to the translation
(or to `set_slice_int`) would be a new trusted edit to the vendored model; none was made.

## Resolution (round 2, stage S3)

rems-project/lean-sail `aa16711` ("Fix some built-in operations following Sail externs testing",
2026-11-06) redefines `set_slice_int len n lo x` to replace only the `len` bits at `lo` of `n`.
The vendored lean-sail moved from v6 `c816ea7a` to `main` `e4745c82`, which contains it
(`vendor/lean-sail/PROVENANCE`; the only local change is `lean-toolchain`). The vendored model is
unchanged. On the same CPU, the three MODEL WRONG vectors above now agree
(`test/hw/s3/rerun-extmisc.out`; the rest of that file is byte-identical to `extmisc/run.out`).
`KrakenRefinement/Model/LeanSailMain.lean` evaluates `bts64_reg`'s update under both definitions
(main: 2^63; v6, restated: 0). `bts` and `btc` with a 64-, 32- or 16-bit register base and a
register or immediate offset are proved as `S_bts` and `S_bts16`, part of `S_A`, with 58 more vectors
(`test/hw/s3/`, all agree); `doc/design/EXTEND-2.md`, "Stage S3 as landed".

`sail-deps.txt` lists the 181 lean-sail constants (by defining module `Sail*`, any namespace,
including `IntRange`) that the model reaches (`scripts/lean-sail-deps.lean`). Of them only
`set_slice_int` and `PreSail.assert` (now a wrapper of `sail_assert` with the old body) differ
between v6 and `main`.
