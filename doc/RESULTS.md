# Results of the extension rounds

This file was written with Claude (Anthropic) under the direction of the repository's author; see
the [README](../README.md).

The README states the theorems; this file says what each extension round and stage added to
them, with counts, witnesses, hardware vectors and gaps. Each round's full record, stage by stage,
is in `doc/design/` (EXTEND-ABC for round 1, EXTEND-2, EXTEND-3 and EXTEND-4); the design
decisions behind them are in [DESIGN.md](DESIGN.md) §8 and §10. Cells and residue are counted as
EXTEND-ABC §1.7 counts them.

## Round 1: groups A, B and C

Plan and record: [design/EXTEND-ABC.md](design/EXTEND-ABC.md).

```lean
theorem headline_ext         : RefinementFor Enc.enc S_ext          -- KrakenRefinement/HeadlineExt.lean
theorem headline_extX        : RefinementFor Enc.encX S_extX        -- KrakenRefinement/HeadlineExtX.lean
theorem headline_ext_step1X  : RefinementStep1XFor Enc.enc S_ext    -- KrakenRefinement/Ext/Lift/Headline.lean
theorem headline_extX_step1X : RefinementStep1XFor Enc.encX S_extX  -- KrakenRefinement/Ext/Lift/HeadlineX.lean
```

- `S_ext = S_xmss3a20 ∨ S_A ∨ S_B` adds scalar forms under the same encoder `Enc.enc`: `adc`,
  `sbb`, `neg`, `dec`, `mul`, one-operand `imul`, more shifts and rotates (`sar`, `ror`, `rcl`,
  `rcr`, `shld`, `shrd`), `movsx`/`movsxd`, `bswap`, `bt`, `cld`/`std`, `nop n`, indirect `jmp`
  and `call [m]`, the 32-bit register forms the leanXMSS census lacks, 8- and 16-bit ALU
  operations, `rep movs`/`rep stos` (one Kraken step against `count + 1` model steps) and
  address size 32 for the base-register memory forms of `S_xmss3a20`.
- `S_extX = S_ext ∨ S_sse ∨ S_C` adds the legacy SSE forms (`movups`, `movaps`, `movdqu`,
  `movdqa`, `paddd`, `pshufd`) and the VEX forms (`vmovups`, `vmovdqu`, `vzeroupper`, `vpaddd`,
  `mulx`) under `Enc.encX`, a verified encoder that adds SSE and VEX encodings and is `Enc.enc`
  on every other instruction. `instrSim_transfer` carries the scalar proofs to `Enc.encX`, so a
  program may mix scalar and vector instructions.
- The step1 forms take Kraken's plain `step1` premise, as `headline_step1` does, for programs that
  pass `StackDisciplineX`, a stack discipline that also admits `mul`, `mulx`, `rcl`/`rcr`,
  string operations, vector instructions and an indirect `jmp` directly after a push, a pop or a
  small `rsp` access. `headline_ext_retX` is the `Spec`-shaped corollary.
- **The original theorems follow from these.** `headline_of_ext`, `headline_990_of_ext` and
  `headline_sig_of_ext` prove `headline`, `headline_990` and `headline_sig` again from
  `headline_ext` (the first two) and `headline_ext_sig` (the third); `headline_step1_of_ext`,
  `headline_990_step1_of_ext`, `headline_ret_of_ext`
  and `headline_990_ret_of_ext` do the same for the step1 and ret headlines; `headline_of_extX`,
  `headline_990_of_extX` and `headline_ext_of_extX` derive the `Enc.enc` results from
  `headline_extX`. The original theorems keep their own proofs and statements; `RefinementFor`
  gained no hypothesis.
- **Coverage.** The plan selected 216 instruction forms. Round 1 proved 208: group A scalar 115
  of 119, A legacy SSE 16 of 16, B 62 of 62, C (VEX) 15 of 19. Round 2 proved the other 8: `bts`
  (4 forms; blocked by model defect I-8 until stage S3 vendored lean-sail's fix) and
  `vpaddd`/`mulx` with a memory source (4 forms, stage S5). Excluded on purpose because the model
  was wrong there: 8- and 16-bit rotates by counts above the width or by `%cl` (I-6) and the ymm
  stores `vmovups`/`vmovdqu [m], ymm` (I-7); round 4 stage P4 fixed both in the pinned translator
  and proved these forms (see Round 4). In round 1 the memory operands of the new forms were
  a base register plus an optional index at address size 64 (and 32 for the `S_xmss3a20` memory
  forms and the string forms), and rip-relative and base-less operands and a long tail of
  memory-destination forms were not covered (EXTEND-ABC §5.1 lists every residue with its
  reason). Round 2 added the memory-destination forms of the ALU, unary, shift, rotate and
  `shld`/`shrd` operations (S4, S4b; base register and optional index at address size 64 only)
  and the rip-relative, base-less and address-size-32 operands of the other scalar memory cells
  and the rip-relative and base-less operands of the SSE/VEX memory cells (S7).
- **Evidence.** Every stage that adds forms has a kernel-checked non-vacuity witness: a laid-out
  program in the set with `Encodable` and `R` discharged and, except for stage E13a (`vpaddd`,
  `mulx`), a Kraken run through at least one of its new forms to which the headline is applied.
  Round 1 added 3,786 one-instruction hardware vectors that compare the CPU, Kraken and (for all
  but 130 of them) the executed model (`test/hw/README.md`).

## Round 2

Each stage of round 2 is recorded in [design/EXTEND-2.md](design/EXTEND-2.md); its last
section, "Round 2 summary", has the totals and every stage's not-done items. Round 2 proved 256
new cells (operation × width × operand kind, counted as EXTEND-ABC §1.7 counts them): S1 32, S3
12, S4 162, S4b 8, S5 18, S6 24. It also proved 206 new (cell, addressing-mode) variants of
memory cells: 7 base+index (S2), 139 rip-relative or base-less at address size 64 and 60 at
address size 32 (S7). With it all 216 planned forms of round 1 are proved, as are 210 of the 269
residue cells and all 94 addressing-mode variants of EXTEND-ABC §1.7. It added 12,515 hardware
vectors (`test/hw/s1/` to `test/hw/s7/`). No new model or Kraken defect was found. The only
existing statement that changed is the upstream-operation guard `Ext.not_extX_upstream_ops`,
narrowed stage by stage to the forms that stay out.

- **Stage S1** adds forms of the operations upstream Kraken added after the fork. It proved
  `tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64, 32 and 16 bits with a register or a `[b + ix + e]`
  memory source (24 cells, batch `S_bitCount` in `S_A`) and `shlx`, `sarx`, `shrx`, `rorx` at 64
  and 32 bits with register operands (8 cells, batch `S_bmi2` in `S_C`); `Enc.enc` and `Enc.encX`
  now also encode the other new operations, but S1 put no other form in a set (S3 and S7 admitted
  more; `KR/Ext/UpstreamOps.lean` states what stays out). 26 of these 32 forms assume a CPU with
  BMI1, LZCNT, POPCNT and BMI2 (the model has every CPUID feature; without BMI1/LZCNT the
  `tzcnt`/`lzcnt` bytes silently run as `bsf`/`bsr`), unlike `S_xmss`, which keeps such forms out
  (DESIGN §3.8); the 6 `bsr` forms assume that a zero source leaves the destination unchanged
  (AMD; undefined on Intel).
- **Stage S2** (`S_memIx`, `doc/design/EXTEND-2.md`): the base+index residue (a) of EXTEND-ABC
  §1.7, 7 (cell, mode) variants: `mov r32, [b + x*s + e]`, `mov [b + x*s + e], r32`,
  `mov [b + x*s + e], imm` at widths 64/32/16/8 and `xor [b + x*s + e], r64`, appended to `S_A`;
  witness `headline_ext_memIx_witness`; 35 hardware vectors (`test/hw/s2/`), all agree.
- **Stage S3** (`S_bts`, `doc/design/EXTEND-2.md`): the vendored lean-sail moved from v6
  `c816ea7a` to `main` `e4745c82` (tag v10), which fixes `set_slice_int` (I-8); no proof changed. `bts`
  and `btc` with a 64-, 32- or 16-bit register base and a register or immediate offset, 12
  forms, appended to `S_A` as `S_bts` and `S_bts16` (the 4 `bts` forms excluded for I-8, 2 more
  `bts` forms at W16 and 6 `btc` forms); witnesses `headline_ext_btsRax_witness`,
  `headline_ext_btcR11_witness` and `headline_ext_bts16Ax_witness`; 58 hardware vectors
  (`test/hw/s3/`), all agree.
- **Stage S4 (read-modify-write: the memory-operand family).** `S_rmwAlu`: `add or and sub xor cmp test` with a
  memory operand (`[m],r`, `r,[m]`, `[m],imm`) at W8-W64, base + optional index + displacement at
  address size 64; 80 cells, 76 new; `S_rmwCarry`: `adc`/`sbb` the same, 24 cells, 22 new
  (`doc/design/EXTEND-2.md` "Stage S4 as landed" lists them); `S_rmwUnary`: `inc dec neg not [m]`
  at W8-W64, 16 cells, all new; `S_rmwShift`: `rol ror rcl rcr shl shr sar [m]` by 1, `imm8` or
  `cl` at W32/W64, 28 cells, all new; `S_rmwShiftN`: the same at W8/W16, 20 cells, all new
  (`shl shr sar` every count; the rotates by a literal count up to the rotation width only; the
  8 narrow rotates by `cl` excluded for I-6). One read-modify-write library (`rmw_finish`,
  `rmw_finish_st`, `rmw_finish_keep`, `rmw_finish_wur`, `KR/Sim/Forms/Rmw/`) serves every cell.
  `shld`/`shrd` on memory (8 cells) followed in S4b. 1532 hardware vectors for all S4 cells in
  `test/hw/s4/`.
- **Stage S4b (read-modify-write: `shld`/`shrd` on memory).** `S_rmwShxd`: `shld`/`shrd [m], r`
  by `imm8` or `cl` at W32/W64, base + optional index + displacement at address size 64; 8 cells,
  all new (the S4 residue; `doc/design/EXTEND-2.md` "Stage S4b as landed"). Masked count 0 stores
  the loaded value and keeps the flags on both sides; Kraken's undefined `count > w` branch is
  unreachable at these widths; W16 stays excluded. Witness `headline_ext_shxdMem_witness` runs one
  `shld [m]` and one `shrd [m]` step; 432 hardware vectors in `test/hw/s4b/`, all agree.
- **S5, memory-source forms** (18 cells): `movsx r32 ← [m8]/[m16]`, `movzx r64 ← [m8]/[m16]`,
  `cmovcc r,[m]`, `mul [m]`, one-operand `imul [m]`, `imul r,[m]` and `imul r,[m],imm`, at W64
  and W32 where they apply, are in `S_A` (`S_memSrc`). `mulx r,r,[m]` at W64 and W32
  (`S_mulxMem`) and `vpaddd xmm/ymm, xmm/ymm, [m]` (`S_vpadddMem`) are in `S_C`. The operand is
  `[b + e]` or `[b + x*s + e]` at address size 64. The encoder is unchanged. There is a
  Kraken-run witness through every new form. The new hardware vectors are 58 in `test/hw/s5/`,
  216 in `test/hw/s5/mulx/` and 324 in `test/hw/s5/vpaddd/`, and the CPU, Kraken and the model
  agree on all of them, including source faults of a skipped `cmov`.
- **S6, narrow shifts** (`S_narrowShift`, appended to `S_A`; [EXTEND-2.md](design/EXTEND-2.md)
  "Stage S6 as landed"): `sar` r8/r16 by imm8 and `cl`, `shl`/`shr` r16 by imm8, `shl`/`shr`
  r8/r16 by `cl`, every count (10 cells; low-byte registers, not `ah`..`bh`). 6,779 hardware
  vectors over all 42 cells of the S6 brief (`test/hw/s6/`), 4,221 of them on the 10 proved
  cells, all agreeing.
- **S6, narrow `adc`/`sbb`** (`S_narrowCarry`, appended to `S_A`): `adc`/`sbb` r8/r16 with a
  register or an immediate source, every register including `ah`..`bh` (8 cells; 792 of the
  S6 vectors, plus 804 in the `swap`/`noAcc`/`imm := .long` encodings, `test/hw/s6/hint/`, all agreeing).
- **S6, narrow one-operand `mul`/`imul`** (`S_narrowMul`, appended to `S_A`): `mul`/`imul` r8
  (`ax := al * r8`) and r16 (`dx:ax := ax * r16`), every source register including `ah`..`bh`
  and `dx` (4 cells; 216 of the S6 vectors, all agreeing).
- **S6, 16-bit `imul` r,r and r,r,imm** (`S_narrowImul`, appended to `S_A`): `imul r16, r16`,
  `imul r16, r16, imm` and `imul r16, imm`, every 16-bit register and immediate (2 cells; 176 of
  the S6 vectors, all agreeing). The other 16 provable cells of the S6 brief were not proved in round 2.
- **S7, addressing modes** (`S_addrAny`, appended to `S_A`; [EXTEND-2.md](design/EXTEND-2.md)
  "Stage S7 as landed"): one bridge (`enc_gshape`, `operand_any`) for every address-size-64
  operand, and 39 proved scalar memory cells restated over any operand, so each gains its
  rip-relative and base-less (SIB without base) variants (78 (cell, mode) variants, 75 new),
  plus `movsx r64/r32 ← [m8]/[m16]` at address size 32 (4 cells). The 12 bit-count memory cells
  (`tzcnt`/`lzcnt`/`popcnt`/`bsr`) are in the set at every address-size-64 operand too (24 more
  variants; S1's upstream-operation guard narrowed to address size 32 and 8 bits, I-70 closed;
  round 3 stage T5 narrowed it again to address sizes 16 and 8 and a `rip` base at address size
  32).
  Witness `headline_ext_addrAny_witness` (rip-relative, index-only, absolute and
  address-size-32 loads, a rip-relative `cmp m8, imm8`, a base-less address-size-32 load);
  hardware vectors in `test/hw/s7/`.
  Pass 2 (`S_addrAnyX`, appended to `S_C`): the 20 SSE, VEX and `mulx` memory cells under
  `Enc.encX` at every address-size-64 operand (40 new (cell, mode) variants); witness
  `headline_extX_addrAnyX_witness`; 200 vectors in `test/hw/s7/vec/`.
  Pass 3: the 17 remaining scalar memory cells at address size 32 (`movzx r64`, `cmov`, `imul`,
  `mul`, `adc`, `sbb`, `movsxd`, `jmp`/`call [m]`, `imul r, m, imm`; base register with an
  optional index), so all 39 scalar cells of `S_addrAny` now also have their address-size-32 form.
  Pass 4: base-less operands (absolute, index-only) at address size 32 for all 39 cells
  (`…AAny`, a base register or none; bridge `enc_gshape32`, `operand_any32`); 129 vectors.
  In all: 142 address-size-64 (cell, mode) variants (139 new) and 60 address-size-32 ones;
  `S_addrAny` 90 disjuncts, `S_addrAnyX` 10; 468 + 200 vectors.

## Round 3

Each stage of round 3 is recorded in [EXTEND-3.md](design/EXTEND-3.md); its first
section, "Round 3 as integrated", gives the totals, the statement changes and the known gaps.

- **T1, `xchg`** (`S_xchg`, appended to `S_A`; "Stage T1 as landed"): `xchg r, r` at W8-W64
  (every register pair, `ah`..`bh` included, in every encoding the encoder picks: `86`/`87 /r`
  in either field order, `90+r`, and the `nop`s `90` and `66 90`) and `xchg [b + ix + e], r` at
  address size 64, W8-W64 (8 cells), and the memory cells at every other operand (rip-relative
  and base-less at address size 64, base register and base-less at address size 32: 16 (cell,
  mode) variants). Witnesses `headline_ext_xchgHigh_witness` (`xchg ah, al`),
  `headline_ext_xchgMem_witness` (`xchg [rbx], ebx`, the register as the base),
  `headline_ext_xchgRip_witness` (rip-relative) and `headline_ext_xchgA32_witness` (address size
  32, the register as the index). 3,697 hardware vectors in `test/hw/t1/` (1,877 by the stage, 1,820
  more at the integration with the flags set), all agreeing. No
  defect was found. The upstream-operation guard is narrowed to `xchg` with a memory operand at
  address size 8 or 16, or with a `rip` base at address size 32.
- **T2** (18 cells, batch `S_vexA` in `S_C`): `vmovaps`/`vmovdqa` register-register, loads and
  xmm stores (upstream Kraken operations; the ymm stores stay out, I-7, until round 4 stage P4) and
  `shlx`/`sarx`/`shrx`/`rorx` with a memory source, at every address-size-64 operand; guard
  `not_extX_upstream_ops` narrowed; 640 hardware vectors (`test/hw/t2/vec/`), no new defect.
  Pass 2 (batch `S_addrAny32X` in `S_C`, no new cells): 34 address-size-32 variants (`67` prefix;
  base register or none) of S7's 20 vector/`mulx` memory cells and this stage's 14 memory cells;
  guard narrowed again (`a32ProvedB`); 800 hardware vectors (`test/hw/t2/a32/`), no new defect.
- **Stage T3** (`S_t3` in `S_A`) proves 20 more §1.7 residue cells, which leaves 39 of the 59.
  The cells are `movzx r64, r8`, `movzx r64, r16`, `movzx r16, r8|[m8]`, `movsx r16, r8|[m8]`,
  `mov r, r`, `mov r, [m]` and `mov r, imm` at 8 and 16 bits (the high-byte registers included),
  `cmovcc r16, r16|[m]`, `bt r16, r16|imm8`, `lea r16`, `setcc [m8]`, `push r16` and `pop r16`.
  It also extends the byte store `mov [m], r8` to `ah`..`bh`. The witnesses apply `headline_ext` to
  a Kraken step of `mov ah, bl`, `movsx cx, dh`, `mov ah, 0x80` and `cmovne r10w, dx` (4 of the
  21 disjuncts; the others rest on the image check and the vectors). It adds 1193 hardware
  vectors (`test/hw/t3/`, `t3/p2/`, `t3/p3/`). CPU, Kraken and the model agree on all of them. It
  found no new defect.
- **Stage T4** ([EXTEND-3.md](design/EXTEND-3.md), "Stage T4 as landed"): batch
  `S_t4Mul` in `S_A`, 6 cells: one-operand `mul`/`imul` on a byte and on a word in memory, and
  `imul r16, word [m]` and `imul r16, word [m], imm`, at address size 64 with a base register and
  an optional index; witness `headline_ext_t4Mul_witness`. Encoder: `btc` with a memory
  destination (G-enc rows `test/genc/t4/`). 914 hardware vectors (`test/hw/t4/`): every row of a
  proved cell agrees; the `shld`/`shrd` W16 rows agree or, at a count above 16, are undefined in
  Kraken; the `btc [m]` rows agree except 9 probes that found two model defects in
  `btc [m], r` (I-110, I-111). Pass 2: batch `S_t4Shxd16` in `S_A`, 4 cells: `shld`/`shrd`
  r16, r16 by imm8 and by `cl` at every count (above 16 Kraken's undefined value and status are
  instantiated with the model's draws); witness `headline_ext_t4Shxd16_witness`. Pass 3: batch
  `S_t4Shxd16M` in `S_A`, 4 cells: `shld`/`shrd word [m], r16` by imm8 and by `cl` at every
  count; witness `headline_ext_t4Shxd16M_witness`. Also pass 3: batch `S_t4BtcM` in `S_A`, 3
  cells, `btc [m], imm8` at 16, 32 and 64 bits (`upstreamOpB` and `not_extX_upstream_ops`
  narrowed to the `btc [m]` forms that stay out); witness `headline_ext_t4BtcM_witness`. Not
  done: `btc [m], r` (3 cells; proved in round 4 stage P2).
- **Stage T5, read-modify-write forms at every operand (address sizes 64 and 32) and the bit
  counts at address size 32** (`S_rmwAny`, `S_rmwAny32`, `S_bitCountAny32`, appended to `S_A`;
  [EXTEND-3.md](design/EXTEND-3.md) "Stage T5 as landed"): the 176
  read-modify-write cells of S4/S4b (ALU, `adc`/`sbb`, `inc dec neg not`, group 2, `shld`/`shrd`
  on memory) restated over any memory operand `mA : AddrExpr`, one generic theorem per family
  and operand kind, with one address for the load and the store. 340 new (cell, mode) variants
  (170 cells × {rip-relative, base-less}; `python3 -I test/hw/t5/count.py`). Witnesses
  `headline_ext_rmwAny_witness_0` … `_5` (one Kraken step per family at a new operand, including
  rip-relative forms with an immediate after the displacement). 2,700 hardware vectors in
  `test/hw/t5/` (address size 64 and 32), all `-in` cases agreeing. Pass 2: the same cells at
  address size 32 (`S_rmwAny32`, any operand but `rip`), 340 more variants (170 cells × {base
  register, base-less}), witnesses `headline_ext_rmwAny32_witness_0` … `_5`. Pass 3: the 12 bit
  counts with a memory source at address size 32 (`S_bitCountAny32`, any operand but `rip`), 24
  variants (12 cells × {base register, base-less}), witness `headline_ext_bitCountAny32_witness`;
  the upstream-operation guard `not_extX_upstream_ops` is narrowed to the bit counts that stay out
  (address sizes 16 and 8, and a `rip` base at address size 32).
- **Stage U2 (hand-written SDM semantics; [EXTEND-3.md](design/EXTEND-3.md)
  "Stage U2 as landed").** The model has no semantics for `pshufb`, `palignr`, `pblendw`, the SHA
  instructions, VEX `vmovd`/`vmovq`, `vpsrld` by an immediate or any EVEX instruction. `Manual/`
  transcribes their SDM Operation sections and adds a step `xstepM` that runs the model and, where
  the model fails on one of 26 register forms (cells), runs the transcription; the vendored model
  is unchanged. New statements `RefinementForM` / `headline_extX_M` over `xstepM` (implied by the
  existing ones; every existing statement is byte-identical). The transcription agrees with an
  independent Python transcription on 10,000 random cases per operation and with this CPU and
  Kraken on 26,000 vectors (1,000 per form), computes the FIPS 180-4 SHA-256 known answers, and
  Kraken's data operations are proved equal to it for every input (`Manual/Agree.lean`). Encoder
  arms for the 26 forms (G-enc: 2,000 of 2,000 encodable rows agree with GNU as and LLVM MC). One
  Kraken/CPU difference on memory forms: I-130. One deviation of the handlers from the SDM,
  I-131: the VEX/EVEX #UD for CR4.OSXSAVE = 0 / XCR0 was not modelled, and `R` pinned both to 0,
  so the 20 VEX/EVEX cells were proved in states where the SDM faults. Round 4 stage S closed it
  by user decision: it pins CR4.OSXSAVE = 1, XCR0 = `0x2E7` and models the #UD.
  `headline_extM : RefinementForM Enc.encX (S_extX ∨ S_D)` proves all 26 register cells against
  `xstepM`: the seven VEX cells (`vpsrld` xmm/ymm by an immediate, `vmovq x, x`, `vmovd`/`vmovq`
  to and from general registers), the six legacy SSE cells
  (`pshufb`, `palignr`, `pblendw`, the three SHA instructions) and the 13 EVEX cells
  (`vmovdqu32`, `vmovdqa32`, `vprord`, `vpternlogd` at 128/256/512 bits, `vpsrld zmm`), with
  three witness runs through every cell whose final values are the ones this CPU computes
  (`test/u2/witness/lw.c`, `ew.c`, `dw.c`).
  **Not done:** memory operands of the 14 operations (round 4 stage P3 proved the 31 memory cells
  Kraken has at address size 64).

## Round 4

Each stage of round 4 is recorded in [EXTEND-4.md](design/EXTEND-4.md); its last
section, "Round 4 as integrated", has the totals, the statement changes and every stage's
not-done items. In summary:

- **Model.** `vendor/x86isa` is regenerated from ACL2 x86isa `7b6e9d0703` with the legacy
  three-byte maps translated. The translator and its local patch are pinned in
  `vendor/translator/` (I-3 closed), and `scripts/regen-model.sh` reproduces the model byte for
  byte. Two translator bugs are fixed there, I-6 (narrow rotates) and I-7 (VEX.256 stores); the
  fixes are I-200 and I-201.
- **Pinned state.** `R` now pins Linux's CR4.OSXSAVE = 1 and XCR0 = `0x2E7` (user decision). The
  hand-written semantics raises the SDM's VEX/EVEX #UD outside it (I-131 closed). The model
  omits that #UD (I-160, harmless under the pin).
- **New cells** (EXTEND-ABC §1.7 counting): 37 under `RefinementFor`, all under `headline_ext`
  except the 4 ymm stores, which are under `headline_extX` (P1 `push imm`/`push [m]`/`pop [m]` 6,
  P2 `btc [m], r` 3, P5 `adcx`/`adox` 8, P4 the narrow rotates by `cl` and the ymm stores 20).
  31 more are under `headline_extM` (P3, the memory forms of the hand-written instructions). Also
  32 new address-size-32 (cell, mode) variants, and 16 narrow-rotate cells extended to every
  count. The §1.7 residue goes from 25 to 1 (`bswap r16`, which Kraken leaves undefined).
- **Feature bounds** (stage F): for every batch and set, a proof of which CPUID features its
  instructions can need. ADX joined the bounds with `adcx`/`adox`.
- 48,679 new hardware vectors (CPU, Kraken and the model or `xstepM`). Wherever Kraken has a
  step, all three agree. All the disagreements are on vectors where Kraken faults:
  - 44 I-110 probes, where the model completes;
  - 500 stores into an unmapped page, which the model's application view completes;
  - 300 misaligned SHA operands, which this AMD CPU completes (I-130).

  No Kraken defect was found.
- **Statements.** The four headline statements are byte-identical. The other changes are set
  growth, narrowed guards, the pin, and 23 removed statements that became false: about the old
  pin, the three-byte stub, or the fixed defects.
- **Intel run** (2026-12-11, after the round): `test/hw/intel-probe/` on an Intel Core
  i7-12650H. `bsr r32` with a zero source keeps the destination, as on AMD, and the misaligned SHA
  forms raise #GP, as Kraken says (I-130). Every other hardware vector of round 4 ran on the AMD
  CPU only.
- **Not done** (details in EXTEND-4): I-160 stays open in the model (filed upstream as
  acl2/acl2#2127); the I-200 and I-201 upstream texts are not posted. Also not done: address
  size 16 everywhere; address size 32 for P3's 31 cells and P5's memory sources; EVEX broadcast
  forms. (EVEX `disp8*N` was closed after round 4; see the last section.)

Per stage:

- **Stage U1 (the model regenerated at ACL2 master with the three-byte maps; "Stage U1 as
  landed").**
  - `vendor/x86isa` is now generated from ACL2 x86isa `7b6e9d0703` (it was `78cd95edcb`) with
    the legacy `0F 38` / `0F 3A` maps translated. MOVBE, ADCX and ADOX now execute in the model.
    CRC32 reaches ACL2's own stub, and every other three-byte cell is "unimplemented" or #UD.
  - Changes ACL2 master made: the VEX register-index helpers take the processor mode (no change
    in 64-bit mode), and ACL2 fixed (V)MOVMSKPD/S, whose register operands were swapped.
  - Every proof is ported. 27 proof-internal lemmas that name the VEX helpers gain a
    `.Mode_64bit` argument. Every other existing statement is byte-identical, checked
    mechanically, except two U2 lemmas that became false. They said the escape byte alone makes
    the model fail, and MOVBE now executes. They are replaced by narrower lemmas on U2's six
    opcodes (I-140). `headline_extM` and every headline statement are unchanged.
  - The rerun hardware suites and lockstep give the same counts as before. Issues I-1b, I-6, I-7,
    I-9, I-110 and I-111 are unchanged at ACL2 master (stage P4 then fixed I-6 and I-7 in the
    translator). Raw-byte vectors (`test/hw/r4-U1/`):
    the new model agrees with this CPU on 11,000 MOVBE, ADCX, ADOX and (V)MOVMSKPS/PD cases; the
    round-3 model differed on 2,864 of the 3,000 (V)MOVMSK cases.
  - The new dispatch makes Kraken's `adcx`/`adox` provable: 8 cells, left to stage P5.
  - I-3 is closed: `vendor/translator/` pins the translator and its full local patch, and
    `scripts/regen-model.sh` reproduces `vendor/x86isa` byte-for-byte from a clean copy.
- **Stage F (CPU features, T3 witnesses, Intel probe kit; "Stage F as landed")**, no new cells
  and no statement changes. `featuresNeeded` (`KrakenRefinement/Features/`) lists the CPUID
  features an instruction needs beyond x86-64-v1; `features_xmss`/`features_xmss3a20` prove the
  leanXMSS sets need none, one lemma per batch bounds each batch of `S_A`, `S_B`, `S_sse`, `S_C`,
  `S_D`, and `features_ext` (BMI1, LZCNT, POPCNT), `features_extX_low` (also BMI2, AVX, AVX2,
  for every instruction `Enc.encX` encodes: `usesHighVex_of_encodable`) and `features_extM`
  (every feature but ADX, with no hypothesis) bound the extension sets, each feature attained; a
  VEX operation on xmm/ymm16-31, which no headline covers, would add AVX512F/AVX512VL to `S_extX`
  (`features_extX`). The
  17 `S_t3` disjuncts without a witness each get a Kraken step through `headline_ext`
  (`Ext/T3StepWitness.lean`; 21 of 21 now). `test/hw/intel-probe/` is a one-file C probe for
  `bsr r32` with a zero source and for I-130 on an Intel CPU, with this host's output and what
  each Intel answer would mean (run on Intel after the round, above). No defect found.
- **Stage S (CR4.OSXSAVE and XCR0 are now Linux's: CR4.OSXSAVE = 1, XCR0 = 0x2E7; "Stage S as
  landed").** User decision: pin the control state a Linux process on the reference host runs
  under. CR0, CR4.OSFXSR, CR4.OSXSAVE and XCR0 now have Linux's values; the other CR4 bits Linux
  sets (UMIP, FSGSBASE, SMEP, SMAP, PKE, PGE, ...) are read by no proved path (by a census of
  the model's `ctrs` reads) and stay 0 (DESIGN §3.3), so the pin is not the whole state of a Linux process.
  `userInitVal .ctrs` changes in two entries, CR4 `0x620` -> `0x40620` and XCR0 `0` -> `0x2E7`
  (measured with `xgetbv`; another XCR0 is another instance). The headline statements keep their
  text. The hand-written semantics now raises the SDM's VEX/EVEX #UD for CR4.OSXSAVE = 0 or a
  missing XCR0 component (`faultM`), inactive under the pin and live otherwise
  (`faultM_osxsave0`, `xstepM_osxsave0`); I-131 is closed. The model's two `ctrs`-reading checks
  on the proved paths give the same outcome under the old and new pin
  (`Model.XsavePin.chk_exc_fn_pin_agree`), so no per-form proof changed. New model issue I-160:
  x86isa never raises this #UD for the VEX vector forms it executes (harmless under the pin). No new
  cells, no Kraken defect.
- **Stage P1 (`push imm`, `push [m]`, `pop [m]` at W64 and W16; "Stage P1 as landed").** The 6
  remaining cells of the §1.7 `push`/`pop` row are under `headline_ext` (batch `S_p1`): `push imm`
  at every address size, `push [m]` and `pop [m]` with any address-size-64 operand, and at
  address size 32 with a base register or none (batch `S_p1a32`, mode variants). `pop [m]`
  with an rsp-based address stores after the increment and `push [rsp + d]` reads before the
  decrement, on the CPU, in Kraken and in the model alike (`test/hw/r4-P1/`: 127 vectors, all
  agree, 32 of them aliasing cases), so this is proved, not excluded. One `headline_ext` witness
  step per cell, and per address-size-32 variant. No issue, no encoder change. §1.7 residue:
  25 → 19.
- **Stage P2 (`btc [m], r` at address size 64; "Stage P2 as landed")**, 3 new cells (batch
  `S_p2BtcMR` in `S_A`: widths 16, 32 and 64, a register base, any index and displacement).
  - The model accesses one byte, while Kraken loads and stores the operand-size word (I-110).
    Wherever Kraken has a step, all bytes of the word are canonical and present, so the model
    completes too. `wrN_one_btc` proves that the two stores give the same memory. CF is the old
    bit on both sides. No admitted disagreement was found, so no issue was opened.
  - Two guard statements became false and were narrowed to the memory-offset form:
    `btc_mem_reg_not_extX` and the matching conjunct of `not_extX_upstream_ops`. The text of
    every other statement is byte-identical; the definitions `upstreamOpM` and `S_A` grew.
  - 520 hardware vectors (`test/hw/r4-P2/`, this AMD CPU only): all 395 in-range vectors agree.
    In all 125 probes the CPU faults and Kraken fails; the model also faults in 81 and completes
    in the other 44 (I-110).
  - Witness: `headline_ext_p2BtcMR_witness`.
  - Address size 32 stays out (I-111).
- **Stage P5 (`adcx`, `adox`; "Stage P5 as landed").** The 8 cells `adcx`/`adox` × W32/W64 ×
  register/memory source (every address-size-64 operand) are proved against the model's
  three-byte dispatch and appended to `S_A` as `S_adx`, so `headline_ext` covers them, with a
  four-step witness (`headline_ext_adx_witness`). Hardware first: 768 cases, all 16 CF/ZF/SF/OF
  presets, CPU = Kraken = model on all (`test/hw/r4-P5/`). They need ADX: ADX is appended to the
  bounds of `features_A`, `features_ext`, `features_extX`, `features_extX_low` and
  `features_extM` (the only statement changes, set-growth guards), attained by `adcx_ext_adx`.
  The upstream-operation guard needed no change (`adcx`/`adox` are fork operations). Not done:
  memory sources at address size 32. No defect found.
- **Stage P4 (model bugs I-6 and I-7 fixed in the translator; "Stage P4 as landed").**
  - Both defects were in the Sail translator, not in ACL2: the hand-written
    `rotate_left_bits`/`rotate_right_bits` did not reduce the count modulo the width (I-6), and
    `wme-size`'s value was forced to 128 bits, so VEX.256 stores wrote 16 zero bytes (I-7). The
    fixes (I-200, I-201: two hunks of `prelude.sail` and one line of `config_patterns.py`, in
    `vendor/translator/local.patch`) are
    reproduced byte-for-byte by `scripts/regen-model.sh`; `vendor/x86isa` was not edited by hand.
    Upstream-ready texts are in `issues/200-…` and `issues/201-…`, not posted.
  - Hardware (`test/hw/r4-P4/`): of 2,624 narrow-rotate vectors the old model got 1,356 wrong,
    the new one none (and of 2,640 at the rip-relative, base-less and address-size-32 memory
    shapes, `rotmodes/`, 1,962 wrong before, none after); the 156 VEX.256 store vectors that complete on the CPU went from all `I-7`
    to all agree.
  - New cells (EXTEND-ABC §1.7, `python3 -I test/hw/r4-P4/count.py`): 20, the 8- and 16-bit
    rotates by `cl` of a register (8) and of memory (8) and the four ymm stores
    `vmovups`/`vmovdqu`/`vmovaps`/`vmovdqa [m], ymm`; 16 narrow `imm8` rotate cells now hold at
    every count; 24 new address-size-32 variants. Batches `S_rot816X` (`S_B`), `S_rmwShiftNAll`
    (`S_A`), `S_vexStoreY` (`S_C`), each with a witness through `headline_ext`/`headline_extX`.
  - Statement changes: the three I-7 guards (`not_extX_ymm_store`, and the ymm-store conjuncts of
    `not_extX_vmova_out` and `not_extX_upstream_ops`) are narrowed to the ymm stores still
    excluded (address size 16, `rip` at address size 32; `not_extX_ymm_store` also keeps every
    memory-to-memory form). 19 lemmas that stated the old defects are false for the fixed model and
    were removed; the fixed behaviour is stated by the new rotate and store lemmas (16 `*_all`,
    `vmov_b_mem_run_y`/`vmova_b_mem_run_y`, `model_rol8_9_fixed`). No headline changed.
- **Stage P3 (memory operands of the hand-written instructions; "Stage P3 as landed").** 10
  new cells (31 with passes 2 and 3) under `headline_extM`, at every address-size-64 operand: `pshufb`, `palignr`,
  `pblendw` and `sha256rnds2`/`msg1`/`msg2` with an `m128` source, and `vmovd`/`vmovq` to and
  from `m32`/`m64`. They form three new `S_D` batches (five with passes 2 and 3). The manual semantics gains an SDM-cited
  memory path (`Manual/DecodeMem.lean`, `Manual/ExecMem.lean`) that uses the model's
  effective-address and memory accessors.
  - Hardware (`test/hw/r4-P3/`): 10,000 cases, CPU = Kraken = manual on all 9,000 in-range
    cases; the plain model fails on all of them.
  - A misaligned SHA operand is the I-130 disagreement: this CPU completes, Kraken faults, so
    the theorem covers the aligned operands Kraken admits.
  - Statement changes: `xstepM_of_not_intercepted` gains `interceptMemM σ = none`. Two `extMB`
    guards that became false move the address-size-64 memory forms to their accepted lists.
  - Witness: `headline_extM_m_witness`.
  - Pass 2: 12 more cells, the EVEX `vmovdqu32`/`vmovdqa32` loads and stores at 128/256/512
    bits, registers 0-31 (batch `EvexMovMem`). The encoder emits a 32-bit displacement after
    every base register (no EVEX `disp8*N`, which the model does not scale). Hardware: 12,000
    cases, `unexpected: 0`; G-enc: 676 rows, 675 agree with both assemblers at the head (1
    both-reject control). Witness:
    `headline_extM_em_witness`.
  - Pass 3: 9 more cells, the EVEX `vprord`, `vpsrld` and `vpternlogd` with a memory last
    source at 128/256/512 bits, registers 0-31 (batch `EvexArithMem`), again with a 32-bit
    displacement. Hardware: 9,000 cases, `unexpected: 0`; G-enc: 506 rows, 504 agree with both
    assemblers (2 both-reject controls). Witness: `headline_extM_im_witness`.
  - FIPS 180-4 known answers through the memory forms (`test/hw/r4-P3/sha/ShaKatMem.lean`).
  - Not done: address size 32, EVEX `disp8*N` and broadcast (`m32bcst`) forms; no independent
    Python reference for the memory path. No defect found. (`disp8*N` and the decoder reference
    were added after round 4, below.)

## After round 4: EVEX `disp8*N`

Record: [doc/evidence/disp8n.md](evidence/disp8n.md).
- The encoder's 21 proved EVEX memory cells (address size 64) now use the assemblers' default
  encoding (no displacement, `disp8*N`, then disp32); `decodeEvexMem` and the hand-written address
  computation accept ModRM.mod = 01 with the displacement scaled by `N`. The cells are re-proved;
  every headline statement is unchanged. `WitnessDisp8N` applies `headline_extM` to a program
  whose every instruction uses `disp8*N`.
- G-enc: 1,218 rows, all equal to GNU as and LLVM MC. An independent Python decoder
  (`test/disp8n/refdec.py`) agrees on 200,000 random byte strings; its negative control
  disagrees. 21,000 hardware vectors (AMD EPYC 9254): CPU, Kraken and `xstepM` agree.
- Not done: address size 32 (encoded, not proved), address size 16, broadcast, masking.

## After round 4: gate G-parse

Record: [doc/evidence/gparse.md](evidence/gparse.md). A text differential of Kraken's AT&T parser:
each line is parsed by Kraken and encoded by `Enc`, and the bytes are compared with GNU as's and
LLVM MC's for the same text. No statement changed. It found I-301 (a leading-zero literal is read
as decimal; README, "Bugs found").

## Limits of the end-to-end results

These details qualify the README's "What is not covered" and "What is trusted".

- **Two ELFs.** The ae850bda results (`headline_six`) use a stand-in ELF that this project
  assembled and linked from leanVM's assembly text, because leanVM ships no binary. The
  3a2085219b results (`headline_990_verify`, for `verifyHost`: xmss_verify and its five callees)
  use the ELF that leanVM's link recipe builds, run here with the clang 23.1.1 bundled with Lean
  v4.36.0; whether leanVM's CI uses another clang is not known.
- **No real process image.** The composed theorems' start states are synthetic (a hand-placed
  stack and argument buffer, no loader or `_start`) and cover one layout. There is no start state
  for Hasher::update and Hasher::finalize, and `verify_reached`'s verdict on its all-zero inputs
  is not evaluated. `headline_start` and `headline_990_start` each give six start states, with a
  stack, the GOT and `.rodata`.
- **What the vendored model lacks.** It does not implement AVX-512, `vmovd`/`vmovq`, or the legacy
  three-byte maps apart from MOVBE, ADCX and ADOX; only `headline_extM` covers such forms, through
  the hand-written semantics (whose Python cross-check covers the register forms only).
- **Trusted ELF facts**: the stand-in ELF's recipe (`vendor/leanxmss/LeanXmssElf/PROVENANCE`); for
  `verifyHost`, that `scripts/leanvm-elf.sh` runs leanVM's recipe, llvm-objdump's bytes and
  boundaries, and `scripts/import-leanxmss.py --gen 3a20`'s transcription of them
  ([evidence/claimE.md](evidence/claimE.md)).
- **Trusted for the composed theorems**: leanVM's `Spec`, the `Pre`/`Post` predicates,
  `verify_correct`'s hypotheses and `LeanXmss.verifyWithKeccak`, and leanVM's and mathlib's
  prebuilt `.olean` files, which `compose/` imports from a leanVM checkout built elsewhere (its
  build does not re-check those proofs in the kernel). Without the reuse script `compose/` needs
  mathlib's cache (`lake exe cache get`) and is untested.
- **Model defects and the proved sets.** I-6 and I-7 were excluded until the pinned translator
  patch fixed them (round 4 stage P4); I-8 until lean-sail's fix was vendored (round 2 stage S3);
  I-9 concerns only inputs where Kraken has no step. Other wrong forms may remain.
- **Audit.** Besides the three standard axioms, the headline theorems use no `sorry`,
  `native_decide`, `bv_decide`, `implemented_by` or new axiom.
