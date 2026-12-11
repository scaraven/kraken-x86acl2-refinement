# kraken-x86acl2-refinement

This repository proves in Lean that [Kraken](https://github.com/AeneasVerif/kraken)'s
x86-64 semantics is *sound* with respect to the ACL2
[x86isa](https://github.com/acl2/acl2/tree/master/books/projects/x86isa) model:
whatever Kraken proves a program eventually reaches, the x86isa model also
reaches, without faulting.

Kraken's x64 semantics is written by hand, to be fast to test and pleasant to
prove against. x86isa is an older, independently written and widely validated
model of the ISA. We bring the two into one Lean build and prove that
Kraken refines x86isa. Kraken's semantics then becomes something you can check
against a model, not something you have to trust.

The target programs are leanVM's leanXMSS signature verifier
([leanVM PR #990](https://github.com/leanEthereum/leanVM/pull/990)), in two generations:

- at commit ae850bda: eight x86-64 functions, 1,819 instructions, 50 mnemonics. The headline
  theorem below was first established for these.
- at the PR's later head 3a2085219b: six functions, 1,624 instructions. wots_leaf and
  LayerSignature::read are inlined into xmss_verify, and the five callees are unchanged. This is
  the generation whose leanVM proofs are composed with the refinement (Status).

These are the programs whose Kraken proofs we want to carry over to the real machine.

## The theorem

```lean
/-- Whatever Kraken proves with `Eventually step1C` also holds on the model. -/
def RefinementFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (s : MachineState) (σ : XState)
    (post : MachineState → Prop),
    ProgIn S Host.prog → Encodable E hints → R E hints s σ → Eventually step1C post s →
    ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

theorem headline : RefinementFor Enc.enc S_xmss
```

In words: take any code layout, any source of the model's nondeterministic
choices, and a Kraken state `s` and model state `σ` that agree (`R`: same
registers, flags, pc and data memory, with the model's memory holding the
encoder's bytes for every instruction). Suppose Kraken proves that a run from
`s` eventually reaches a state satisfying `post`. Then the model runs `n` steps
without a fault to a state that agrees with a Kraken state satisfying `post`.
Along the way it touches only data memory and the tracked registers and flags.

`R` also fixes the model's control state to the one a Linux user process runs under on the
reference host (AMD EPYC 9254): 64-bit mode at CPL 3, alignment checking off, CR0 = `0x80050033`,
CR4 = `0x40620` (PAE, OSFXSR, OSXMMEXCPT, OSXSAVE) and XCR0 = `0x2E7` (x87, SSE, AVX, opmask,
ZMM_Hi256, Hi16_ZMM, PKRU, as `xgetbv` reports there). The OSXSAVE and XCR0 values date from round 4
stage S (until then CR4 = `0x620`, XCR0 = 0); the headline statements kept their text. A host whose
kernel enables other state (another XCR0) is another instance, which the theorems do not cover
(DESIGN §3.3).

- `S_xmss` covers every instruction form in the ae850bda programs. A
  kernel-checked census confirms this in the default build. At 3a2085219b two xmss_verify
  instructions (`movl $imm32, disp(%rsp)`, the form `MovMI32`) are not accepted by `S_xmss`'s
  classifier. `headline_990 : RefinementFor Enc.enc S_xmss3a20`, with
  `S_xmss3a20 = S_xmss ∨ MovMI32`, is the same theorem for that set
  (`KrakenRefinement/Headline990.lean`). The composition uses it.
- The encoder `Enc.enc` is verified: it is part of the statement and is not
  trusted.
- `headline_six` discharges the program and encoder premises for the six ae850bda functions
  memcpy, memset, keccak_f, Hasher::update, Hasher::finalize and LayerSignature::read at their
  addresses in the stand-in ELF. `headline_990_verify` discharges them at 3a2085219b for
  `verifyHost`, which holds xmss_verify and its five callees at their addresses in the ELF that
  leanVM's own recipe links.
- `headline_start` and `headline_990_start` show the start relation is satisfiable on six start
  states for each generation. The states include a stack, the GOT and `.rodata`.
- `headline_step1` and `headline_990_step1` (with their `Spec`-shaped corollaries
  `headline_ret` and `headline_990_ret`) take Kraken's own `step1` in place of `step1C`
  (see Status).
- Every headline theorem depends only on `propext`, `Classical.choice` and
  `Quot.sound`. There is no `sorry`, `native_decide`, `bv_decide`,
  `implemented_by` or new axiom.

## The extended instruction set

`S_xmss` is exactly what leanXMSS uses. A second set of theorems covers much more of Kraken's
instruction set, so that the refinement stays usable when leanVM's code or compiler flags change
(plan and record: [doc/design/EXTEND-ABC.md](doc/design/EXTEND-ABC.md)).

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
  and proved these forms (see "Round 4"). In round 1 the memory operands of the new forms were
  a base register plus an optional index at address size 64 (and 32 for the `S_xmss3a20` memory
  forms and the string forms), and rip-relative and base-less operands and a long tail of
  memory-destination forms were not covered (EXTEND-ABC §5.1 lists every residue with its
  reason). Round 2 added the memory-destination forms of the ALU, unary, shift, rotate and
  `shld`/`shrd` operations (S4, S4b; base register and optional index at address size 64 only)
  and the rip-relative, base-less and address-size-32 operands of the other scalar memory cells
  and the rip-relative and base-less operands of the SSE/VEX memory cells (S7); see "Round 2"
  below.
- **Evidence.** Every stage that adds forms has a kernel-checked non-vacuity witness: a laid-out
  program in the set with `Encodable` and `R` discharged and, except for stage E13a (`vpaddd`,
  `mulx`), a Kraken run through at least one of its new forms to which the headline is applied.
  Round 1 added 3,786 one-instruction hardware vectors that compare the CPU, Kraken and (for all
  but 130 of them) the executed model (`test/hw/README.md`); round 2 added 12,515 more.

### Round 2

Each stage of round 2 is recorded in [doc/design/EXTEND-2.md](doc/design/EXTEND-2.md); its last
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
  Not yet: `shld`/`shrd` memory (8); 1532 hardware vectors for all S4 cells in `test/hw/s4/`.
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
- **S6, narrow shifts** (`S_narrowShift`, appended to `S_A`; [doc/design/EXTEND-2.md](doc/design/EXTEND-2.md)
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
  the S6 vectors, all agreeing). The other 16 provable cells of the S6 brief are not proved yet.
- **S7, addressing modes** (`S_addrAny`, appended to `S_A`; [doc/design/EXTEND-2.md](doc/design/EXTEND-2.md)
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

### Round 3

Each stage of round 3 is recorded in [doc/design/EXTEND-3.md](doc/design/EXTEND-3.md); its first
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
- **Stage T4** ([doc/design/EXTEND-3.md](doc/design/EXTEND-3.md), "Stage T4 as landed"): batch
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
  [doc/design/EXTEND-3.md](doc/design/EXTEND-3.md) "Stage T5 as landed"): the 176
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
- **Stage U2 (hand-written SDM semantics; [doc/design/EXTEND-3.md](doc/design/EXTEND-3.md)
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
  **decision needed**: I-131 (the VEX/EVEX #UD for CR4.OSXSAVE = 0 / XCR0 is not modelled, and
  `R` pins both to 0, so the 20 VEX/EVEX cells are proved in states where the SDM faults; closed
  in round 4 stage S, which pins CR4.OSXSAVE = 1, XCR0 = `0x2E7` and models the #UD).
  `headline_extM : RefinementForM Enc.encX (S_extX ∨ S_D)` proves all 26 register cells against
  `xstepM`: the seven VEX cells (`vpsrld` xmm/ymm by an immediate, `vmovq x, x`, `vmovd`/`vmovq`
  to and from general registers), the six legacy SSE cells
  (`pshufb`, `palignr`, `pblendw`, the three SHA instructions) and the 13 EVEX cells
  (`vmovdqu32`, `vmovdqa32`, `vprord`, `vpternlogd` at 128/256/512 bits, `vpsrld zmm`), with
  three witness runs through every cell whose final values are the ones this CPU computes
  (`test/u2/witness/lw.c`, `ew.c`, `dw.c`).
  **Not done:** memory operands of the 14 operations (round 4 stage P3 proved the 31 memory cells
  Kraken has at address size 64).

### Round 4

Each stage of round 4 is recorded in [doc/design/EXTEND-4.md](doc/design/EXTEND-4.md); its last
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
- **Not done** (details in EXTEND-4): `bsr r32` with a zero source and I-130 need a run on an
  Intel CPU (`test/hw/intel-probe/`); I-160 stays open; the upstream reports are drafted but
  not posted (user decision). Also not done: address size 16 everywhere; address size 32 for
  P3's 31 cells and P5's memory sources; EVEX `disp8*N` and broadcast forms.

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
  each Intel answer would mean; it has not been run on Intel. No defect found.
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
    Python reference for the memory path. No defect found.

## Design

These are the main features of the development.
- **Refinement, not bisimulation.** Kraken may be more restrictive than the
  hardware; it must never promise something the hardware does not do. One
  Kraken step is matched by some number `n` of model steps.
- **Kraken is imported, never copied.** The theorem mentions Kraken's own
  `step1`, `MachineState` and `Instr`, from upstream Kraken: AeneasVerif/kraken `main` 5b3a3cbd
  plus PR #274, pinned as
  [scaraven/kraken@f714b538](https://github.com/scaraven/kraken/tree/f714b538699bffc53d9952dba293f700835dab68)
  (branch `refinement/main-plus-274`). A proof about Kraken's definitions transfers without a
  translation step. Until December 2026 the pin was the fork the leanXMSS proofs use,
  [kevaundray/kraken@6930e39](https://github.com/kevaundray/kraken/tree/6930e39c710ac5e5307612e985f97520858023ab);
  `doc/PORT-KRAKEN-MAIN.md` lists every statement the move changed.
- **The model is regenerated, not hand-ported.** x86isa is translated ACL2 →
  Sail → Lean by the
  [sail-x86-from-acl2](https://github.com/rems-project/sail-x86-from-acl2)
  pipeline, then lightly post-processed by a logged script
  (`scripts/postprocess_model.py`). It is generic over the source of
  nondeterministic choices, so the theorem holds for every choice.
- **Kraken works one level above binaries; the model runs bytes.** A verified
  encoder bridges the two. Layouts and instruction sizes are hypotheses
  (`Encodable`), so Kraken stays layout-agnostic and the theorem still says
  something about a concrete ELF.
- **Proof by instruction.** A per-instruction simulation (`InstrSimFor`) lifts
  to a step simulation, then to refinement. The 73 instruction forms of `S_xmss`
  (ae850bda), and `MovMI32` for 3a2085219b (`instrSim_movMI32`), are proved
  in small, separately built batches. This keeps the model's large dispatch
  functions out of any single elaboration.
- **Testing alongside proving.** A three-way lockstep harness runs Kraken's
  interpreter, the x86isa model and its executable form side by side. Over
  about 335,000 steps it found 0 disagreements
  ([doc/evidence/lockstep3.md](doc/evidence/lockstep3.md)). A hardware run compares the model,
  Kraken and this machine's CPU (AMD Zen 4) on 42,525 one-instruction inputs. It found no error
  that Kraken and the model share, and it confirmed bug I-6 on hardware
  ([doc/evidence/hw-model.md](doc/evidence/hw-model.md); I-6 is fixed in the pinned translator
  since round 4 stage P4). Both runs cover the ae850bda programs.
  For 3a2085219b, the hardware and lockstep evidence is smaller: vectors for the new `MovMI32`
  form and the first 9,000 steps of xmss_verify at `verifyHost` (hw-model.md, "The 3a2085219b
  generation").

## Status

The headline theorem is proved and builds in the default target.

**Composition with leanVM** (`compose/`, a separate Lake package,
[doc/evidence/compose.md](doc/evidence/compose.md)). *Parked:* leanVM's proofs are written
against the fork `kevaundray/kraken@6930e39c`, which `compose/` still pins, while this package now
pins upstream Kraken (`scaraven/kraken@f714b538`); the two do not build together. `compose/` is
unchanged and is revived when leanVM moves to upstream Kraken. What follows describes it as it
was built against the fork. At leanVM PR #990's head 3a2085219b,
leanVM's `verify_correct` and its five callee contracts are composed with `headline_990_ret` on
`verifyHost`:

- `verify_refines`: leanVM's `verify_correct` on the x86isa model. Given its preconditions, the
  lift's address-space margin and canonical return address, and `R` at xmss_verify's entry, the
  model runs without a fault to a state related to one that meets `verify_correct`'s
  postcondition. `verify_model` reads that off the model state: RIP is the return address, RAX is
  `LeanXmss.verifyWithKeccak`'s verdict, RSP is 8 higher, the callee-saved registers and memory
  outside the stack frame are unchanged.
- `memcpy_refines`, `memset_refines`, `keccakF_refines`, `update_refines`, `finalize_refines`:
  the same for each callee contract, from the generic `spec_refines`.
- `memcpy_reached`, `memset_reached`, `keccakF_reached`, `verify_reached`: all hypotheses of the
  memcpy, memset, keccak_f and `verify_correct` theorems are shown jointly satisfiable on synthetic
  start states, and from those states the model runs each of the four functions to its return.

The side conditions at 3a2085219b, on the ELF leanVM's recipe links, are in
[doc/evidence/claimE.md](doc/evidence/claimE.md). The lift from `step1` to `step1C` is in
[doc/evidence/lift.md](doc/evidence/lift.md).

What is *not* covered:

- **xmss_verify and wots_leaf at ae850bda** (784 instructions) are in `S_xmss`, but no layout
  at their ELF addresses is `Encodable`. This is because of an alignment drift in
  leanVM's ELF witness (issue I-2). `headline_i2` states the gap as a theorem. I-2 does not
  arise at 3a2085219b, where `verifyHost` (xmss_verify and its five callees) is `Encodable`.
- **The premise is `step1C`, not Kraken's `step1`.** `step1C` additionally
  requires every successor to have a canonical pc and rsp, which Kraken does not
  check (issue I-1a). `headline_step1` closes the gap generically: it takes
  Kraken's plain `Eventually (step1 Host.exe Host.gotSlot)` premise, for every program that
  passes a kernel-checked stack-discipline check (all eight ae850bda and all six 3a2085219b
  functions do), every start state with a mapped stack and an address-space margin, and
  every postcondition whose states have a canonical pc and rsp (for leanVM's
  `Spec`, a canonical return address). It keeps the headline's `ProgIn` and `Encodable`, so far
  discharged for six ae850bda functions at their stand-in layout and for `verifyHost` at
  3a2085219b. The margin and the canonical return address are not implied by leanVM's
  preconditions, so they remain hypotheses of the composed theorems.
- **Two ELFs, one per generation.** The ae850bda results use a stand-in ELF that this project
  assembled and linked from leanVM's assembly text (rustc's integrated assembler in place of
  `clang -c`, an assembly `_start`), because leanVM ships no binary. The 3a2085219b results,
  including the composition, use the ELF that leanVM's own link recipe (`run/xmss-check.sh`)
  builds. This project ran that recipe (`scripts/leanvm-elf.sh`) with the clang 23.1.1 bundled
  with Lean v4.36.0. Whether leanVM's CI uses another clang build is not known.
- **No run from a real process image.** The start states of the model runs above
  satisfy leanVM's preconditions but are synthetic (a hand-placed stack and argument
  buffer, no loader or `_start`), and only one layout (`verifyHost`) is covered. No
  start state is given for Hasher::update and Hasher::finalize, and the verdict that
  `verify_reached` computes on its all-zero inputs is not evaluated.

The design, the decisions (D-A to D-R) and the measured costs are in
[doc/DESIGN.md](doc/DESIGN.md). The evidence for the ae850bda headline is in
[doc/evidence/headline.md](doc/evidence/headline.md). A readable report is
at [doc/report/headline-report.html](doc/report/headline-report.html) (regenerated
after stages ELF, LIFT, HW and COMPOSE); the extension to groups A, B and C is reported in
[doc/report/extension-report.html](doc/report/extension-report.html).

## Bugs found

Upstream status checked on 2026-12-09 (rows I-160, I-200 and I-201 added in round 4; nothing was
posted upstream in round 4, by user decision). "Where" names the layer that holds the defect; for
the model this was settled by reading ACL2 `78cd95e`, the Sail translator's hand-written prelude
and lean-sail (not by running ACL2). Since round 4 stage U1 the model is generated from ACL2
`7b6e9d0703`, where I-1b, I-9, I-110 and I-111 are unchanged.

| id | where | what | status |
|---|---|---|---|
| I-1a | Kraken | accepts jumps, calls and returns to non-canonical addresses (hardware faults) | filed: [AeneasVerif/kraken#301](https://github.com/AeneasVerif/kraken/issues/301) (open); fix proposed in [#313](https://github.com/AeneasVerif/kraken/pull/313) (open, indirect targets and `ret` only). [issues/1-…](issues/1-noncanonical-control-transfer) |
| I-4 | Kraken | `.align`'s fill byte is treated as a no-op | filed: [AeneasVerif/kraken#303](https://github.com/AeneasVerif/kraken/issues/303) (open) |
| I-5 | Kraken | Intel printer omits `OFFSET` on symbolic shift counts | filed: [AeneasVerif/kraken#310](https://github.com/AeneasVerif/kraken/issues/310) (open). [issues/4-…](issues/4-intel-shift-count-offset) |
| — | Kraken | printer bugs on Lean-built ASTs | filed: [#290](https://github.com/AeneasVerif/kraken/issues/290), [#291](https://github.com/AeneasVerif/kraken/issues/291) (open) |
| I-2 | leanVM | ELF witness drifts after a zero-byte `.p2align` | fixed in [leanEthereum/leanVM#992](https://github.com/leanEthereum/leanVM/pull/992) (merged into the branch of [#990](https://github.com/leanEthereum/leanVM/pull/990); `elf_witness.py` uses `instrByteLen`); reaches `main` when #990 merges. [issues/2-…](issues/2-elf-witness-align-drift) |
| I-1b | ACL2 x86isa (executed) | a `ret` or `pop` whose stack access is canonical but which leaves RSP non-canonical does not complete: `ret` stops with a model error, `pop` raises #SS(0). Hardware completes both and faults (#SS) only on the next stack access. `add-to-*sp`'s doc string calls this a deliberate "safe" choice | filed: [acl2/acl2#2123](https://github.com/acl2/acl2/issues/2123) (text: `issues/1-noncanonical-control-transfer/drafts/acl2-issue.md`); ACL2 run `issues/acl2-runs/caseB.out`. DESIGN §7 |
| I-6 | Sail translation (`translator/handwrittenSupport/prelude.sail`, `rotate_left_bits`/`rotate_right_bits`) | 8- and 16-bit `rol`/`ror`/`rcl`/`rcr` by a masked count above the width, by immediate or `%cl` (confirmed on hardware: 436 + 247 MODEL WRONG vectors). ACL2 rotates with `fast-rotate-left`, which reduces the count | filed: [rems-project/sail-x86-from-acl2#8](https://github.com/rems-project/sail-x86-from-acl2/issues/8) (open); ACL2 is correct. **Fixed locally** in round 4 stage P4 (I-200, pinned translator patch); the rotates are now proved. DESIGN §7, `issues/6-model-narrow-rotate/` |
| I-7 | Sail translation | the VEX.256 store `vmovups`/`vmovdqu [m], ymm` writes the low 16 bytes and 16 zero bytes (confirmed on hardware: all 108 ymm-store vectors, CPU = Kraken). ACL2's `x86-operand-to-zmm/mem` writes `operand-size` (32) bytes | filed: [rems-project/sail-x86-from-acl2#9](https://github.com/rems-project/sail-x86-from-acl2/issues/9) (latent in the published snapshot); ACL2 is correct. **Fixed locally** in round 4 stage P4 (I-201, pinned translator patch); the ymm stores are now proved. DESIGN §7, `issues/7-model-vex256-store/` |
| I-8 | lean-sail v6 `c816ea7a` (`set_slice_int`) | `bts` with a register base writes 0 or −1 (the base is cut to one bit; `btr`/`btc` share the code) (confirmed on hardware: 3 of 4 vectors, the fourth agrees by coincidence). Sail's `set_slice_int('w, n, lo, bits('w))` takes `'w` as the slice width; lean-sail truncates `n` to it. ACL2 (`part-install … :width 1`) is correct. Unrelated to acl2/acl2#2066 (memory base, negative offset; fixed) | fixed upstream (rems-project/lean-sail `aa16711`) and consumed: the vendored lean-sail is `main` `e4745c82` since round 2 stage S3, the three vectors agree, and `bts`/`btc` on a register base are proved (`S_bts`, `S_bts16`). DESIGN §7, `issues/8-model-bts/` |
| I-9 | ACL2 x86isa (executed) | a misaligned `movaps`/`movdqa` (and `paddd`/`pshufd`) memory operand completes where the CPU raises #GP (224 vectors: CPU #GP, Kraken `gp_unaligned`, model completes); a fidelity gap only, since Kraken's step is `False` there. ACL2 checks alignment only when #AC checking is enabled (`alignment-checking-enabled-p`), with no 16-byte #GP for exception-type-1 instructions | filed: [acl2/acl2#2122](https://github.com/acl2/acl2/issues/2122) (text: `issues/9-model-sse-align/drafts/acl2-issue.md`); ACL2 run `issues/acl2-runs/caseA.out`. No acl2/acl2 issue covers it (nearest: [#1528](https://github.com/acl2/acl2/issues/1528), other instructions). DESIGN §7, `issues/9-model-sse-align/` |
| I-110 | ACL2 x86isa (`bit.lisp`, located 2026-12-11; one-byte access, which the SDM permits) | `btc [m], r` (`0F BB`, bit-string addressing) reads and writes the one byte that holds the bit; the CPU and Kraken access the operand-size word, so a word straddling into an unmapped page faults on the CPU and in Kraken but not in the model (6 vectors). Kraken fails there, so the refinement is not contradicted, but a proof must relate the two stores | filed as [acl2/acl2#2126](https://github.com/acl2/acl2/issues/2126) (2026-12-11); unchanged at ACL2 `7b6e9d0703`. Since round 4 stage P2 `btc [m], r` is proved at address size 64 with a register base (`S_p2BtcMR`: where Kraken has a step the model's one-byte store gives the same memory); the other `btc [m], r` forms stay out. `issues/110-model-btc-bitstring-width/` |
| I-111 | ACL2 x86isa (`bit.lisp`, located 2026-12-11; also `bt`/`bts`/`btr`) | `btc [m], r` at address size 32 does not wrap the bit address at 2^32; the CPU and Kraken do (3 vectors: the model faults, the CPU and Kraken complete), so the simulation of that form is false | filed as [acl2/acl2#2125](https://github.com/acl2/acl2/issues/2125) (2026-12-11); excluded (`not_extX_upstream_ops`). `issues/111-model-btc-addr32-wrap/` |
| I-130 | Kraken (vs this AMD CPU) | `sha256rnds2`/`sha256msg1`/`sha256msg2` with a misaligned memory source: Kraken raises #GP (`checkAlign`, as the Intel SDM's Type 4 class says), the Zen 4 CPU completes (21 of 154 alignment cases; every other form agrees). Kraken is the stricter side, so no proved property is contradicted; the SHA memory forms proved in round 4 stage P3 cover the aligned operands Kraken admits | not filed: an AMD-only difference. A 12th Gen Intel Core i7-12650H raises #GP as Kraken does (`test/hw/intel-probe/intel-i7-12650h.out`, 2026-12-11). `issues/130-kraken-sha-align-amd/` |
| I-131 | hand-written semantics (`KrakenRefinement/Manual/`) | the VEX/EVEX handlers omit the SDM's #UD for CR4.OSXSAVE = 0 / XCR0 not enabling the state, and `R` pins both to 0, so the 20 VEX/EVEX cells of `S_D` are proved in states where the SDM faults (`osxsave_gap`); decision D-K (a) extended to this code | **closed** in round 4 stage S (user decision 2026-12-10): `faultM` models the #UD and `R` pins CR4.OSXSAVE = 1, XCR0 = `0x2E7`. `issues/131-manual-osxsave-xcr0/` |
| I-160 | ACL2 x86isa (executed; present at `7b6e9d0703`) | the model raises no #UD for its VEX vector forms when CR4.OSXSAVE = 0 or XCR0 lacks the AVX state (`chk_exc_fn` reads neither; `Model.XsavePin.chk_exc_legacy_run_r3`; 8 VEX forms executed with OSXSAVE = 0, XCR0 = 0 in `test/hw/r4-S/`). Harmless for the statements: the pinned state satisfies the SDM's condition | filed as [acl2/acl2#2127](https://github.com/acl2/acl2/issues/2127) (2026-12-11). `issues/160-model-no-osxsave-ud/` |
| I-200 | Sail translation (fix for I-6) | the translator patch: `rotate_left_bits`/`rotate_right_bits` reduce the count modulo the width (REGEN-2026-NOTES item 20) | fixed locally (`vendor/translator/local.patch`); upstream text ready, not posted. `issues/200-translator-rotate-mod-width/` |
| I-201 | Sail translation (fix for I-7) | the translator patch: `wme-size`'s value is forced to `bits(256)`, not `bits(128)` (REGEN-2026-NOTES item 21) | fixed locally (`vendor/translator/local.patch`); upstream text ready, not posted. `issues/201-translator-wme-size-256/` |

## Model scope

The statement is about a sequential 64-bit user-mode process.

Included
- 64-bit mode, including 32-bit and smaller operations available in this mode
- General-purpose registers with partial-register access, and status flags
- Data memory, including the red zone, and an adversarial-signal variant
  (`headline_sig`) for code that keeps live data below `rsp - 128`
- Every instruction form used by leanXMSS (`S_xmss` at ae850bda, `S_xmss3a20` at
  3a2085219b), including `.align` padding
- The extended sets `S_ext` and `S_extX` (above): legacy SSE and VEX forms on xmm and ymm
  registers, with no change to the pinned user-mode configuration

Excluded
- Paging, page permissions and virtual memory
- Interrupts and signals (except in `headline_sig`), and system state
- Instructions outside `S_extX` (the headline and the composition use `S_xmss` and
  `S_xmss3a20`), apart from the `S_D` cells that `headline_extM` covers through hand-written
  semantics (`pshufb`, `palignr`, `pblendw`, SHA, VEX `vmovd`/`vmovq` and `vpsrld` by an
  immediate, EVEX forms); SSE floating point. The vendored model itself does not implement
  AVX-512, `vmovd`/`vmovq` or the legacy three-byte maps (0F 38 / 0F 3A) apart from MOVBE, ADCX
  and ADOX, which execute since round 4 stage U1 (EXTEND-ABC §1.6)
- Completeness: places where Kraken is stricter than the hardware

## Trusted base

- **The model translation.** The ACL2 → Sail → Lean translation of x86isa is
  trusted. Bugs I-6 to I-9 show it can be wrong. The proved sets excluded the forms where it was
  known to be wrong (I-6 and I-7 until round 4 stage P4 fixed them in the pinned translator, I-200
  and I-201; I-8 until lean-sail's fix was vendored); I-9 concerns only inputs on which Kraken has
  no step, so it excludes nothing. The translator and its local patch are pinned in
  `vendor/translator/` and `scripts/regen-model.sh` reproduces the model byte-for-byte (round 4
  stage U1). Other wrong forms may remain unknown.
- **The statement.** The definitions in `KrakenRefinement/Statement/` are
  trusted: `R`, `Frame`, `step1C`, `runN`, `Canonical` and the idealised process. So is
  `DomMargin` (`KrakenRefinement/Lift/Step1.lean`), the margin hypothesis that the composed
  theorems keep next to a canonical return address.
- **leanVM's statements**, for the composed theorems: `Spec`, the `Pre`/`Post` predicates,
  `verify_correct`'s hypotheses and `LeanXmss.verifyWithKeccak`, read as leanVM states them.
- **The ELF facts.** For the ae850bda hosts, the stand-in ELF's build recipe
  (`vendor/leanxmss/LeanXmssElf/PROVENANCE`). For `verifyHost` at 3a2085219b, the claim that
  `scripts/leanvm-elf.sh` runs leanVM's link recipe (with the Lean-bundled clang),
  llvm-objdump's instruction bytes and boundaries, and `scripts/import-leanxmss.py --gen 3a20`'s
  transcription of them (`vendor/leanxmss3a20/LeanXmss3a20Elf/ELF-PROVENANCE`,
  [doc/evidence/claimE.md](doc/evidence/claimE.md)).
- **leanVM's and mathlib's prebuilt `.olean` files.** `compose/` imports leanVM's proofs from a
  leanVM checkout built elsewhere (`compose/reuse-leanvm-build.sh`). Its build replays those
  files and does not re-check leanVM's or mathlib's proofs in the kernel; they were checked when
  that checkout was built. The axiom audit reads their axioms from the same files.
- **The CPU features, for the round-2 forms of `S_ext`/`S_extX`.** The model reports every CPUID
  feature present, so programs using the S1 forms are covered only on a CPU with BMI1, LZCNT,
  POPCNT and BMI2, whose `bsr` leaves the destination unchanged on a zero source
  ([doc/design/EXTEND-2.md](doc/design/EXTEND-2.md), DESIGN §3.8); since round 4 stage P5
  `adcx`/`adox` also need ADX, and `headline_extM` needs the features of `features_extM`.
  `KrakenRefinement/Features/` proves which features each set can need.
- **The Lean kernel**, including its evaluation in `decide +kernel`.

Kraken's interpreters, the encoder and this project's proofs are checked, not trusted. leanVM's
proofs are checked by the leanVM build that produced the `.olean` files above.

## Building

Requires `elan`. The toolchain is pinned in `lean-toolchain` (Lean v4.36.0).

Kraken is pinned in `lakefile.toml` to `scaraven/kraken@f714b538` (upstream `main` 5b3a3cbd plus
PR #274), which builds with the same Lean v4.36.0.

lean-sail is vendored in `vendor/lean-sail` at rems-project/lean-sail `main` `e4745c82` (tag v10), with
its `lean-toolchain` set to v4.36.0 (`vendor/lean-sail/PROVENANCE`).

```sh
lake build                                   # default target: KrakenRefinement
lake env lean test/headline/Axioms.lean      # axiom audit of every headline theorem
lake build Lockstep3 HwVec                   # lockstep harness (test/lockstep3/README.md), hw vectors
test/hw/movmi32/run.sh W                     # model, Kraken and CPU on MovMI32 (test/hw/README.md)
# parked until leanVM moves to upstream Kraken (compose/ pins the fork 6930e39c):
compose/reuse-leanvm-build.sh LEANVM         # once: reuse a built leanVM checkout at 3a2085219b
(cd compose && lake build)                   # leanVM's theorems on the model, with axiom audit
```

The vendored model (`vendor/x86isa`) is large and takes a while to build the
first time. Later builds reuse it. `compose/` was built only after the reuse script; building it
without one (Lake cloning the pinned revisions) is untested and needs mathlib's cache
(`lake exe cache get`) to avoid compiling mathlib (`doc/evidence/compose.md` §4).

## Layout

| path | contents |
|---|---|
| `KrakenRefinement/Statement/` | the statements: `R`, `StepSimFor`, `RefinementFor` and the start relation |
| `KrakenRefinement/Encoder/` | the verified encoder |
| `KrakenRefinement/Sim/` | per-instruction simulation proofs, in batches |
| `KrakenRefinement/Programs/` | the ae850bda programs at their stand-in ELF layout: census, start states |
| `KrakenRefinement/Programs3a20/` | the 3a2085219b programs at the leanVM-recipe ELF layout: census, `MovMI32`, `S_xmss3a20`, `verifyHost`, start states |
| `KrakenRefinement/Lift/` | the stack-discipline check and the `step1 → step1C` lift |
| `KrakenRefinement/Headline*` | the headline theorems (`Headline.lean`, `Headline/`: ae850bda and generic; `Headline990*`: 3a2085219b; `HeadlineExt.lean`, `HeadlineExtX.lean`: the extended sets) |
| `KrakenRefinement/Ext/` | the extended sets (`Set.lean`, `SetX.lean`), monotonicity, per-batch embeddings and witnesses, the step1 route over `StackDisciplineX` (`Ext/Lift/`) |
| `vendor/x86isa/` | the regenerated x86isa model (Sail → Lean), with `PROVENANCE` |
| `vendor/leanxmss/` | leanVM's leanXMSS programs at ae850bda and the stand-in ELF data |
| `vendor/leanxmss3a20/` | leanVM's programs at 3a2085219b and the leanVM-recipe ELF data |
| `compose/` | separate package: leanVM's x86-64 theorems composed with the refinement (parked: pins the Kraken fork) |
| `scripts/` | importers, the model post-processor, `leanvm-elf.sh`, `check-layout.py` |
| `test/` | axiom audits, census, lockstep and differential tests |
| `test/hw/` | the model, Kraken and the CPU on the same inputs |
| `doc/` | design, evidence, reviews and reports |
| `issues/` | bug write-ups and drafts for upstream |

## How this was made

This project was developed with Claude Code (Claude Opus 5.5). Every stage went
through implementation, adversarial review by separate agents, and fix rounds;
the reviews are in `doc/evidence/REVIEW-*.md`.
