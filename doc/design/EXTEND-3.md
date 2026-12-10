# Extension round 3

Round 3 works through the Not-done table of [EXTEND-2.md](EXTEND-2.md) ("Round 2 summary"). Each
stage has its own "as landed" section below. Cells are counted as EXTEND-ABC §1.7 counts them:
operation × width × operand kind. Addressing-mode and address-size variants of a memory cell are
counted separately.

## Stage T1 as landed (`S_xchg`)

This section states the final state of T1 (after both passes and the review close-out). The pass
history is in the last paragraph.

**Scope.** `xchg` is one of the operations upstream Kraken added after the fork (EXTEND-2 stage
S1). Round 2 left all of it out: `xchg r, r` at W8-W64 (4 cells) and `xchg [m], r` at W8-W64
(4 cells). T1 proves all 8 cells, and the memory cells at every operand S7 covers. They form one
batch, `S_xchg`, appended to `S_A`:

| predicate | instruction | file |
|---|---|---|
| `XchgRR w` | `xchg d, s`, any two registers of width `w` (`ah`..`bh` included), any address-size tag | `KR/Sim/Forms/Xchg/Kraken.lean` |
| `XchgMR w` | `xchg [b + ix + e], r`, base register, optional index, address size 64 | `KR/Sim/Forms/Xchg/Kraken.lean` |
| `XchgMRAny w` | `xchg [m], r`, address size 64, any `m : AddrExpr` | `KR/Sim/Forms/Xchg/MRAny.lean` |
| `XchgMR32Any w` | `xchg [m], r`, address size 32, `m = ⟨Option.map RegOrRip.reg bo, ix, e⟩` (base register or none, no `rip`) | `KR/Sim/Forms/Xchg/MR32.lean` |

`S_xchg i := ∃ w, XchgRR w i ∨ XchgMR w i ∨ XchgMRAny w i ∨ XchgMR32Any w i`
(`KR/Sim/Forms/Xchg.lean`). `XchgMR w` is contained in `XchgMRAny w`; it stays so that the set
only grows. Operands the encoder refuses (an `rsp` index; `rip` with an index; `ah` with a REX
register) satisfy the predicates and are covered only vacuously through `Encodable`, as in E8's
`NarrowRR` and S7's `…Any` forms.

**Count.** Every predicate takes every width, so the cells are 4 widths × 2 operand kinds = 8
(`grep -n 'def Xchg\|def S_xchg' KrakenRefinement/Sim/Forms/Xchg.lean
KrakenRefinement/Sim/Forms/Xchg/*.lean`). The memory cells, counted in (cell, mode) variants as S7
counts them: address size 64 {base register (S4's shape), rip-relative, base-less (absolute,
index-only)} and address size 32 {base register (with or without an index), base-less}: 4 cells ×
5 = 20 variants. Pass 1 proved the 4 base-register variants at address size 64; pass 2 the other
16.

**Encodings.** `Enc.xchgOp` (unchanged) emits, for two registers:
- `86`/`87 /r` with `s` in `reg` and `d` in `rm`, or with the fields exchanged under the hint
  `swap`;
- `90+r` at W16-W64 when one operand is the accumulator, unless the hint is `noAcc`. The
  exception is `xchg %eax, %eax`, which is always `87 c0`, because `90` would not clear the upper
  half of `rax`;
- `90` for `xchg %rax, %rax`, and `66 90` for `xchg %ax, %ax`.

For a memory operand the encoder always emits `86`/`87 /r` (with `67` at address size 32), never a
`lock` prefix. `enc_xchg_rr` (`KR/Sim/Forms/Xchg/Enc.lean`) splits the register bytes into these
four shapes, and `instrSim_xchgRR` proves each shape, so every hint is covered: the default,
`swap`, `noAcc`, and both. `enc_xchg_mA` (`MRAny.lean`) gives the memory bytes for any operand and
address size.

**The model.** `x86_xchg` (vendor `Out/Exchange.lean`) behaves as follows
(`KR/Model/Forms/Xchg/Exec.lean`, `Exec32.lean`):
- for `90` without REX.B it only advances `rip` (`xchg_nop_run`);
- otherwise it reads the `r/m` operand (or the accumulator), then the `reg` operand (or `r` with
  REX.B). It writes `r/m` first and `reg` second (`xchg_rr_run`, `xchg_acc_run`);
- for memory, it stores at the address it loaded from, then writes the loaded value to the
  register (`xchg_mem_run`; `xchg_mem_run67` at address size 32, where the handler's `p4?` is
  `true`: that changes only the effective address, and the segment register is the same,
  `select_segment_register_pf67`).

The dispatcher's only `xchg`-specific fault is `#UD` for a `lock` prefix (`dispatch_xchg`,
`dispatch_xchg_acc` take `_get_prefixes_lck pf = 0`, which the decode lemmas supply). The handler
asks for an alignment check, but alignment checking is off in user mode
(`alignment_checking_enabled_p_run`). So LOCK, the model's path and alignment add no hypothesis.

**Kraken.** `.xchg dst src` reads `dst` (`a`) and `src` (`b`), writes `b` to `dst`, then writes
`a` to `src` (`KR/Sim/Forms/Xchg/Kraken.lean`):
- registers: `xregs m d s = (m.set d (m.get s)).set s (m.get d)` (`xchg_rr_instrEffect`);
- memory: Kraken computes the address once, before either write, loads there, stores `src` at
  the same address, and then writes the loaded value (`xchg_mr_all`; `xchg_mA_all` at
  `krAddrAny`, `xchg_mA32_all` at `krAddrAny32`, the 32-bit sum zero-extended).

**Write order.** Kraken writes `d` first and `s` second. The model writes the `r/m` field first.
The two orders differ when the model writes `s` first: under `swap`, and in the `90+r` form when
`s` is the accumulator. `xregs_comm` shows that both orders give the same registers:
- writes to different base registers commute (`set_set_comm`);
- at W16-W64, two registers with the same base are equal (`d = s`), so both writes store the same
  value;
- at W8, a low byte and a high byte of one register (`al`/`ah` and so on) are disjoint bits
  (`set_low_high_comm`, from `mergeHigh8_mergeLow8`).

The `nop` encodings need `xregs_self`: `xchg r, r` at W16 and W64 leaves every register as it
was. `xchg %eax, %eax` is not a `nop`: both sides zero-extend (`87 c0`, `XchgRR` W32).

**Aliasing.** In `xchg [m], r`, `r` may be the base or the index of `[m]`. Both sides compute
the address once, from the registers before the instruction (at address size 32, the 32-bit sum
of their low halves). The model writes `r` last, after the store; Kraken's store uses the address
it computed from the old registers. So the load and the store hit the same bytes on both sides.
The step lemma for "store, then one GPR, then `rip`" is `sim_storeN_gpr_rip`
(`KR/Sim/Forms/Xchg/MR.lean`). A rip-relative address is relative to the end of the instruction on
both sides (`mem_decode_any` takes the effective address at `k = 0`: no bytes follow the
displacement).

**Proofs and reused libraries.**
- `instrSim_xchgRR` (`RR.lean`), `instrSim_xchgMR` (`MR.lean`), `instrSim_xchgMRAny`
  (`MRAny.lean`), `instrSim_xchgMR32Any` (`MR32.lean`); none has a hypothesis beyond
  `InstrSimFor Enc.enc`.
- S4: `mem_decode`, `enc_ashape_ix`, `ncorr_enc_all`, `loadW_all`/`storeW_all`, `kA`, `nxt`,
  `rbAcc_wsz`, `MemAgree.loadN`. S7: `enc_gshape`/`enc_gshape32`, `operand_any`/`operand_any32`,
  `gshape_split`, `decode_one`/`decode_one32`, from which `mem_decode_any`/`mem_decode_any32`.
- E8: `NCorr` and `rr_decode`. The new `rr_decode_all` is `rr_decode` at every width, with REX.W
  exactly at W64.
- S1: `pre_scan` and `fde_pre_plain_run`, for the no-ModRM `90+r` decode (`acc_decode_x`).
- `sim_gpr2_rip` (pop) and `sim_rip` (cmov) for the register ends.

**Set, classifier, guard.**
- `S_xchg` is appended to `S_A`, and `instrSim_xchg` to `instrSim_A`. These are the only edits to
  `Ext/Set.lean` and `HeadlineExt.lean`, so the set only grows.
- `xchgB` (`Sim/Forms/Xchg/Classify.lean`, imports only Kraken) mirrors `S_xchg`: `xchg` with two
  registers, with any memory operand at address size 64, or at address size 32 with a base
  register or none. `xchgB_sound` proves it sound. `xchg_le_ext` is proved by `ext_embed`, so it
  does not depend on where the disjunct sits.
- `Ext/Xchg.lean` checks the classifier on `xchgProg` (15 instructions: every cell and every
  register encoding) and `xchgAnyProg` (8 instructions: rip-relative, absolute, index-only with
  scale 1 and 8 at address size 64; base, base+index, absolute and index-only at address size 32;
  the register as the index in three of them). `xchgB_rejects` lists the neighbours that stay out:
  a `rip` base at address size 32, `xchg` with a memory operand at address size 16 (with base and
  without), and `mov`.
- `upstreamOpB` (`Ext/UpstreamOps/Guard.lean`) is `false` on four `xchg` patterns: two registers
  at any address size; memory at address size 64; memory at address size 32 with no base; with a
  base register. `xchg_not_upstreamOp` (`Ext/UpstreamOps/A.lean`, appended with its name in the
  `upstream_cases` list) is a four-line proof by cases instead of `upstream_guard`, whose case
  splitting does not reach the `Option.map` base of `XchgMR32Any`.
- The guard conjunct `∀ d x, ¬ S_extX (.regular aw w (.xchg d x))` of `not_extX_upstream_ops`
  became false. Its replacement is the exact complement of what is proved:
  `∀ m x, (aw = .W8 ∨ aw = .W16 ∨ aw = .W32 ∧ m.base = some .rip) → ¬ S_extX (.regular aw w
  (.xchg (.mem m) x))`. No other existing statement changed.

**Witnesses.** Both programs are laid out at 0x401000, and the encoder's bytes
(`xchgImage_check`, `xchgAnyImage_check`, kernel) are byte-identical to GNU `as` on the listings
in the files' headers (`as --64 xchg.s -o xchg.o && objdump -d -M intel xchg.o`); the bytes
disassemble back to the same instructions. `headline_ext` is applied to four concrete one-step
Kraken runs:
- `headline_ext_xchgHigh_witness` (`Ext/XchgWitness.lean`): `xchg ah, al` with rax = 0x…3412
  gives rax = 0x…1234;
- `headline_ext_xchgMem_witness`: `xchg [rbx], ebx` with rbx = 0x600000 and `01 02 03 04` at
  0x600000 stores `00 00 60 00` there and gives rbx = 0x04030201;
- `headline_ext_xchgRip_witness` (`Ext/XchgAnyWitness.lean`): `xchg [rip + 0x1feff9], rax` at
  0x401000 (the address is 0x401007 + 0x1feff9 = 0x600000) stores `11 × 8` and loads
  0x0807060504030201 into rax;
- `headline_ext_xchgA32_witness`: `xchg [ebp*1 + 0x600010], rbp` at address size 32 with rbp =
  0xfffffffffffffff0: the register is the index, and the 32-bit sum 0xfffffff0 + 0x600010 wraps
  to 0x600000. It stores `f0 ff × 7` there and loads 0x0807060504030201 into rbp.

All four, the image checks and `progIn_ext_of_xchg` are in `test/headline/Axioms.lean`, the
witnesses with a concrete `SailChoice` instance.

**Hardware.** `test/hw/t1/`: `gen.py` writes `cases.tsv`; `run.sh WORKDIR [SHARDS] > run.out`
also writes `cmp.jsonl.gz` and `mutate.out`; `summary.py` tabulates the results. 1,877 vectors,
all agree (CPU = Kraken = the model): `run.out`, "vectors: 1877 of 1877 cases",
`{"agree": 1877}`. By family:
- `rr8` 338: every ordered pair of `al cl dl bl ah ch dh bh bpl sil dil r8b r9b r12b r15b`
  except a high byte against a register that needs REX (no encoding); default and `swap`;
- `rr16`/`rr32`/`rr64` 383 each: the 15 × 15 ordered pairs without `rsp` (default hint),
  `swap` for every accumulator pair and the pairs of 10 other registers, `noAcc` for every
  accumulator pair. This covers `90+r`, `66 90`, `90` and `87 c0`;
- `both16`/`both32`/`both64` 29 each: `swap` and `noAcc` together on every pair with the
  accumulator;
- `rrsp*` 72: `rsp` (`spl` at W8) against `rax`, `rcx` and `r9` at each width, both orders,
  all three hints;
- `mem*` 100: four memory shapes at each width, both operand orders;
- `alias*` 18: the register is the base or the index, including `xchg %rsp, (%rsp)`,
  `xchg %ah, 8(%rax)`, `xchg %rcx, 0x10(%rdx,%rcx,1)`;
- `mode*` 32: rip-relative, absolute, index-only and address-size-32 operands;
- `malias*` 24: those operands with the register the base or the index (`xchg %rcx,
  0x10(,%rcx,1)`, `xchg %r13, -0x8(,%r13,8)`, `xchg %rdi, (%edi)` with the upper half of rdi set,
  `xchg %r8, -0x4(%esi,%r8d,4)`, `xchg %rsi, -0x4(%esi,%r8d,4)`, `xchg %rbp, 0x600010(,%ebp,1)`,
  each at W8-W64);
- `flags` 57: one vector per encoding shape (`86`/`87 /r`, `swap`, both hints, `90+r`, `90`,
  `66 90`, `87 c0`, memory, rip-relative, address size 32) started with CF ZF SF OF = 1111, 1010
  and 0101. Every other family starts with these four clear, so this family is what shows that
  `xchg` keeps set flags.

Order: the `rr*`, `rrsp*`, `mem*`, `alias*` and `mode*` families (1,709 vectors) ran on the CPU
before the proofs. `malias*` (24) ran after the pass-2 proofs, and `flags` and `both*` (144) were
added in the review close-out; all agree.

Self-test (`mutate.out`, `hw.py compare --mutate`): a stored byte flipped in the model's result is
caught in 192 of 192 vectors with a store; bit 8 of a register the model wrote is flipped and
caught in 1,777 of 1,777 vectors (in the other 100 the exchange changes no register: a W8, W16 or
W64 register with itself, or a low and a high byte that hold the same value); a flag flipped is
caught in 1,877 of 1,877. `hw.py` gained the `reg` mutation for this.

**Defects.** None. The hardware, the model and Kraken agree on every vector, including the
aliasing, high-byte and set-flag cases. No issue was opened (I-80 and up are unused).

**CPU features.** None new. `xchg` is base x86-64.

**G-enc.** The encoder did not change, so G-enc gains no rows. S1 already has `xchg` rows in
`test/genc/s1/Rows.lean`, default hint. The witness programs are checked against GNU `as` as above.

**Files.**
- `KR/Model/Forms/Xchg/{Exec,Exec32}.lean`;
- `KR/Sim/Forms/Xchg/{Kraken,Enc,RR,MR,MRAny,MR32,Classify,Sound}.lean` and
  `KR/Sim/Forms/Xchg.lean`;
- `KR/Ext/Xchg.lean`, `KR/Ext/XchgWitness.lean`, `KR/Ext/XchgAnyWitness.lean`;
- appends to `KR/Ext/Set.lean`, `KR/HeadlineExt.lean`, `KR/Ext/UpstreamOps/A.lean`,
  `test/headline/Axioms.lean` and the root `KrakenRefinement.lean`;
- edits to `upstreamOpB` (`KR/Ext/UpstreamOps/Guard.lean`), `not_extX_upstream_ops`
  (`KR/Ext/UpstreamOps.lean`) and docstrings of the guard files, as described above;
- `test/hw/t1/`, and the `reg` mutation in `test/hw/hw.py`.

Each new file elaborates in under 3 s on its own (`lake env lean`). `Ext/UpstreamOps/A.lean`, the
whole group-A guard, takes 7.2 s with `lake env lean` and 8.1 s in `lake build` (close-out
measurement, shared host).

**History.** Pass 1 proved `XchgRR` and `XchgMR` (the base-register variant at address size 64),
with the guard conjunct `∀ m x, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) → …` and two `upstreamOpB`
patterns; it rejected the rip-relative, absolute and address-size-32 operands. Pass 2 appended
`XchgMRAny` and `XchgMR32Any` to `S_xchg` (T1's own file; no shared set file changed), narrowed
the conjunct again to the one above (a scratch proof outside the repository, `old_xchg_guard_false`,
derives `False` from pass 1's conjunct with a rip-relative `xchg`) and restated `xchgB_rejects`.
The review close-out added the `flags` and `both*` vectors and the flag self-test.

**Not done.** Nothing of T1's list. Eip-relative operands have no Kraken encoding (S7).
Paths: `KR/` = `KrakenRefinement/`, `Sem` = `.lake/packages/Kraken/Kraken/X64/Semantics.lean`,
`Out/` = `vendor/x86isa/Out/`. Forms are counted as `doc/design/EXTEND-ABC.md` §1.7 counts them:
a cell is operation × width × operand kind at address size 64; the addressing mode is a separate
axis.

## Stage T2 as landed

**What is proved.** Batch `S_vexA` (`KR/Sim/Forms/VexA.lean`), appended to `S_C`
(`KR/Ext/SetX.lean`) with its arm in `instrSim_C` (`KR/HeadlineExtX.lean`), so in
`headline_extX : RefinementFor Enc.encX S_extX`. 18 new cells:

* `vmovaps`/`vmovdqa`, the AVX aligned moves that only upstream Kraken has (EXTEND-ABC §1.6),
  10 cells (`KR/Sim/Forms/VexA/Move.lean`): xmm and ymm register-register at every address size
  (`VexMovARR`; both the load opcode `28`/`6F` and the store opcode `29`/`7F` encodings, VEX2 and
  VEX3), xmm and ymm loads (`VexMovALoadAny`) and xmm stores (`VexMovAStoreAny`) with any
  address-size-64 operand: base (+ index) + displacement, rip-relative, absolute, index only.
  The ymm stores stay out (I-7: the model stores 16 bytes and zeroes the next 16, as for
  `vmovups`/`vmovdqu`).
* `shlx`/`sarx`/`shrx`/`rorx` with a memory source at 64 and 32 bits, 8 cells
  (`KR/Sim/Forms/VexA/Bmi2Mem.lean`, `Bmi2MAny`), every address-size-64 operand.

Count: `grep -c '=> true' KrakenRefinement/Sim/Forms/VexA.lean` prints 18, one classifier arm per
cell (4 register-register, 4 load, 2 store, 6 `shxOp`, 2 `rorx`). Each of the 14 memory cells is
proved at all four address-size-64 modes, so T2 adds no separate mode variants.

**Alignment.** Kraken's `vmovaps`/`vmovdqa` pass `checkAlign := true` to `loadAvx`/`storeAvx`
(`Sem`, `.vmovaps`/`.vmovdqa`), which return `.gp_unaligned` (no step under `Effects.All`) when
the address is not a multiple of 16 (xmm) or 32 (ymm). The model's
`x86_vmovaps_vmovapd_vmovdqa_vex_a/_b` (`Out/MoveVex.lean`) differ from the `vmovups` handlers
only in `inst_ac? := true`, which checks nothing at `rflags.AC = 0` (`UserMode64`): the model
completes a misaligned access (I-9, recorded in round 1 for `movaps`/`movdqa`). Kraken refusing
a step the model takes is allowed by `RefinementFor` (it constrains only the steps Kraken takes),
so nothing is excluded. The load simulations keep the alignment fact Kraken's step implies
(`loadAvx_all`, `loadAvx_all256C`) but do not need it. No Kraken bug: the CPU raises #GP on every
misaligned case and Kraken refuses each of them (below).

**Model side.** `KR/Model/Forms/Vex/MoveA.lean`: `dispatch_vmova` (opcodes `28`/`29` at pp 0,
`6F`/`7F` at pp 1 reach `chk_exc_fn ":LEGACY" ":TYPE-1"` and the aligned handlers) and the
`vmova_*_run` lemmas, copies of E15's `vmov_*_run` with the handler renamed
(`operand_zmm_mem_run_ac`: the operand read for either `inst_ac?`).
`KR/Model/Forms/Vex/ShxMem.lean`:
`shx64_exec_run`/`shx32_exec_run` and `rorx64_exec_run`/`rorx32_exec_run` with a memory operand
(`OperandRead`, and `OperandRead1` for `rorx`, whose effective address is computed at immediate
length `1#3`), and `vex3_decode_sib_run3` (map `0F3A` with a SIB byte; S1 had only the register
case). `KR/Sim/Forms/VexA/EncT.lean`: `enc_vexMemAnyT`, S7's `enc_vexMemAny` with a tail after
the operand (the `rorx` immediate). `rorxMem_frontAny` is the map-`0F3A` fetch/decode/dispatch
with any memory operand; the immediate byte is read after the displacement.

**Guard.** The guard match (`upstreamOpB` then; `upstreamOpM` since pass 2,
`KR/Ext/UpstreamOps/Guard.lean`) is narrowed by the 18 cells;
`vexA_not_upstreamOp` (`KR/Ext/UpstreamOps/BC.lean`) is appended to `C_not_upstreamOp`. The
guard statement `not_extX_upstream_ops` had six conjuncts that became false; they are replaced by
the narrower true ones (stated and proved as `not_extX_bmi2_mem_aw` and `not_extX_vmova_out`, in
`KR/Ext/UpstreamOps.lean`). As of pass 1 (the pass-2 Guard paragraph below gives the statement
as landed): `∀ d m c, ¬ S_extX (.regular aw w (.shlx d (.mem m) c))` (and `shrx`, `sarx`, `rorx`)
gained the hypothesis `aw ≠ .W64`; `∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))` (and
`vmovdqa`) became the ymm stores at every address size plus the memory forms (either direction)
at `aw' ≠ .W64`. The 8- and 16-bit BMI2 conjuncts are unchanged. `addrAnyX_le_extX`
(`KR/Ext/AddrAnyX.lean`) needed `true_or` now that `S_addrAnyX` is no longer the last disjunct of
`S_C`; its statement is unchanged.

**Witness** (`KR/Ext/VexAWitness.lean`). `vexAProg` has one instruction of each of the 18 cells
(memory operands cycling through rip-relative, absolute, index only with r12 and base + index);
`vexAProg_classified` and `vexAB_rejects` (ymm stores, address size 32, `sarx` at 16 bits) are
checked by kernel evaluation. `headline_extX_vexA_witness` applies `headline_extX` to a four-
directive program at 0x401000 (bytes from `Enc.encX`, `tvaImage_checkX`):
`shlx r8, [rip + 0x1feff7], rdx`, `rorx r10d, [rcx*4 + 8], 37`, `vmovaps xmm2, [0x600000]`,
`vmovdqa xmm3, xmm2`, from rdx = 68, rcx = 0x180000 and the 16 bytes `msBytes` at 0x600000. Its
conclusion includes r8 = 0x8078685F40302810, r10 = 0x48605C50 and the low 128 bits of xmm3
(`aaxXmm2`), values computed independently in Python.

**Hardware** (`test/hw/t2/vec/`, written before the proofs). `run.sh WORKDIR > run.out`:
`EmitT2.lean` emits each case with Kraken's result (`Instr.interp`) and the model's (`runModel`);
`sse_any_hw.c` (S7's runner, unchanged) runs the bytes on this machine's CPU; `check_t2.py`
compares the three with an independent Python restatement of every case and has a `--mutate`
self-test. 640 cases: 80 register-register (2 mnemonics × xmm/ymm × 5 register pairs × the
load and store opcode × VEX2/VEX3), 224 `vmovaps`/`vmovdqa` memory cases (xmm/ymm load and store
of each mnemonic) and 336 BMI2 memory cases (`shlx`/`shrx`/`sarx` at 64 and 32 bits, `rorx` at 64
and 32 bits with three immediates each), each memory case at 7 operands (S7's rip-relative,
absolute, `rcx*8`, `r9*1`, `r12*2`, plus `[rsi]` and `[r13 + rcx*8 - 16]`) and buffer offsets
0, 4, 16, 32. Count: `grep -vc '^#' test/hw/t2/vec/run.out` prints 640. Result (the last lines of
`run.out`): `{'agree': 528, 'gp-I9': 84, 'I-7': 28, 'FAIL': 0}`; the self-test makes 556 fail.
`gp-I9` (84): a misaligned aligned move; the CPU raises #GP (SIGSEGV, si_code 128), Kraken
returns `gp_unaligned`, the model completes (I-9). `I-7` (28): an aligned ymm store; CPU and
Kraken agree, the model writes 16 bytes and zeroes (excluded). Every BMI2 memory case agrees.
The CPU-feature assumption is unchanged (§3.8 of `doc/DESIGN.md`: BMI1, LZCNT, POPCNT, BMI2;
`vmovaps`/`vmovdqa` are AVX, which every VEX form of `S_C` already needs).

### Item 3 (pass 2): the `Enc.encX` memory forms at address size 32

**What is proved.** Batch `S_addrAny32X` (`KR/Sim/Forms/AddrAny32X.lean`), appended to `S_C` after
`S_vexA` with its arm in `instrSim_C`: 34 address-size-32 variants (`Instr.avx .W32 …`,
`Instr.regular .W32 …`; the encoder's `67` prefix first), each with a base register or none, any
index, any displacement (there is no rip-relative operand at address size 32: the encoder
refuses it, and the predicates state the base as `Option.map RegOrRip.reg bo`):
* of S7's 20 cells of `S_addrAnyX`: `movups`/`movaps`/`movdqu`/`movdqa` loads and stores
  (`SseMovLoadA32`, `SseMovStoreA32`), `paddd`, `pshufd` (`SseArithMA32`), `vmovups`/`vmovdqu` xmm
  and ymm loads and xmm stores (`VexMovLoad32`, `VexMovStore32`), `vpaddd` xmm/ymm
  (`VpadddMXA32`, `VpadddMYA32`), `mulx` r64/r32 (`MulxM64A32`, `MulxM32A32`);
* of this stage's 14 memory cells: `vmovaps`/`vmovdqa` xmm and ymm loads and xmm stores
  (`VexMovALoad32`, `VexMovAStore32`), `shlx`/`sarx`/`shrx`/`rorx` at 64 and 32 bits
  (`Bmi2MA32`).

These are address-size variants of existing cells, not new cells (§1.7 counting): stage T2's new
cells are the 18 of `S_vexA`.

Count: `grep -c '=> true' KrakenRefinement/Sim/Forms/AddrAny32X.lean` prints 68, two classifier
arms per variant (no base; a base register). Each row theorem (`instrSim_*A32Any`, `…X32`) is
stated over every `mA : AddrExpr`; the batch predicates are their restriction to a non-rip base by
`instrSim_mono` (the encoder lemma supplies `mA.base ≠ some .rip` inside the proof).

**Encoder side** (`KR/Sim/Lib/AddrAny32X.lean`). `memMod32_ff`: `Enc.memMod .W32` emits
`addrPre = [0x67]`, no forced REX, and the S7 shape `GShape` with the displacement literal
`dispA32 A v` (S7 pass 4's `enc_ashape_ix32` for `Enc.withModRM`'s head); `enc_sseMemAny32` and
`enc_vexMemAny32` (with a tail, for `pshufd`'s and `rorx`'s immediate) give
`GShape L ad ([0x67] ++ …)` and `A.base ≠ some .rip`.

**Model side.** The handlers read their operand at `p4 = (adr == 67)`; everything else is the
address-size-64 proof. `test/hw/t2/tools/twin67.py` generates the `67` twins of the
address-size-64 lemmas (`hadr : _get_prefixes_adr pf = 0x67#8`, the effective address at
`p4 = true`, `select_segment_register_pf67`): `KR/Model/Lib/Vec67Vex.lean` (VEX decode of maps
0F/0F38/0F3A with and without SIB, `vmov*`/`vmova*` load and store, `vpaddd`, `mulx`,
`shx`/`rorx`) and `KR/Model/Lib/Sse67.lean` (legacy SSE load/store, `paddd`, `pshufd`, and the
prefix vector `pfAF3` of `67 F3` with its scans `pre67_F3_run`, `pre67_F3_rex_run`; S4 had `67`,
`67 REX`, `67 66`, `67 66 REX`). Decode: `decode_vex_m67` (`KR/Sim/Lib/Vec67Decode.lean`, maps
1/2 after `67`), `decode_sse_m67` (`KR/Sim/Lib/Sse67Decode.lean`) and, for `rorx` (map 0F3A,
always `C4`), `rorxMem_front32` (`KR/Sim/Forms/AddrAny32X/Bmi2.lean`). The effective address is
`operand_any32` (S7 pass 4), `krAddrAny32` on Kraken's side. With no rip-relative operand the
immediate's length does not move the address (`effective_addr_nib`, used for `pshufd` and
`rorx`). `test/hw/t2/tools/conv32.py` drafts each form file from its S7/T2 address-size-64 file;
the drafts were finished by hand.

**Guard.** `S_addrAny32X` admits upstream operations (`vmovaps`/`vmovdqa`, BMI2), so
`upstreamOpB` (`KR/Ext/UpstreamOps/Guard.lean`) became `!a32ProvedB i && upstreamOpM i`:
`upstreamOpM` is the previous match unchanged, `a32ProvedB` matches the 14 cells × 2 base kinds
(added as arms of the one match, they pushed the `simp [upstreamOpB]` proofs of
`not_extX_upstream_ops` over the heartbeat limit). Eight conjuncts of `not_extX_upstream_ops`
said "at `aw ≠ .W64`" and became false at address size 32: four BMI2 and four
`vmovaps`/`vmovdqa` memory forms, the same eight in its parts `not_extX_bmi2_mem_aw` and
`not_extX_vmova_out`. Each gained the hypothesis `aw ≠ .W32 ∨ m.base = some .rip`, so the
address-size-16 forms and the rip-relative operand at address size 32 stay excluded. Every other
pre-existing conjunct is byte-identical. Four more conjuncts name exclusions the base statement's
`∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))` had and pass 1's replacement no longer named: the
W512 forms (`∀ d s : AvxRegOrMem .W512`) and the memory-to-memory forms (`∀ m m'`, any address
size), for both mnemonics. `not_extX_vmova_out` thus has ten conjuncts, meant to cover every
`vmovaps`/`vmovdqa` form on which `upstreamOpB` is true; no lemma checks that coverage.
`C_not_upstreamOp` gained `addrAny32X_not_upstreamOp`, which combines one lemma per form group
(`a32_*_not_upstreamOp`, `KR/Ext/UpstreamOps/BC.lean`; the BMI2 one by
`rintro … <;> cases bo <;> rfl`, as `upstream_guard` would split every register).
`vexA_le_extX` now uses `true_or` and `or_true` (its statement is unchanged).

**Witness** (`KR/Ext/AddrAny32XWitness.lean`). `a32xProg` (all 34 variants, `a32xProg_classified`)
and `addrAny32XB_rejects` (rip-relative at address size 32, ymm stores, address size 16, `mulx`
at 16 bits), by kernel evaluation. `headline_extX_a32x_witness` applies `headline_extX` to
`shlx r8, [ecx*4], rdx`; `rorx r10d, [esi + 8], 37`; `vmovaps xmm2, [0x600000]`;
`movdqu xmm3, [esi]` (bytes from `Enc.encX`, `tvbImage_checkX`; `objdump` decodes them to these
four), from rcx = 0xFFFFFFFF00180000, rsi = 0x5A5A5A5A00600000 (garbage in the upper halves),
rdx = 68: r8 = 0x8078685F40302810, r10 = 0x48605C50, xmm2 and xmm3 low 128 bits `aaxXmm2`.

**Hardware** (`test/hw/t2/a32/`, before the proofs). `run.sh WORKDIR > run.out`: `EmitA32.lean`
(Kraken's and the model's results), `a32_hw.c` (S7's runner with the address registers carrying
garbage in their upper halves), `check_a32.py` (independent restatement). 40 form rows × 5
operands (`[esi]`, `[r13d + ecx*8 - 16]`, `[disp32]`, `[r9d + b + 0x100]` wrapping past 2^32,
`[r12d*2 + 0x40 - b]`) × offsets 0, 4, 16, 32: `grep -vc '^#' test/hw/t2/a32/run.out` prints 800.
Result: `{'agree': 690, 'gp-I9': 90, 'I-7': 20, 'FAIL': 0}`; the self-test makes 710 fail.
`gp-I9`: misaligned `movaps`/`movdqa`/`paddd`/`pshufd`/`vmovaps`/`vmovdqa` (CPU #GP, Kraken
refuses, the model completes, I-9; the VEX aligned moves are a second handler family with this
behaviour, recorded under I-9); `I-7`: the `vmovaps`/`vmovdqa` ymm stores (excluded; the
`vmovups`/`vmovdqu` ymm stores, also excluded, have no address-size-32 vector). Neither run
compares `rflags`: the runners report zmm0-15, the buffer and eight general registers, so that
the BMI2 memory forms leave the flags unchanged is proved against the model but not observed on
the CPU.

**Not done.**
* `vmovaps`/`vmovdqa` (and `vmovups`/`vmovdqu`) ymm stores: excluded (I-7) at every address size.
* Address size 16 and the 8/16-bit BMI2 forms: no encoding in `Enc.encX`; guarded.
* No new issue: neither hardware run found a Kraken or model defect beyond I-7 and I-9.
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
