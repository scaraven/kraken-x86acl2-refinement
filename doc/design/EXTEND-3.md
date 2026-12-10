# Extension round 3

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
