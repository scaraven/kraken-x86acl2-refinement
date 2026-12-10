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
(`operand_zmm_mem_run_ac`: the operand read for either `inst_ac?`). `KR/Model/Forms/Vex/ShxMem.lean`:
`shx64_exec_run`/`shx32_exec_run` and `rorx64_exec_run`/`rorx32_exec_run` with a memory operand
(`OperandRead`, and `OperandRead1` for `rorx`, whose effective address is computed at immediate
length `1#3`), and `vex3_decode_sib_run3` (map `0F3A` with a SIB byte; S1 had only the register
case). `KR/Sim/Forms/VexA/EncT.lean`: `enc_vexMemAnyT`, S7's `enc_vexMemAny` with a tail after
the operand (the `rorx` immediate). `rorxMem_frontAny` is the map-`0F3A` fetch/decode/dispatch
with any memory operand; the immediate byte is read after the displacement.

**Guard.** `upstreamOpB` (`KR/Ext/UpstreamOps/Guard.lean`) is narrowed by the 18 cells;
`vexA_not_upstreamOp` (`KR/Ext/UpstreamOps/BC.lean`) is appended to `C_not_upstreamOp`. The
guard statement `not_extX_upstream_ops` had six conjuncts that became false; they are replaced by
the narrower true ones (stated and proved as `not_extX_bmi2_mem_aw` and `not_extX_vmova_out`, in
`KR/Ext/UpstreamOps.lean`):
`∀ d m c, ¬ S_extX (.regular aw w (.shlx d (.mem m) c))` (and `shrx`, `sarx`, `rorx`) gained the
hypothesis `aw ≠ .W64`; `∀ d s, ¬ S_extX (.avx aw' v (.vmovaps d s))` (and `vmovdqa`) became the
ymm stores at every address size plus the memory forms (either direction) at `aw' ≠ .W64`. The
8- and 16-bit BMI2 conjuncts are unchanged. `addrAnyX_le_extX` (`KR/Ext/AddrAnyX.lean`) needed
`true_or` now that `S_addrAnyX` is no longer the last disjunct of `S_C`; its statement is
unchanged.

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

**Not done.**
* Item 3 of the stage, the 20 `Enc.encX` memory cells of `S_addrAnyX` at address size 32 (and
  the new memory forms of this stage at address size 32). Under `Enc.encX` this needs an
  address-size-32 twin of `enc_vexMemAny`/`enc_sseMemAny` (the `67` prefix before the VEX or
  legacy prefix), the decode lemmas with `_get_prefixes_adr pf ≠ 0` for maps 1-3, and the
  address-size-32 effective address for the vector handlers (S4's scalar `Addr32` library does
  this for `Enc.enc` only). Not started; estimate one stage of the size of S7 pass 4.
* `vmovaps`/`vmovdqa` ymm stores: excluded (I-7), as for `vmovups`/`vmovdqu`.
* No new issue: the hardware run found no Kraken or model defect beyond I-7 and I-9.
