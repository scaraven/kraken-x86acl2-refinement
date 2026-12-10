# Extension round 3: stages as landed

## Stage U2 as landed (hand-written SDM semantics)

**Why.** The x86isa model has no semantics for operations Kraken uses in the SHA-256 code paths
and in the AVX-512 code: legacy `pshufb`, `palignr`, `pblendw` and the SHA instructions (the
model's two-byte decoder sends `0F 38`/`0F 3A` to `unimplemented_three_byte_opcode_decode_and_execute`,
a `x86_model_error`), VEX `vmovd`/`vmovq` and `vpsrld` by an immediate (`vex_0f_execute` ends in
"Opcode Unimplemented in x86isa!"), and every EVEX instruction. On these the model's step fails,
so no refinement statement about them can be proved against the model alone. Stage U2 writes
their semantics by hand from the Intel SDM, compares it four ways, and adds a step that uses it
where the model fails. The vendored model is not edited.

### What landed

| file | content |
|---|---|
| `KR/Manual/Sdm.lean` | The data part of each instruction's SDM Operation section, transcribed statement by statement, each with its pseudocode quoted. SDM text: felixcloutier.com, the December 2023 SDM; the SHA functions Σ0, Σ1, σ0, σ1, Ch, Maj from FIPS 180-4 §4.1.2. |
| `KR/Manual/Decode.lean` | `decodeM`: the intercepted byte patterns (below), to `MDec` (operation, encoding, `KL`, `reg`, `rm`, `vvvv`, `imm8`, length). |
| `KR/Manual/Exec.lean` | `execM pc d : SailM Unit`: the faults, the data operation on `zmms` (legacy: bits 511:128 kept; VEX/EVEX: bits above the operation width cleared) or the general register (`rgfi`/`write_rgfi`; a 32-bit destination zero-extended), then `rip := pc + length`. The move pseudocode is quoted here. |
| `KR/Manual/Step.lean` | `interceptM`, `manualStep`, `xstepM σ := match xstep σ with some σ' => some σ' | none => manualStep σ`, `runNM`; `xstepM_of_not_intercepted`, `xstepM_of_xstep`, `runNM_of_runN`. |
| `KR/Manual/Statement.lean` | `StepSimForM`, `RefinementForM`, `InstrSimForM` (the existing statements with `runN` replaced by `runNM`), `refinementForM_of_refinementFor`, `instrSimM_of_instrSim`, the reduction `refinementM_of_stepSimM`, `stepSimM_of_instrSimM`, `instrSimM_or`, `instrSimM_mono`, `refinementForM_mono`. |
| `KR/Manual/Agree.lean` | Kraken's data operations equal the transcription for every input (table below). |
| `KR/HeadlineExtM.lean` | `headline_extX_M : RefinementForM Enc.encX S_extX` (from `headline_extX`); `headline_extM : RefinementForM Enc.encX S_extM` (pass 2, below) and `headline_extX_M_of_extM`. |
| `KR/Manual/SetD.lean` | `S_D` (the batches proved over `xstepM`, append-only), `S_extM := S_extX ∨ S_D`, `instrSimM_D`, the classifier `dB` (`dB_sound`), `D_not_extX` (no `S_D` instruction is in `S_extX`). |
| `KR/Manual/Sim/*.lean` | The per-form simulations over `xstepM` (pass 2): `Common.lean` (model failure, `interceptM`, `execM` under `UserMode64`, `sim_zmm_ripM`), `VexDecode.lean` (`decodeM` on the encoder's VEX bytes), `Zmm.lean`, `VexDispatch.lean`, `Vpsrld.lean`, `Vmovq.lean`, `VmovGpr.lean`; (pass 3) `LegacyDispatch.lean`, `Legacy.lean` (the six legacy cells), `EvexDispatch.lean` (the model fails on every EVEX instruction), `EvexDecode.lean`, `Evex.lean` (the 13 EVEX cells). |
| `KR/Manual/Witness.lean`, `WitnessLegacy.lean`, `WitnessEvex.lean` | `headline_extM_d_witness`, `headline_extM_l_witness`, `headline_extM_e_witness`: laid-out programs through the 7 VEX, 6 legacy and 13 EVEX cells, carried to `runNM` by `headline_extM`. |
| `KR/Ext/UpstreamOps/U2.lean` | `not_extX_u2_ops`: no instruction of `S_extX` has one of the 14 operations, so the new encoder arms change no program `headline_extX` covers. |
| `KR/Encoder/Vex.lean` | `u2Forms`: encoder arms for the 26 register forms; the `avxForms` arm that returned `none` for them now calls it (`subps`/`addps` stay `none`). |

**Design choice.** `xstepM` runs the model first and uses the manual semantics only where the model
fails on an intercepted pattern (rejected alternative: intercept first, which would let a manual
handler override a model step and change the meaning of existing statements). Hence a successful
model run is an `xstepM` run (`runNM_of_runN`), and `RefinementFor E S → RefinementForM E S` for
every encoder and set. Every existing statement is unchanged: the only pre-existing Lean files changed are the root
`KrakenRefinement.lean` (imports) and `KrakenRefinement/Encoder/Vex.lean` (the `avxForms` arm), and
`git diff 5267184 -- KrakenRefinement.lean KrakenRefinement | grep '^-' | grep -v '^---'` prints
only the three lines of the old `avxForms` `none` arm.

### The intercepted patterns (register operands only, ModRM.mod = 11)

| encoding | bytes | operation (`MOp`) | forms |
|---|---|---|---|
| legacy | `66 [REX 40-47] 0F 38 00 /r` | `pshufb` | xmm, xmm |
| legacy | `66 [REX] 0F 3A 0F /r ib` | `palignr` | xmm, xmm, imm8 |
| legacy | `66 [REX] 0F 3A 0E /r ib` | `pblendw` | xmm, xmm, imm8 |
| legacy | `[REX] 0F 38 CB /r` | `sha256rnds2` (implicit xmm0) | xmm, xmm |
| legacy | `[REX] 0F 38 CC /r`, `CD /r` | `sha256msg1`, `sha256msg2` | xmm, xmm |
| VEX | `VEX.128.66.0F.W0/W1 6E /r`, vvvv = 1111 | `vmovd`/`vmovq` xmm ← r32/r64 | 2 |
| VEX | `VEX.128.66.0F.W0/W1 7E /r`, vvvv = 1111 | `vmovd`/`vmovq` r32/r64 ← xmm | 2 |
| VEX | `VEX.128.F3.0F.W0 7E /r` and `VEX.128.66.0F.W0 D6 /r`, vvvv = 1111 | `vmovq` xmm ← xmm | 1 |
| VEX | `VEX.128/256.66.0F.W0 72 /2 ib` | `vpsrld` xmm/ymm by imm8 (destination in vvvv) | 2 |
| EVEX | `EVEX.128/256/512.F3.0F.W0 6F`/`7F /r` | `vmovdqu32` | 3 |
| EVEX | `EVEX.128/256/512.66.0F.W0 6F`/`7F /r` | `vmovdqa32` | 3 |
| EVEX | `EVEX.128/256/512.66.0F.W0 72 /0 ib` | `vprord` | 3 |
| EVEX | `EVEX.512.66.0F.W0 72 /2 ib` | `vpsrld` zmm | 1 |
| EVEX | `EVEX.128/256/512.66.0F3A.W0 25 /r ib` | `vpternlogd` | 3 |

That is 26 cells (operation × width × operand kind, as EXTEND-ABC §1.7 counts them): 6 legacy, 7
VEX, 13 EVEX. Count: the 26 rows of the per-form table in `test/hw/u2/run_u2.out`
(`awk '/^form/{f=1;next} /^TOTAL/{f=0} f' test/hw/u2/run_u2.out | wc -l`). The C4 VEX prefix
requires map `0F` and X̄ = 1; EVEX requires P0[3:2] = 00, P1[2] = 1, z = 0, b = 0, aaa = 000,
L'L ≠ 11, W = 0, and vvvv = 1111 with V' = 1 where vvvv encodes no register. Anything else,
including every memory operand, LOCK and any other prefix order, is not intercepted: it falls
through to the model, whose step fails (`none`), as the CPU's #UD does for the reserved cases.
`test/u2/Guards.lean` checks 9 positive and 16 negative byte strings by `decide`.

**Faults.** For a register operand the SDM's classes reduce to: legacy (Type 4) #NM if CR0.TS,
#UD if CR0.EM, CR4.OSFXSR = 0 or the CPUID flag is 0; VEX/EVEX #NM if CR0.TS, #UD if the CPUID flag
is 0. `execM` raises them with `x86_fault`. **Not modelled, a deviation from the SDM (I-131):** the
VEX/EVEX #UD for CR4.OSXSAVE = 0 or XCR0 not enabling the state. The state has both (CR4.OSXSAVE is
bit 18 of `ctrs[4]`, XCR0 is `ctrs[16]`), and `UserMode64` pins both to 0, so the 20 VEX/EVEX
cells are proved in states where the SDM raises #UD (`osxsave_gap` pins this); the 6 legacy cells
are unaffected. This extends decision D-K (a), taken for the model's own VEX path, to hand-written
code and to EVEX; whether to accept it or to prove the cells under a separate pin with
OSXSAVE = 1, XCR0 = 0xE7 is an open decision (issues/131-manual-osxsave-xcr0). The CPUID flags come from the model's `feature_flags_fn`, which reports every feature.

### Comparisons

**(a) Transcription.** Every function in `Sdm.lean` and every move in `Exec.lean` quotes its SDM
pseudocode. Disclosure: before writing the transcription I had read Kraken's helper definitions
(`Semantics.lean` lines 186-300: `shuffleBytes`, `alignBytes`, `blendWords`, `Sha256.*`), so the
transcription is not independent of Kraken; comparison (b) is.

**(b) Independent reference.** A separate agent wrote `sdm-ref/ref.py` (Python, standard library,
from the SDM rev 093 PDF, cross-checked with the December 2023 web text; not committed here, it is
outside the repository) without seeing the Lean. The handlers were committed (f478760) before
`ref.py` was read. `test/u2/ref/RefCmp.lean` runs `manualStep` (decode, faults, handler, on a
model state from random registers) and `cmp.py` evaluates `ref.py` on the same operands:
`test/u2/ref/run.sh` (ten seeds × 1,000 cases; the first 256 cases of each seed take every
immediate). Result in `test/u2/ref/run.out`: 33 operations × 10,000 cases = 330,000, 0 disagreements (every `side` column ok); self-test 33 of 33 flipped results reported. The `side` column also checks that
every other register, rflags and rip are as expected. Self-test: one flipped Lean result per
operation is reported for every operation.

Disagreements resolved: none were found. The reference agent's README lists 15 places where the
SDM text is ambiguous; the ones that concern intercepted forms agree with the Lean reading (SHA
`+` modulo 2^32; SHA upper bits kept as for all legacy SSE; 7F with a register destination is the
register-copy form, upper bits cleared; a 32-bit general-register destination is zero-extended,
which the Lean writes and the reference leaves to the caller; `vpsrld` by imm8 ≥ 32 gives 0;
rotate count modulo 32).

**(c) Hardware.** `test/hw/u2/run_u2.sh` (AMD EPYC 9254, Zen 4): 1,000 cases per form, 26,000 in
all, each with random zmm0-31 and general registers (structured values one time in two), the
first 256 of each immediate form sweeping every immediate (so `palignr` 0/15/16/31/32+, every
`pblendw` mask, every `vprord` count, `vpsrld` counts ≥ 32 and all 256 `vpternlogd` immediates),
`swap` and `vex3` hints mixed in (the `7F` and `D6` opcodes, C4 prefixes). Per case the CPU's
full register file (hash of zmm0-31 and the 16 general registers) equals Kraken's, the CPU keeps the
six status flags (preset all set or all clear by seed parity, read back with `pushfq`; added in
review round 1), `xstepM` reaches
Kraken's registers with rip advanced and rflags kept, and the model alone fails: 26,000 of 26,000
on all four counts (`test/hw/u2/run_u2.out`). Self-test: run without the instruction, 24,740 of
the 26,000 cases differ (the rest are no-ops on their inputs, such as a move of a register onto
itself or a zero source). Misaligned `vmovdqa32` and the other memory forms (outside the manual
semantics): `test/hw/u2/align/run_align.out`, 154 cases, Kraken = CPU on 133; the 21 misaligned
SHA cases differ (I-130).

**(d) SHA-256 known answers.** `test/u2/sha/ShaKat.lean` computes SHA-256 with only the
transcribed `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2` and a
dword `paddd` (no `pshufd`: `palignr x, x, 8` replaces it), and checks by `#guard` "abc", the
448-bit message, the empty message and one million 'a' (FIPS 180-4 / NIST examples). The same
sequence in C intrinsics on this CPU (`test/u2/sha/sha_hw.c`, `sha_hw.out`): all four digests
right.

**(e) Proof of agreement with Kraken.** `Manual/Agree.lean` proves, for every input, that the data
operation of each Kraken instruction equals the transcription: `shuffleBytes_eq_pshufb128`,
`alignBytes_eq_palignr128`, `blendWords_eq_pblendw128`, `rounds2_eq`, `msg1_eq`, `msg2_eq`, and at
every width `prord_eq`, `psrld_eq`, `ternaryLogic_eq_pternlogd`.

**Encoder.** `test/genc/u2/` (`check.py` on `Rows.lean`): 2,009 rows (the six legacy operations
over 48 register pairs and seven immediates, the VEX moves with all 16 general registers, `vmovq`
and `vpsrld` over 48 pairs with `{vex3}` rows, the EVEX operations at three widths over 96 triples
of registers 0-31, 192 rows of `vmovdqu32`/`vmovdqa32` register moves at three widths under the
`swap` hint, written `vmovdqu32.s`/`vmovdqa32.s` so that both assemblers emit the `7F` form, and 9
control rows). GNU as 2.42 and LLVM MC: 2,000 agree under the row's hint (the 192 `swap` rows
byte-equal to the encoder's `7F` bytes), and the 9 control rows (memory operands, xmm16+ in VEX-only forms, EVEX `vpsrld` xmm) are
`enc-none,asm-accepts` by design. The first run found that both assemblers write `vmovq xmm, xmm`
as `66 0F D6` when only that form fits the two-byte VEX prefix; the encoder now does the same
(and `D6` was added to the intercepted patterns, with the same SDM pseudocode as `F3 0F 7E`;
this was after reading `ref.py`, prompted by G-enc).

### Pass 2: the VEX forms proved over `xstepM` (`S_D`, `headline_extM`)

`S_D` holds the seven VEX cells (of the 26 with manual semantics), each simulated against `xstepM`
(`InstrSimForM Enc.encX`), every address size, every register (registers 16-31 have no VEX
encoding, so `Encodable` excludes them), both `C5` and `C4` prefixes:

| batch | cells | theorem |
|---|---|---|
| `VexPsrldRI`: `vpsrld x, x, imm` / `vpsrld y, y, imm` (`VEX.128/256.66.0F.W0 72 /2 ib`), any immediate | 2 | `instrSimM_vexPsrldRI` |
| `VexMovqRR`: `vmovq x, x` (`F3 0F 7E` or `66 0F D6`, as the encoder picks) | 1 | `instrSimM_vexMovqRR` |
| `VexMovGpr`: `vmovd x, r32`, `vmovq x, r64` (`66 0F 6E`), `vmovd r32, x`, `vmovq r64, x` (`66 0F 7E`) | 4 | `instrSimM_vexMovGpr` |

Count command: `awk '/^def (VexPsrldRI|VexMovqRR|VexMovGpr)/,/^$/' KrakenRefinement/Manual/Sim/*.lean
| grep -c "i = .avx"` counts the disjuncts of the three predicates: 7 (2 + 1 + 4).

Each proof has three parts: (1) the model fails on the bytes: `decode_vex` reaches
`vex_0f_execute`, whose branches for `72`, `6E`, `7E`, `D6` all end in `x86_model_error "Opcode
Unimplemented in x86isa!"` or a #UD fault (`dispatch_vpsrld`, `dispatch_vmov_error`); (2)
`interceptM` decodes the fetched bytes (`decodeM_vex` and the ModRM/VEX field lemmas, checked by
`decide`); (3) `execM` under `UserMode64` raises no fault (`faultM_user`: CR0 = `0x80050033`, CR4 =
`0x620`, every feature present) and writes what Kraken writes (`psrld_eq` for `vpsrld`; bit
lemmas for the moves). `headline_extM : RefinementForM Enc.encX S_extM` combines `S_extX` (through
`instrSimM_of_instrSim instrSim_extX`) and `S_D`; `headline_extX_M_of_extM` recovers
`headline_extX_M` by monotonicity. Every existing statement is byte-identical; the new arms are
appended. Witness: `dProg` (two `vpsrld`, both `vmovq x, x` encodings, `vmovd x, r32`,
`vmovq r64, x`, `vmovq x, r64`, `vmovd r32, x`: every one of the seven cells) runs in Kraken from
`startD` to `dPost` (`d_steps`), and `headline_extM_d_witness` carries the run to `runNM`. The
literals of `dPost` are this CPU's values (`test/u2/witness/dw.c`, `dw.out`). The bytes of `dProg`
are GNU `as`'s (`dImage_checkX`). Hardware vectors
for these forms are `test/hw/u2/run_u2.out` (rows `vpsrld-x`, `vpsrld-y`, the `vmovq` and
`vmovd` rows: 1,000 each, CPU = Kraken = manual, model fails).

### Pass 3: the legacy and EVEX forms proved over `xstepM`

`S_D` gains six batches (appended), so all 26 cells with manual semantics are proved:

| batch | cells | theorem |
|---|---|---|
| `SseShufRR`: `pshufb x, x`, `palignr x, x, imm`, `pblendw x, x, imm` (`66 [REX] 0F 38 00`, `0F 3A 0F`, `0F 3A 0E`) | 3 | `instrSimM_sseShufRR` |
| `ShaRR`: `sha256rnds2 x, x` (implicit `xmm0`), `sha256msg1 x, x`, `sha256msg2 x, x` (`[REX] 0F 38 CB/CC/CD`) | 3 | `instrSimM_shaRR` |
| `EvexMovRR`: `vmovdqu32`, `vmovdqa32` register to register at xmm, ymm, zmm (`6F`, or `7F` under `swap`) | 6 | `instrSimM_evexMovRR` |
| `EvexProrRI`: `vprord` at xmm, ymm, zmm, any immediate | 3 | `instrSimM_evexProrRI` |
| `EvexPsrldZ`: `vpsrld zmm, zmm, imm` | 1 | `instrSimM_evexPsrldZ` |
| `EvexTernRRI`: `vpternlogd` at xmm, ymm, zmm, any immediate | 3 | `instrSimM_evexTernRRI` |

Count command: `awk '/^def (SseShufRR|ShaRR|EvexMovRR|EvexProrRI|EvexPsrldZ|EvexTernRRI) /,/^$/'
KrakenRefinement/Manual/Sim/*.lean | grep -c "i = .avx"` gives 19 (3 + 3 + 6 + 3 + 1 + 3); with
pass 2's 7, 26 cells in `S_D`. Legacy forms: every address size, registers 0-15 (16-31 have no
legacy encoding: `Encodable` excludes them). EVEX forms: every address size, registers 0-31.

Proof shape, as in pass 2: (1) the model fails. Legacy: `xstep_none_legacy` runs the model's
prefix scan (no prefix, `66`, with or without REX), its two-byte decoder on `0F 38`/`0F 3A`
(no ModRM: `three_byte_no_modrm`) and `dispatch_three_byte_error`. EVEX: `fde_evex_run` reaches
`evex_decode_and_execute`, and `evex_decode_err` shows it fails in every state for every argument:
`evex_0f_err`, `evex_0f38_err`, `evex_0f3a_err` walk every branch of the three EVEX dispatchers
(1,374 `chk_exc_fn` sites, every leaf `x86_model_error "Opcode Unimplemented in x86isa!"` or a
fault; the extension hooks `ext_evex_*_execute` are `false`). (2) `decodeM` on the encoder's bytes
(`decodeM_legacy` over the four REX cases and six opcodes; `decodeM_evexRR` with the EVEX field
lemmas of `EvexDecode.lean`, checked by `decide` over all register numbers). (3) `execM` writes
what Kraken writes, by the `Agree.lean` lemmas; the rows `instrSimM_legacyRow` and
`instrSimM_evexRow` assemble the three parts.

Witnesses: `lProg` (the six legacy cells, with REX.R, REX.B and both, `palignr` by 20 bytes) and
`eProg` (the 13 EVEX cells, registers from both halves of the file, `vprord` by 0, 5, 37). Their
bytes are GNU `as`'s (`lImage_checkX`, `eImage_checkX`); Kraken runs them to `lPost`/`ePost`,
whose literals are the values this CPU computes for the same inputs (`test/u2/witness/lw.c`,
`ew.c`, with their outputs; a changed digit makes `l_post`/`e_post` fail). `extMB_cases` (pass 2)
listed zmm `vpsrld` and xmm `vprord` among the forms `extMB` rejects; both are now in `S_D`, so the
guard was replaced by the narrower true one (they moved to the accepted list).

### Kraken/CPU disagreements

I-130 (`issues/130-kraken-sha-align-amd/`): Kraken raises #GP for a misaligned SHA memory source,
as the SDM's Type 4 class says; the Zen 4 CPU completes. Kraken is the stricter side; memory forms
are not intercepted and not proved. No disagreement on any register form.

### Deviation from the SDM (decision needed)

I-131 (`issues/131-manual-osxsave-xcr0/`, review round 1): the VEX/EVEX handlers omit the SDM's
#UD for CR4.OSXSAVE = 0 / XCR0 not enabling the state, and `R` pins CR4 = 0x620 (OSXSAVE = 0) and
XCR0 = 0, so the 20 VEX/EVEX cells (7 VEX, 13 EVEX) are proved in states where the SDM, and a CPU,
raise #UD; the 6 legacy cells do not depend on it. `osxsave_gap` (`Manual/Sim/Common.lean`) pins
the gap in Lean. This departs from task Design item 2 ("modelled or not intercepted"): modelling
the fault under the existing pin would make the 20 cells unprovable, and the pin is part of an
existing statement. Options: accept (D-K (a) extended), prove the cells under a separate pin with
OSXSAVE = 1 and XCR0 = 0xE7 (about a day), or stop intercepting VEX/EVEX.

### Notes for the coordinator

- `doc/evidence/genc.md` (outside this stage's file list) has no U2 rows yet: the U2 G-enc result
  is `test/genc/u2/check.out` (2,009 rows, 2,000 agree with both assemblers, 9 control rows).
- `doc/design/EXTEND-ABC.md` (outside this stage's file list) says at lines 66 and 1092 "The model
  has no XCR0 register". The model's `Register` inductive has none, but the state holds XCR0 as
  `ctrs[16]` (ACL2 x86isa `*XCR0*` = 16), which no handler reads (I-131). Suggested wording at
  landing: "no XCR0 in `Register`; it is `ctrs[16]`, which no handler reads".

### Not done

- Memory operands for the 14 operations (not intercepted; the model fails on them, so they stay
  out of every proved set). They need effective addresses, alignment #GP (`vmovdqa32`, legacy
  Type 4, where Kraken and this CPU already differ for the SHA forms, I-130), #SS/#PF and
  canonical checks in the handlers, a second hardware campaign and the S4/S5 memory-operand
  libraries over `xstepM`; estimate 2-3 days.
- EVEX masking, broadcast and rounding (Kraken has no such forms); EVEX `vpsrld` at 128/256 bits
  (Kraken's encoder uses VEX for xmm0-15/ymm0-15, so these arise only with registers 16-31, which
  it does not encode); `addps`/`subps`, `adcx`/`adox` (out of scope).
