# Issue 9 (I-9): the x86isa model runs a misaligned `movaps`/`movdqa` instead of raising #GP

Status: CONFIRMED (native hardware, Kraken and the model executed; cause by reading). Not filed
anywhere. The id I-9 was taken as the next free one after I-8 at stage E13b; stage E13a, which ran
in parallel, found no model defect, so the id is unique.

## The defect

`movaps`/`movapd` (0F 28/29, 66 0F 28/29) and `movdqa` (66 0F 6F/7F) with a memory operand
whose address is not 16-byte aligned raise #GP(0) on the CPU, whatever the AC flag and CR0.AM.
The model's handlers (`vendor/x86isa/Out/MoveSse.lean`, `x86_movaps_movapd_op_en_rm` and
`_mr`, `x86_movdqa_to_xmm`, `x86_movdqa_from_xmm`) set `inst_ac? := true` and pass it to
`x86_operand_from_modr_m_and_sib_bytes` / `x86_operand_to_xmm_mem`
(`Out/DecodingAndSpecUtils.lean:548`, `:592`), which check alignment only when
`inst_ac? && alignment_checking_enabled_p ()`, i.e. only under the AC flag and CR0.AM (the #AC
check of ordinary accesses). Under `UserMode64` that is false (`alignment_checking_enabled_p_run`),
and nothing else checks the 16-byte alignment, so the model performs the access at any address.
Whether ACL2 x86isa or the translation to Sail/Lean loses the #GP is not established.

The plan had already read this behaviour from the model's code: `doc/design/EXTEND-ABC.md` §1.3,
row A-14 ("M checks only when AC is set (`inst_ac? := true`, `Out/MoveSse.lean:288,340`), and R
pins AC = 0"). What this issue adds is the confirmation on hardware (the CPU raises #GP where the
model completes) and the record as a model defect.

## Evidence

`test/hw/sse/mem/run_mem.out` (`test/hw/sse/mem/run_mem.sh`): 384 cases, every
`movups`/`movaps`/`movdqu`/`movdqa` load and store with xmm3 and xmm9, eight addressing forms and
offsets 0, 4 and 8 from a 64-byte aligned buffer. The 128 misaligned `movaps`/`movdqa` cases are
`gp-I9`: the CPU raises SIGSEGV with si_code 128 (SI_KERNEL, a #GP), Kraken's step is
`gp_unaligned`, and the model (`runModel 1` from `buildσ`, `x86_fetch_decode_execute`) completes
the load or store. The other 256 cases agree on all three (zmm0-15 and the 64 buffer bytes).

In Lean, the model's side is visible in `KrakenRefinement/Model/Forms/Sse/MoveMem.lean`:
`sse_load_mem_run` and `sse_store_mem_run` evaluate the four handlers on a memory operand with no
alignment hypothesis on the effective address.

## Handling

No static exclusion. The refinement asks nothing of a step whose Kraken effect is `False`
(`Effects.All` of `gp_unaligned`), so the misaligned case is vacuous for `InstrSimFor`, and the
aligned case is proved (`Sim.Sse.instrSim_sseMovLoad`, `instrSim_sseMovStore`). The gap matters
only to a reading of the model as a fault oracle: the model does not predict this #GP.

## Addendum (stage E14): `paddd` and `pshufd` with a memory source

The same gap holds for legacy SSE `paddd xmm, m128` (`66 0F FE`) and `pshufd xmm, m128, imm8`
(`66 0F 70`): both require a 16-byte aligned operand (the CPU raises #GP otherwise), Kraken reads
the source with `checkAlign := true`, and the model's handlers (`x86_paddb_paddw_paddd_paddq_sse`,
`x86_pshufd`) reach `x86_operand_from_modr_m_and_sib_bytes` with `inst_ac? := true`, which under
`UserMode64` checks nothing. In `test/hw/sse/arith/run_arith_mem.out`, all 96 misaligned cases
(offsets 4 and 8; `paddd`, `pshufd` 0x1b and 0x39; xmm3 and xmm9; eight addressing forms) are
CPU SIGSEGV si_code 128, Kraken `gp_unaligned`, model completes; the 48 aligned cases agree on all
three. In Lean, `Model.Sse.paddd_mem_run` and `pshufd_mem_run`
(`KrakenRefinement/Model/Forms/Sse/ArithMem.lean`) carry no alignment hypothesis. Handling as
above: no exclusion; `Sim.Sse.instrSim_padddM` and `instrSim_pshufdM` are proved for every
address and have content at aligned ones.

## Round 2, stage S7: other addressing modes (2026-12-09)

`test/hw/s7/vec/run.out` runs the legacy SSE memory forms at rip-relative, absolute and
index-only operands. The 30 cases at offset 4 of the aligned forms (`movaps`/`movdqa` load and
store, `paddd`, `pshufd`) are the same gap (`gp-I9`: CPU #GP, Kraken no step, the model
completes); the other 170 agree. Handling unchanged: no exclusion (`doc/design/EXTEND-2.md`,
"Stage S7 as landed", pass 2).

## Round 3, stage T2: the VEX aligned moves

The VEX handlers `x86_vmovaps_vmovapd_vmovdqa_vex_a` and `_b` (`vendor/x86isa/Out/MoveVex.lean`)
have the same behaviour: `inst_ac? := true`, checked only under #AC. `test/hw/t2/vec/run.out` has
84 misaligned `vmovaps`/`vmovdqa` cases at address size 64 and `test/hw/t2/a32/run.out` 90
misaligned aligned-move cases at address size 32 (legacy `movaps`/`movdqa`/`paddd`/`pshufd` and
VEX `vmovaps`/`vmovdqa`), all `gp-I9`: CPU SIGSEGV si_code 128, Kraken `gp_unaligned`, model
completes. Handling unchanged: no exclusion (`doc/design/EXTEND-3.md`, "Stage T2 as landed").
