# Issue 7 (I-7): the x86isa model's VEX.256 store writes 128 bits and zeroes the rest

Status: FOUND BY READING (`doc/design/EXTEND-ABC.md` §3.5, round-1 review). Its cause, the
store step, is stated in Lean at stage E12 (below); CONFIRMED ON HARDWARE at stage E15 (below).
Not filed anywhere.

## The defect

`vmovups [m256], ymm` (VEX 0F 11, L = 1) and `vmovdqu [m256], ymm` (VEX F3 0F 7F, L = 1) run
`x86_vmovups_vmovupd_vmovdqu_vex_b` (`vendor/x86isa/Out/MoveVex.lean:76`), which stores through
`x86_operand_to_zmm_mem` (`Out/DecodingAndSpecUtils.lean:599-610`). Its memory branch calls
`wme_size … (bits_of_int operand 128)`: `wme_size` takes a `BitVec 128`
(`Out/TopLevelMemory.lean:534`), and `wml_size 32` writes `bits_of_int sailval 256`
(`Out/LinearMemory.lean:1182-1192`). So 32 bytes are written: the low 16 bytes of the register
and 16 zero bytes. The architecture (and Kraken's `storeAvx`, `Semantics.lean:457-464`) stores
all 32 bytes.

## Counterexample (stated; run at stage E15, below)

Any state with ymm0[255:128] ≠ 0, e.g. ymm0 = 2^200 + 5, rdi a writable data address:
`vmovdqu %ymm0, (%rdi)` (`c5 fe 7f 07`). Kraken (and the CPU) store bytes 16-31 of ymm0 at
rdi+16..rdi+31; the model stores zeros there, for every choice source. The two successor
memories differ, so the per-instruction simulation `InstrSimFor` is false for the two forms.

## Handling (decision D-Q (i))

Static exclusion: no predicate of group C (`S_C`, `KrakenRefinement/Ext/SetX.lean`) admits a
VEX.256 store. Since stage E15, `S_C` admits the other C-1 memory forms (`vmovups`/`vmovdqu`
loads into xmm and ymm, stores from xmm; `S_vexMem`), and `Ext.not_extX_ymm_store`
(`KrakenRefinement/Ext/VexI7.lean`) proves that no instruction of `S_extX` is a W256
`vmovups`/`vmovdqu` with a memory destination. The sections below record what each stage added;
the hardware cell was run at E15. Not done: a Lean statement of the whole counterexample (a model
run of the handler at L = 1 to the memory it leaves, against `storeAvx`).

## Stage E12

`KrakenRefinement/Model/Forms/Vex/StoreI7.lean`: `store_ignores_upper` (with mod ≠ 11,
`x86_operand_to_zmm_mem … v.toNat …` equals the same call on `v`'s low 128 bits, for any
`v : BitVec 256`, at every operand size), `i7_store_step` (its instance at operand size 32 for
the ymm values 2^200 + 5 and 5) and `i7_kraken_bytes` (the bytes Kraken's `storeAvx` writes for
those two values differ at byte 25). These state the cause, not the defect: that the handler
reaches the step with the full ymm value at operand size 32, and that `wme_size … 32` then writes
16 zero bytes, is by reading. The exclusion is checked by `Ext.not_extX_ymm_store`
(`KrakenRefinement/Ext/VexI7.lean`): no W256 `vmovups`/`vmovdqu` with a memory destination is in
`S_extX`. (At E12 the hardware cell was still to do; E15 ran it, below.)

## Stage E15: hardware

`test/hw/vex/mem/run_vexmem.sh` runs 432 VEX memory vectors on the CPU (AMD EPYC 9254), through
Kraken and through the model (executed, under the trivial choice source) and compares the
written memory (`test/hw/vex/mem/run_vexmem.out`). All 108 ymm-store vectors
(`vmovups`/`vmovdqu [m], ymm` over the nine addressing modes and three buffer offsets of the
set; the register seeds have non-zero upper halves, `EmitVexMem.lean` `seedVal`) show the defect: CPU
= Kraken = the 32-byte store, the model writes the low 16 bytes of the register and then 16 zero
bytes. The checker's self-test (the same results checked against a wrong expectation) fails all
432, so the comparison is not vacuous.
