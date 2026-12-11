# Issue 7 (I-7): the x86isa model's VEX.256 store writes 128 bits and zeroes the rest

Status: FIXED LOCALLY in round 4 stage P4 (2026-12-10) by a translator patch, issue I-201
(`issues/201-translator-wme-size-256/`, section "Round 4, stage P4" below). Before that: FOUND BY
READING (`doc/design/EXTEND-ABC.md` §3.5, round-1 review); its cause, the store step, stated in
Lean at stage E12 (below); CONFIRMED ON HARDWARE at stage E15 (below). Filed upstream as
rems-project/sail-x86-from-acl2#9 (README "Bugs found"); the fix is drafted in I-201, not posted.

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

## Round 4, stage P4: fixed in the translator (2026-12-10)

The cause is in the translator, not in ACL2: `config_patterns.py` forced `wme-size`'s `val` to
`bits(128)`, while x86isa's guard accepts 256 bits at `nbytes = 32`. Stage P4 forces `bits(256)`
(`vendor/translator/local.patch`, commit `f174cbd`, REGEN-2026-NOTES item 21, wording corrected in
`1834cfa` and `43eafd7`; the upstream-ready text is I-201). `scripts/regen-model.sh` reproduces the regenerated
`vendor/x86isa` byte-for-byte; the generated-Lean diff is in `doc/design/EXTEND-4.md` ("Stage P4
as landed"): `wme_size`'s parameter becomes `BitVec 256`, the VEX.256 store passes
`bits_of_int operand 256`, and every other caller passes the same low bits as before.

* **Hardware** (`test/hw/r4-P4/ymm/`: the suites `vex/mem`, `t2/vec`, `t2/a32` rerun): before the
  fix the 156 ymm-store vectors that complete on the CPU are all class `I-7` (108 + 28 + 20); after
  it all 156 agree. The 48 misaligned `vmovaps`/`vmovdqa` ymm-store vectors stay `gp-I9` (CPU #GP,
  Kraken `gp_unaligned`, model completes; issue I-9, unchanged and outside this fix).
* **Lean.** `store_ignores_upper` and `i7_store_step` (`Model/Forms/Vex/StoreI7.lean`, stage E12)
  are false for the fixed model and were removed. `Model/Forms/Vex/StoreY.lean` states the model's VEX.256 store
  (`vmov_b_mem_run_y`, `vmova_b_mem_run_y`, and the address-size-32 twins in `StoreY67.lean`): it
  writes `wrN 32` of the full ymm register. The batch `S_vexStoreY` (`S_C`) proves
  `vmovups`/`vmovdqu`/`vmovaps`/`vmovdqa [m256], ymm` at address size 64 with any operand and at 32
  with a base register or none; the witness `Ext/VexStoreYWitness.lean` runs `vmovups [rsi], ymm2`
  through `headline_extX` and stores all 32 low bytes of zmm2; `Ext/VexStoreYAWitness.lean` does
  the same for the aligned `vmovaps [rsi], ymm2` and for `vmovdqa [esi], ymm2` at address size 32.
  `Ext.not_extX_ymm_store` is narrowed to the ymm stores still excluded (a memory source at any
  address size, address size 16 or 8, a `rip` base at address size 32), and
  the ymm-store conjuncts of `not_extX_vmova_out`/`not_extX_upstream_ops` likewise.
