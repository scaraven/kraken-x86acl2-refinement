# Issue 201 (I-201): translator fix for I-7, `wme-size` takes a 256-bit value

Status: FIXED LOCALLY (round 4 stage P4): translator commit `f174cbd` in `vendor/translator/local.patch`
(REGEN-2026-NOTES item 21; the note's wording on the other callers corrected in `1834cfa` and
`43eafd7`),
`vendor/x86isa` regenerated, hardware agrees (below). The text under "Report" is ready to post,
**not posted** (the user decided upstream reports wait). The defect is already reported upstream as
I-7: [rems-project/sail-x86-from-acl2#9](https://github.com/rems-project/sail-x86-from-acl2/issues/9)
(README "Bugs found"); the report below is the fix, worded as a comment on #9 or the description of
a pull request that closes it. Background: `issues/7-model-vex256-store/`.

## Report (ready to post; not posted)

**Title:** force `wme-size`'s `val` to `bits(256)`, not `bits(128)` (VEX.256 stores write 16 zero bytes, fixes #9)

`translator/config_patterns.py` forces the type of `wme-size`'s `val` argument to `bits(128)`
(`forced_argument_types`). x86isa's `wme-size` (`books/projects/x86isa/machine/top-level-memory.lisp:1026`,
guard line 1046 at ACL2 `7b6e9d0703`: `(32 (n256p val))`) accepts a 256-bit value at `nbytes = 32`,
and `x86-operand-to-zmm/mem` passes the full YMM value there for the VEX.256 stores
(`VMOVUPS`/`VMOVDQU`/`VMOVAPS`/`VMOVDQA m256, ymm`). With the forced `bits(128)` the generated code
truncates the value (`bits_of_int operand 128`), and `wme256` / `wml256` then write the low 16
bytes and 16 zero bytes. The Intel SDM (Vol. 2B, MOVUPS / MOVDQU / MOVAPS / MOVDQA, Operation,
"VEX.256 encoded version", store form) gives `DEST[255:0] := SRC[255:0]`.

Fix (the patch we apply, `vendor/translator/local.patch`, commit `f174cbd`):

```diff
--- a/translator/config_patterns.py
+++ b/translator/config_patterns.py
@@ forced_argument_types = {
-		'wme-size': {'val': Sail_t_bits(128)},
+		'wme-size': {'val': Sail_t_bits(256)},
```

Effect on the generated code: every caller now passes a 256-bit value. The VEX.256 store passes the
full register (`bits_of_int operand 256`). The other callers write at most 16 bytes, so only the low
128 bits of their value reach memory, as before: most pass a value of at most 128 bits, now
zero-extended to 256 instead of 128. Three callers now pass bits above 128 that used to be
truncated away: `MOVS` and `ENTER`'s nested-frame copy pass the 256-bit result of `rme-size`
unchanged, and `PUSH Ev` (`x86-push-Ev`, FF /6) passes its 512-bit operand truncated to 256 bits
instead of 128. Each writes at most 8 bytes, and `wme-size` writes only the low `nbytes` bytes of
its value, so the bytes written are unchanged. We checked this on the Lean output (diff below in
our `doc/design/EXTEND-4.md`) and by rerunning our hardware differential suites (45 suites): the only
verdicts that changed were the ymm-store disagreements (and the narrow-rotate ones fixed by the
rotate patch), which now agree; no other summary line changed.

Reproducer: any state with ymm0[255:128] ≠ 0 and rdi a writable address, `vmovdqu %ymm0, (%rdi)`
(`c5 fe 7f 07`). CPU: bytes 16-31 of ymm0 at rdi+16..rdi+31. Generated model before: zeros there.
After the fix: the CPU's bytes.

Sweep (AMD EPYC 9254, Zen 4): the 156 VEX.256 store vectors of three suites (108 `vmovups` /
`vmovdqu` over nine addressing modes and three buffer offsets; 28 `vmovaps`/`vmovdqa` at seven
address-size-64 operands; 20 at address size 32) all differ from the CPU before the fix (the model
writes 16 bytes then 16 zero bytes) and all agree after it. A further 48 `vmovaps`/`vmovdqa` store
vectors with a misaligned address are #GP on the CPU and complete in the model, before and after;
that is a separate x86isa issue (alignment checked only under #AC), unaffected by this fix.

## Evidence in this repository

* Translator commit and patch: `vendor/translator/local.patch`, its `PROVENANCE`; generated-Lean diff
  in `doc/design/EXTEND-4.md` ("Stage P4 as landed").
* Hardware: `test/hw/r4-P4/ymm/` (`run.sh` reruns `test/hw/vex/mem`, `test/hw/t2/vec`,
  `test/hw/t2/a32`; `run-before.out` / `run.out` and the per-suite outputs).
* Lean: `KrakenRefinement/Model/Forms/Vex/StoreY.lean` (`vmov_b_mem_run_y`: the model's VEX.256
  store writes `wrN 32` of the full ymm value), the simulation `Sim/Forms/VexStoreY.lean` and the
  witness `Ext/VexStoreYWitness.lean` (32 bytes `01..20` stored from zmm2).
