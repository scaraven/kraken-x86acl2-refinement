# Issue 200 (I-200): translator fix for I-6, `rotate_left_bits` / `rotate_right_bits` reduce the count modulo the width

Status: FIXED LOCALLY (round 4 stage P4): translator commit `f174cbd` in `vendor/translator/local.patch`
(REGEN-2026-NOTES item 20), `vendor/x86isa` regenerated, hardware agrees (below). The text under
"Report" is ready to post, **not posted** (the user decided upstream reports wait). The defect is
already reported upstream as I-6: [rems-project/sail-x86-from-acl2#8](https://github.com/rems-project/sail-x86-from-acl2/issues/8)
(README "Bugs found"); the report below is the fix, worded as a comment on #8 or the description of
a pull request that closes it. Background: `issues/6-model-narrow-rotate/`.

## Report (ready to post; not posted)

**Title:** `rotate_left_bits` / `rotate_right_bits` do not reduce `places` modulo `width` (8/16-bit ROL/ROR/RCL/RCR, fixes #8)

The hand-written `rotate_left_bits` and `rotate_right_bits` in
`translator/handwrittenSupport/prelude.sail` (since `adcea26`, 2023-03-15, "Use bitvector versions
of rotate functions") shift by `places` and by `width - places`. When `places > width`,
`width - places` is negative, so the result is not a rotation. The integer versions next to them
(`rotate_left_int`, `rotate_right_int`) already compute `placesMod = mod(places, width)`.

x86isa calls these through `fast-rotate-left` / `fast-rotate-right`
(`books/projects/x86isa/machine/instructions/rotates-spec.lisp`, e.g. lines 101, 277-279, 468, 654
at ACL2 `7b6e9d0703`), which are logically `rotate-left` / `rotate-right`
(`books/centaur/bitops/rotate.lisp:73-81`: "Note that places can be larger than width. We
automatically reduce the number of places modulo the width"). The Intel SDM (Vol. 2B, RCL/RCR/ROL/ROR
— Rotate, Operation) gives `tempCOUNT := (COUNT & COUNTMASK) MOD SIZE` for ROL/ROR and
`tempCOUNT := (COUNT AND 1FH) MOD 9` / `MOD 17` for RCL/RCR at 8 / 16 bits. With the count masked
to 5 bits, `places` exceeds the width only for 8- and 16-bit operands: ROL/ROR with a masked count
above 8/16, RCL/RCR (width 9/17) above 9/17. 32- and 64-bit rotates never reach it.

Fix (the patch we apply, `vendor/translator/local.patch`, commit `f174cbd`):

```diff
--- a/translator/handwrittenSupport/prelude.sail
+++ b/translator/handwrittenSupport/prelude.sail
@@ function rotate_left_bits (x, width, places) = {
-  let high = sail_shiftleft(x, places);
-  let low = sail_shiftright(x, width-places);
+  let placesMod = mod(places, width);
+  let high = sail_shiftleft(x, placesMod);
+  let low = sail_shiftright(x, width-placesMod);
   high | low
 }
@@ function rotate_right_bits (x, width, places) = {
-  let low = sail_shiftright(x, places);
-  let high = sail_shiftleft(x, width-places);
+  let placesMod = mod(places, width);
+  let low = sail_shiftright(x, placesMod);
+  let high = sail_shiftleft(x, width-placesMod);
   high | low
 }
```

For `places < width` (every 32/64-bit call and every narrow count within the width) the result is
unchanged; at `places = width` both versions return `x`.

Reproducers (one instruction each, all other GPRs 0, CF clear; the CPU is an AMD EPYC 9254, Zen 4):

| instruction | input | CPU | generated model before | after the fix |
|---|---|---|---|---|
| `rolb $9, %al` | al = 0x80 | al = 0x01, CF = 1 | al = 0x00, CF = 0 | al = 0x01, CF = 1 |
| `rorb $9, %al` | al = 0x01 | al = 0x80, CF = 1 | al = 0x00, CF = 0 | al = 0x80, CF = 1 |
| `rolw $17, %ax` | ax = 0x8000 | ax = 0x0001, CF = 1 | ax = 0x0000, CF = 0 | ax = 0x0001, CF = 1 |
| `rolb %cl, %al` | al = 0x80, cl = 9 | al = 0x01, CF = 1 | al = 0x00, CF = 0 | al = 0x01, CF = 1 |

Sweep: `rol`/`ror`/`rcl`/`rcr` × 8/16 bits × register/memory destination × `imm8`/`cl`, every
masked count 0..31 and the count bytes 32, 33, 40, 41, 48, 49, 63, 64, 255, two values each (2,624
vectors). Before the fix: 1,356 of the 1,408 vectors with a count above the width differ from the
CPU (52 agree by coincidence), all 1,216 within the width agree. After: all 2,624 agree.

## Evidence in this repository

* Translator commit and patch: `vendor/translator/local.patch` (`git diff 0c6c023..1834cfa`), its
  `PROVENANCE`; generated-Lean diff in `doc/design/EXTEND-4.md` ("Stage P4 as landed").
* Hardware: `test/hw/r4-P4/rot/` (`gen.py`, `cases.tsv`, `run.sh`; `run-before.out` on the
  round-3/U1 model, `run.out` after; `mutate.out`: the comparator catches every mutated vector).
* Lean: `KrakenRefinement/Model/Lib/Rotate.lean` (the fixed primitives are `BitVec.rotateLeft` /
  `rotateRight` at every count), `Model/Forms/Rot816/SpecAll.lean`, and the simulations
  `Sim/Forms/Rot816X.lean`, `Sim/Forms/RmwShiftNAll.lean`.
