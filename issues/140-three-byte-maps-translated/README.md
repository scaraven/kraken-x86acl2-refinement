# Issue 140 (I-140): two stage-U2 lemmas became false when the model gained the three-byte maps

Status: RESOLVED IN THIS REPOSITORY (round 4, stage U1, 2026-12-10). This is not a defect in the
model, in Kraken or in hardware. Two **theorem statements** stopped being true, so they were
deleted from the build rather than kept byte-identical. Each was replaced by a narrower statement
that is still true. No headline statement and nothing that uses `instrSimM_legacyRow` changed.
Nothing has been filed upstream (the user decided upstream reports wait).

## What changed in the model

Up to round 3 the translator stubbed `three-byte-opcode-decode-and-execute`. The function was
replaced by `unimplemented_three_byte_opcode_decode_and_execute`, an `x86_model_error`. The model
therefore failed on *every* instruction `[66|F2|F3] [REX] 0F 38 …` and `0F 3A …`. Stage U1
translates ACL2's `three-byte-opcodes-dispatch` (ACL2 7b6e9d0703; vendor/translator/PROVENANCE).
`0F 38 F0/F1` (MOVBE), `66 0F 38 F6` (ADCX) and `F3 0F 38 F6` (ADOX) now execute. CRC32 (`F2 0F 38
F0/F1`) reaches ACL2's own `x86-crc32` stub. Every other cell is "Opcode Unimplemented in x86isa!"
(`x86_model_error`) or #UD (`x86_fault`).

## The two statements

* `KrakenRefinement.Manual.dispatch_three_byte_error` (`Manual/Sim/LegacyDispatch.lean`, round 3
  stage U2) said that `two_byte_opcode_execute pm sr tr pf mp rex esc modrm sib` errors for
  `esc ∈ {38, 3A}`, for any state and any arguments.
* `KrakenRefinement.Manual.xstep_none_legacy` (`Manual/Sim/Legacy.lean`) said that `xstep σ =
  none` when the bytes at rip are `pre ++ rx ++ [0x0F, esc] ++ rest`, with `pre ∈ {[], [66]}`,
  `rx` empty or one REX byte, `esc ∈ {38, 3A}` and **`rest` arbitrary**.

**Counterexample (both).** Take `rest = [0xF0, 0x03]` with `rx = [0x48]`, which is
`movbe rax, [rbx]`. On a 64-bit user-mode state whose rbx points at readable data, the model now
completes the step. `ThreeByte.lean` runs it, together with `adcx` and three of U2's forms, on
`test/ModelSmoke.lean`'s state:

```
after.out  (this model, ACL2 7b6e9d0703 with three-byte dispatch)
movbe rax,[rbx]: rax=0102030405060708 rip=000000401005 rflags=00000002
adcx rax,rbx: rax=0000000000000005 rip=000000401006 rflags=00000002
pshufb xmm0,xmm1: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
sha256msg1 xmm0,xmm1: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
palignr xmm0,xmm1,4: ERROR model exception: Model error: Opcode Unimplemented in x86isa!

before.out (the round-3 model, run from the main checkout at 6b9744c)
movbe rax,[rbx]: ERROR model exception: Model error: three-byte opcodes (0F 38 / 0F 3A) not in translated slice
... (the same error on all five lines)
```

`movbe` returning `01 02 … 08` byte-reversed, and `adcx` with CF = 0 giving 2 + 3, are the SDM
results. The MOVBE run falsifies `dispatch_three_byte_error`: `two_byte_opcode_execute` on `38`
reaches `first_three_byte_opcode_execute … 0xF0`, which returns `ok`. It also falsifies
`xstep_none_legacy`: `x86_fetch_decode_execute` returns `ok`, so `xstep σ = some _`.

The counterexample is executed, not proved in Lean. A Lean refutation would have to build a
`UserMode64` state and evaluate `x86_fetch_decode_execute` on it in the kernel. That is not done
here.
The gate checks the executed form: the `smoke3` block of `test/ModelSmoke.lean` (a
`#guard_msgs` over `#eval`) runs `movbe rax,[rbx]` (`48 0F 38 F0 03`) to completion with the
byte-reversed result, and ADCX/ADOX likewise.

## What replaces them (all in `test/headline/Axioms.lean`)

* `first_three_byte_error`: `0F 38 00` and `0F 38 CB/CC/CD` fail, for every mandatory prefix,
  REX, ModRM and SIB.
* `second_three_byte_error`: the same for `0F 3A 0E` and `0F 3A 0F`.
* `two_byte_three_byte`: on `38` and `3A`, `two_byte_opcode_execute` equals
  `three_byte_opcode_decode_and_execute`.
* `three_byte_error`: the three-byte dispatcher fails when the byte it fetches is one of these
  opcodes for that escape (`U2Op3`).
* `xstep_none_legacy3`: `xstep_none_legacy` with `rest` replaced by `opc :: rest` and the
  hypothesis `hop : U2Op3 esc.toBitVec opc.toBitVec` in place of `hesc`.

`instrSimM_legacyRow` (the only caller) derives `hop` from its `hform`. Its statement and every
statement above it, including `headline_extM`, are byte-identical (`stmtdiff.py`; see
doc/design/EXTEND-4.md, "Stage U1 as landed").

`three_byte_no_modrm` is unchanged and still true: the two-byte decoder reads no ModRM after `38`
and `3A`. The three-byte dispatcher reads its own ModRM after fetching the opcode byte.

## Consequence for the hand-written semantics

`xstepM` falls back to `manualStep` only when `xstep` fails. For U2's six legacy forms it still
does: ACL2 7b6e9d0703 implements none of PSHUFB, PALIGNR, PBLENDW, SHA256RNDS2, SHA256MSG1 or
SHA256MSG2. If a later ACL2 implements one of them, `three_byte_error` becomes false for that
opcode, and the form has to move from `S_D` to an ordinary model proof.
