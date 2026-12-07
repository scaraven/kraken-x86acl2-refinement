# M5 layer (a) pilot: model-side step lemmas on the vendored x86isa model

This pilot tests whether one `x86_fetch_decode_execute` step of the regenerated x86isa model
(Lean v4.36, `vendor/x86isa`) can be proved by symbolic execution, cheaply enough to scale to
the ~73 instruction forms leanXMSS uses. It covers the model side only. Nothing here mentions
Kraken; the bridge to Kraken (layer (b)) is not part of this pilot.

## What was proved

Every lemma below concludes `(x86_fetch_decode_execute ()).run σ = .ok () σ'` with `σ'` written
out explicitly. All of them assume `UserMode64 σ`, the `rip` value, the code bytes, canonical
addresses and the operand register and memory values.

| Form | Lemma | File | Post-state |
|---|---|---|---|
| `add r/m64, r64`, REX.W 01 /r, mod=11 | `add_rr_step` | `Model/Forms/Add.lean` | dst GPR := `a + b` (`addOut_fst`), `rflags := rflagsMerge f (addOut a b f).2.1`, `rip := pc+3` |
| `mov r64, [base+disp8]`, REX.W 8B, mod=01 | `mov_load_disp8_step` | `Model/Forms/MovLoad.lean` | dst GPR := 8 bytes at `base + sext d`, `rip := pc+4` |
| `mov r64, [base+disp32]`, REX.W 8B, mod=10 | `mov_load_disp32_step` | same | dst GPR := 8 bytes at `base + sext disp32`, `rip := pc+7` |
| `mov [base+disp8], r64`, REX.W 89, mod=01 | `mov_store_disp8_step` | `Model/Forms/MovStore.lean` | `mem := wr64 mem ea v`, `rip := pc+4` |
| `mov [base+disp32], r64`, REX.W 89, mod=10 | `mov_store_disp32_step` | same | `mem := wr64 mem ea v`, `rip := pc+7` |
| `jcc rel32`, 0F 80..8F, symbolic condition | `jcc_step` (+ `jcc_cond_total`) | `Model/Forms/Jcc.lean` | `rip := if cond then pc+6+sext rel32 else pc+6` |
| `jcc rel32`, condition evaluated (round 1) | `jcc_step_cc` (+ `jcc_cond_run`) | same | as `jcc_step` with `cond := ccHolds (op.setWidth 4) f`, the SDM condition-code table on rflags bits |
| `call rel32`, E8 | `call_step` | `Model/Forms/Call.lean` | `rip := pc+5+sext rel32`, `rsp := sp-8`, `mem := wr64 mem (sp-8) (pc+5)` |
| `ret`, C3 | `ret_step` | `Model/Forms/Ret.lean` | `rsp := sp+8`, `rip :=` 8 bytes at `sp` |
| `add r/m64, r64`, flags semantic (pass 2) | `add_rr_step_flags` (+ `addOut_flags`) | `Model/Forms/AddFlags.lean` | as `add_rr_step`, with `rflags := addFlags a b f` (CF PF AF ZF SF OF as Boolean conditions, below) |
| `mov r64, [base+index*scale+disp8]`, REX.W 8B, mod=01, SIB (pass 2) | `mov_load_sib_disp8_step` | `Model/Forms/MovLoadSib.lean` | dst GPR := 8 bytes at `base + (idx <<< scale) + sext d`, `rip := pc+5` |
| `mov r64, [base+index*scale+disp32]`, SIB (pass 2) | `mov_load_sib_disp32_step` | same | same with `sext disp32`, `rip := pc+8` |
| `mov [base+index*scale+disp8], r64`, REX.W 89, SIB (pass 2) | `mov_store_sib_disp8_step` | `Model/Forms/MovStoreSib.lean` | `mem := wr64 mem ea v`, `rip := pc+5` |
| `mov [base+index*scale+disp32], r64`, SIB (pass 2) | `mov_store_sib_disp32_step` | same | `mem := wr64 mem ea v`, `rip := pc+8` |

"8 bytes at `x`" in the table is `rbAcc 8 f 8`, where `f k` is the byte at key `memKey (x + k)`,
and `wr64 m x v` is the model's byte-write fold. Round 1 added `Model/LittleEndian.lean`, which
characterises both independently of the loop:

- `getLsbD_rbAcc`: bit `i` of an `n`-byte read is bit `i % 8` of byte `i / 8` (little-endian);
  `rbAcc_four`/`rbAcc_eight` give it as `f 3 ++ f 2 ++ f 1 ++ f 0` and the 8-byte analogue.
- `getLsbD_wbByte`: byte `k` written by `wb` is bits `8k+7 .. 8k` of the value.
- `getElem?_wr64_self`: after `wr64 m x v`, key `memKey (x + j)` (`j < 8`) holds byte `j` of `v`;
  `getElem?_wr64_of_ne`: every other key keeps its value (Frame's memory clause).
- `rbAcc_wbByte`: reading back the 8 bytes written gives `v`.

The SIB forms cover `[rsp + disp]` (SIB byte 0x24: base rsp, no index). `SibIndex regs rex sib idx`
says the index contributes `idx`: 0 when the index field with REX.X is 0b100, else the GPR's value.

`addFlags a b f` (pass 2) is `f` with these six bits replaced (r = a + b), written in the shape of
Kraken's `Operation.interp` for `add`:

| Flag | Condition |
|---|---|
| CF | `r.toNat != a.toNat + b.toNat` |
| PF | `bitCount (r.toNat % 256) % 2 == 0` (`bitCount`: `Model/Parity.lean`) |
| AF | `r.toNat % 16 != a.toNat % 16 + b.toNat % 16` |
| ZF | `r == 0` |
| SF | `r.msb` |
| OF | `r.toInt != a.toInt + b.toInt` |

An `example` in `AddFlags.lean` checks the orientation on `0xFF…FF + 1` and `0x7F…FF + 1`.

Frame: `σ'` is the pre-state with only the listed keys written, through `insert` and `gprSet`.
`Model/Frame.lean` proves that every other register key reads the same as before
(`frame_gpr_flags_rip`, `frame_gpr_rip`, `frame_rip_gpr`, `frame_rip`). `not_written_ms_fault`
shows that `ms_reg` and `fault_reg` are never among the written keys, so a `UserMode64`
pre-state, which has both clear, still has both clear afterwards. `choiceState`, `tags`,
`cycleCount` and `sailOutput` appear unchanged in `σ'` as written.

Round 1 added the rflags frame and `UserMode64` preservation:

- `rflagsMerge_mask` and `addFlags_mask`: the new rflags equals the old one under
  `~~~flagMask`, which is Frame's rflags clause (both rest on `getLsbD_rflagsMerge`: bits outside
  CF PF AF ZF SF OF are kept).
- `UserMode64.of_regs` (`Model/Preserve.lean`): Frame's two register clauses imply `UserMode64`
  of the post-state, since `UserMode64` reads only untracked registers and rflags bits 1, 8, 18.
  `UserMode64.with_mem`: memory is irrelevant.
- `userMode64_gpr_flags_rip`, `userMode64_gpr_rip`, `userMode64_rip_gpr`, `userMode64_rip`: one
  per register-file shape the step lemmas produce. So step lemmas chain; `Model/Witness.lean`
  derives `UserMode64` of an `add` post-state, and its last example runs two `add rax, rax`
  steps in a row on a symbolic user state (round 2). The second step reads the first post-state's
  GPRs through `gprGet?_insert_of_not_gpr` (`Regs.lean`, symbolic `Reg64`).

Non-vacuity (round 1): `Model/Witness.lean` instantiates `add_rr_step_flags`,
`mov_load_disp8_step`, `mov_store_disp8_step`, `mov_load_sib_disp8_step`,
`mov_store_sib_disp8_step`, `jcc_step_cc`, `call_step` and `ret_step` on the literal user state
`userState c` with a small memory, every hypothesis discharged. The disp32 variants share their
core lemma with the disp8 ones but are not instantiated separately. The file is part of the
default build, so it is a regression guard.

`#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]` for all 14 step lemmas
(12 `*_step`, `add_rr_step_flags`, `jcc_step_cc`), `jcc_cond_run`, `jcc_cond_total`, the
little-endian and `wr64` lemmas, `rflagsMerge_mask`, `addFlags_mask`, `gprGet?_insert_of_not_gpr` and the six `UserMode64`
preservation lemmas (`UserMode64.of_regs`, `UserMode64.with_mem` and the four shape lemmas) (`getLsbD_wbByte` uses only `propext, Quot.sound`). `not_written_ms_fault`
uses no axioms. The committed
Lean contains no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`
(checked with `grep -rnw`). `vendor/x86isa` and `scripts/postprocess_model.py` are not touched.

## Library (once-proved, shared by all forms)

| File | Content | Lines |
|---|---|---|
| `Monad.lean` | `run_bind`/`run_pure`/`run_map`/`readReg`/`writeReg`/`assert` run lemmas | 65 |
| `Mode.lean` | `UserMode64` facts: pinned registers, `ms`/`fault` clear, 64-bit mode, AC off | 66 |
| `Memory.lean` | `forIn` range induction, `rb_run`/`wb_run`, `memi`, canonical check | 134 |
| `Arith.lean` | canonical ⇔ toInt range, `bits_of_int`, `byteKey` = `memKey`, `add_to_iptr` | 84 |
| `Fetch.lean` | code-byte fetch, REX/opcode steps of the prefix scan | 97 |
| `Decode.lean` | `fde_rex_modrm_run` (REX+op+ModRM) and `fde_plain_run` (one opcode byte) | 114 |
| `Regs.lean` | `regOfIdx` (`BitVec 4` → `Reg64`), `gprSet`, `rgfi`/`write_rgfi` by a 16-way split, GPR read-through of non-GPR inserts | 78 |
| `Dispatch.lean` | opcode dispatch by `rfl` (0x01, 8B, 89, C3, E8, 0F, two-byte 80..8F) | 57 |
| `Common.lean` | operand size, rflags merge, `check_instruction_length`, `write_iptr`, segment choice | 129 |
| `Mem64.lean` | 1/4/8-byte `rme_size`/`rime_size`/`wme_size`/`wime_size`, stack pointer, signed `add_to_iptr` | 233 |
| `EffAddr.lean` | `[base+disp8]`, `[base+disp32]` effective address | 55 |
| `Frame.lean` | frame lemmas | 36 |
| **pass-1 total** | | **1142** |
| `Parity.lean` (pass 2) | `logcount_int n = bitCount n` by unfolding the `while` loop | 65 |
| `Flags.lean` (pass 2, round 1) | rflags single-bit read-after-write, `rflagsMerge_upd`; round 1: `getLsbD_updateSubrange'`, `StatusBit`, `rflagsMerge_mask` | 102 |
| `Sib.lean` (pass 2) | `fde_rex_modrm_sib_run` (REX+op+ModRM+SIB), `SibIndex`, SIB effective addresses with disp8/disp32 | 130 |
| `LittleEndian.lean` (round 1) | little-endian meaning of `rbAcc`/`wbByte`, `wr64` lookups | 127 |
| `Preserve.lean` (round 1) | `UserMode64` preservation by register-file shape | 70 |
| `Witness.lean` (round 1) | non-vacuity instances (test, not library), one two-step chain | 138 |

The pass-1 counts differ from the earlier version of this table (1072) because golf and the
round-1 line wrapping (100 columns) changed them; the figures above are current.

Line counts are non-blank, non-comment lines (`grep -cv '^\s*$\|^\s*--'`), so docstrings count.

## Measurements

The command was `/usr/bin/time -f "%U %S %M" timeout 900 lake env lean <file>`, run once per
file after `lake build KrakenRefinement`, on a 48-core host with 377 GB RAM. Each figure covers
the whole file, including about 0.34 s user and 1.62 GB to import the model
(`doc/evidence/probe-M/P0_import_only.lean`: 0.34 s user, 1 618 668 KB).

| Form file | Forms | user CPU s | sys s | peak RSS | hand-written lines (file) | lines per form |
|---|---|---|---|---|---|---|
| `Forms/Add.lean` | 1 | 1.13 | 0.35 | 1.69 GB | 87 | 87 |
| `Forms/MovLoad.lean` | 2 (shared core) | 0.71 | 0.34 | 1.68 GB | 111 | ~56 |
| `Forms/MovStore.lean` | 2 (shared core) | 0.67 | 0.33 | 1.68 GB | 92 | ~46 |
| `Forms/Jcc.lean` | 1 (+ totality, `ccHolds`, `jcc_step_cc`) | 1.99 | 0.36 | 1.75 GB | 116 | 116 |
| `Forms/Call.lean` | 1 | 0.56 | 0.32 | 1.67 GB | 52 | 52 |
| `Forms/Ret.lean` | 1 | 0.59 | 0.30 | 1.68 GB | 41 | 41 |
| `Forms/AddFlags.lean` (pass 2) | 1 (flags of `add`) | 1.11 | 0.34 | 1.71 GB | 125 | 125 (about 90 of them reusable for other `add`-family flags) |
| `Forms/MovLoadSib.lean` (pass 2) | 2 (shared core) | 0.76 | 0.35 | 1.69 GB | 123 | ~62 |
| `Forms/MovStoreSib.lean` (pass 2) | 2 (shared core) | 0.63 | 0.33 | 1.68 GB | 109 | ~55 |

Library and other files (user CPU s, one run each at round 1): Monad 0.50, Mode 0.92,
Memory 0.86, Arith 1.08, Fetch 1.04, Decode 2.28, Regs 3.42, Dispatch 2.12, Common 1.17,
Mem64 1.82, EffAddr 0.53, Frame 0.40, Parity 0.61, Flags 0.70, Sib 1.03, LittleEndian 4.79,
Preserve 0.45, Witness 2.87 (round 2, with the two-step chain; peak 1.73 GB). Every file in `Model/` peaks at most at 1.76 GB RSS. The whole
`Model/` tree (27 files, 2636 counted lines after round 2) takes 34.7 user CPU-s, about 9 s of which is the
repeated import. Raw figures: `/usr/bin/time` output per file, recorded in the round-1 defence.

## Go / no-go against the thresholds

| Threshold | Worst measured value | Verdict |
|---|---|---|
| ≤ 2 CPU-min per form | 1.99 CPU-s (`Jcc.lean`, including import and the 16-case `jcc_cond_run`) | met, with about 60× headroom |
| ≤ 8 GB per form | 1.75 GB (import alone is 1.62 GB) | met |
| ≤ 300 hand-written lines per form | 125 lines (`AddFlags.lean`) | met |

**Verdict: GO for model-side layer (a).** (Pass 1 listed PF as a caveat that blocks the flag
bridge. Pass 2 removed it; see Finding 1.) Round 1 moved two costs that the earlier verdict left
to layer (b) into the measured figures: the 16 condition codes (`ccHolds`, in `Jcc.lean`) and the
meaning of loaded/stored values (`LittleEndian.lean`, a once-proved library file of 4.8 CPU-s).

## Extrapolation to the ~73 leanXMSS forms (estimate, not measured)

- **CPU and memory.** Every form file in the pilot elaborates in 0.6 to 2.0 s at about 1.7 GB.
  If new forms resemble these, 73 forms cost roughly 73 × 1.5 s ≈ 2 CPU-min in total and stay
  well under 8 GB per file. The estimate assumes no new form needs a much larger case split than
  the 16-way register and condition splits already done.
- **Lines.** Forms reuse the library and need 41 to 125 lines each, or about 50 per form once a
  core lemma is shared between addressing variants. At 50 to 90 lines per form, 73 forms need
  roughly 3.7k to 6.6k lines. The library will also grow, by an estimated 1k to 2k lines, for
  accessors the pilot did not need (SIB addressing, also once on this list, was added in pass 2):
  - RIP-relative addressing.
  - 32-bit operand size with zero-extension.
  - imm8 and imm32 decoding.
  - `push` and `pop`.
  - Other `*_spec` flag functions.
- **Most likely to cost more than the pilot:** pass 1 named PF and SIB here. Pass 2 measured
  both. PF costs one library file (0.61 s, 65 lines) plus about 30 lines per flag spec. SIB costs
  one library file (1.03 s, 130 lines) plus a core of about 60 lines per opcode family.
  Neither changes the per-form figures materially. Measured, not extrapolated.

## Findings and tactics

1. **Superseded in pass 2: PF is NOT opaque on Lean v4.36.** The paragraphs below record the
   pass-1 belief. It was wrong for the toolchain in use. Since v4.36, `Lean.Loop.forIn` is
   defined through `repeatM` and has the unfolding lemma `Lean.Loop.forIn_eq_of_monadTail`
   (declared in `Init.Internal.Order.While`, re-exported by `Init`, so no import is needed) for every monad with `Lean.Order.MonadTail`, and `Id` has that
   instance. `Model/Parity.lean` uses it to prove `logcount_int_ofNat : logcount_int n = bitCount n`
   by strong induction on the loop variable (0.61 CPU-s). `Forms/AddFlags.lean` then proves all
   six `add` flags semantically (`addOut_flags`). There was no vendor edit and no axiom. The
   `decide` failure on `logcount_int 3 = 2` is still expected: `decide` does not use the
   unfolding lemma.

   Pass-1 text: **PF is opaque in the model (blocks the flag bridge).** `pf_spec64` calls `logcount_int`.
   The generator emits `logcount_int` as a `while` loop (`Loop.forIn`), which is partial and has
   no unfolding equation, so no lemma can evaluate it. An earlier session found that `decide`
   gets stuck on `logcount_int 3 = 2`. `add_rr_step` therefore states the output flags through
   `addOut a b f`, a pure term that copies the model's expressions, PF included. It proves the
   result as `addOut_fst : (addOut a b f).1 = a + b`. It does not prove CF, ZF, SF, OF or AF as
   standalone semantic BitVec facts.

   Relating the model's PF to Kraken's parity flag needs one of two things: replace
   `logcount_int` by a structural definition in `scripts/postprocess_model.py`, as a logged and
   counted edit, or add an axiom. The pilot does neither.
2. **Nested `(← …)` executes unconditionally.** Sail's `do` lifting hoists nested binds out of
   `&&`/`||` and `if`. So `rme_size`/`wme_size` read `seg_hidden_attrs` and run
   `address_aligned_p` even in 64-bit mode, `select_segment_register` runs
   `select_address_size`, and the two-byte decoder runs `select_address_size` with modr_m? false.
   The run lemmas must discharge these reads; `UserMode64` provides the pinned values.
3. **Dispatch by `rfl` is cheap but needs `maxRecDepth 4000`.** The lemmas `dispatch_8B`, `89`,
   `C3`, `E8` and `jcc` set it locally in `Model/Dispatch.lean`. Each costs about 0.1 CPU-s (see
   `probe-M/README.md`).
4. **Tactic pattern that worked.** Unfold one model function, then rewrite with `run_bind`
   together with the run lemmas of its callees, then `↓reduceIte` and the specific `BitVec.reduceBEq`
   facts. Close by `rfl`, or `cases … <;> rfl` when the goal is the identity on `Result`.
   - Explicit state arguments, `(σ := { σ with regs := R })`, are needed whenever a lemma is
     applied after a write. Otherwise `rw`/`simp` cannot unify the structure-update state.
   - Hypotheses passed to `simp` must not contain metavariables that a `by` block has to solve.
     Doing so made `whnf` time out at the default heartbeats. The fix is to give the arguments
     explicitly.
   - `generalize` on the `select_segment_register` result needs the exact `if` term written out.
5. **Hypothesis shape.**
   - Memory contents are given as `σ.mem[memKey (x + k)]? = some (f k)` for each byte.
   - Canonical addresses are given as `∀ k ≤ K, Canonical (x + k)`.
   - GPR values are given as `gprGet? σ.regs r = some v`.
   - For jcc, `jcc_step` takes the condition as the model term itself:
     `hcond : (jcc_cmovcc_setcc_spec op).run σ = .ok cond σ`. Round 1 added
     `jcc_cond_run`, which evaluates it to `ccHolds (op.setWidth 4) f`, an independent
     transcription of the SDM condition-code table, and `jcc_step_cc`, the step lemma with that
     value. Relating `ccHolds` to Kraken's condition codes is still layer (b).

## Not covered

- Fault paths. Only the success path is proved, under explicit canonical-address and byte-
  presence hypotheses.
- RIP-relative addressing and mod = 00 (no displacement; in SIB, base 0b101 means disp32 with no
  base) are not covered. SIB with disp8/disp32 is covered for `mov` load/store (pass 2) but is
  not wired into `add`/other forms.
- Operand sizes other than 64 bits.
- Semantic flags are proved for `add` only (pass 2). Other flag-setting forms need their own
  `*_spec` lemmas, which can reuse `Parity.lean`, `Flags.lean` and the CF/OF/AF patterns.
- The bridge to Kraken's state. `regOfIdx` uses Kraken's `Reg64` names, and `memKey`/`Canonical`
  come from `Statement/Defs.lean`, but no refinement statement is proved here.
- Lint: `lake env lean` on each `Model/` file gives 0 warnings (the 43 pass-1 warnings were
  removed by the golf pass), and no line exceeds 100 characters.
