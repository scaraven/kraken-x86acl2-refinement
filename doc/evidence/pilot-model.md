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
| `call rel32`, E8 | `call_step` | `Model/Forms/Call.lean` | `rip := pc+5+sext rel32`, `rsp := sp-8`, `mem := wr64 mem (sp-8) (pc+5)` |
| `ret`, C3 | `ret_step` | `Model/Forms/Ret.lean` | `rsp := sp+8`, `rip :=` 8 bytes at `sp` |
| `add r/m64, r64`, flags semantic (pass 2) | `add_rr_step_flags` (+ `addOut_flags`) | `Model/Forms/AddFlags.lean` | as `add_rr_step`, with `rflags := addFlags a b f` (CF PF AF ZF SF OF as Boolean conditions, below) |
| `mov r64, [base+index*scale+disp8]`, REX.W 8B, mod=01, SIB (pass 2) | `mov_load_sib_disp8_step` | `Model/Forms/MovLoadSib.lean` | dst GPR := 8 bytes at `base + (idx <<< scale) + sext d`, `rip := pc+5` |
| `mov r64, [base+index*scale+disp32]`, SIB (pass 2) | `mov_load_sib_disp32_step` | same | same with `sext disp32`, `rip := pc+8` |
| `mov [base+index*scale+disp8], r64`, REX.W 89, SIB (pass 2) | `mov_store_sib_disp8_step` | `Model/Forms/MovStoreSib.lean` | `mem := wr64 mem ea v`, `rip := pc+5` |
| `mov [base+index*scale+disp32], r64`, SIB (pass 2) | `mov_store_sib_disp32_step` | same | `mem := wr64 mem ea v`, `rip := pc+8` |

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

`#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]` for all eight step
lemmas, `addOut_fst` and `frame_rip_gpr`. `not_written_ms_fault` uses no axioms. The committed
Lean contains no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`
(checked with `grep -rnw`). `vendor/x86isa` and `scripts/postprocess_model.py` are not touched.

## Library (once-proved, shared by all forms)

| File | Content | Lines |
|---|---|---|
| `Monad.lean` | `run_bind`/`run_pure`/`readReg`/`writeReg`/`assert` run lemmas, map lemmas | 59 |
| `Mode.lean` | `UserMode64` facts: pinned registers, `ms`/`fault` clear, 64-bit mode, AC off | 62 |
| `Memory.lean` | `forIn` range induction, `rb_run`/`wb_run`, `memi`, canonical check | 129 |
| `Arith.lean` | canonical ⇔ toInt range, `bits_of_int`, `byteKey` = `memKey`, `add_to_iptr` | 67 |
| `Fetch.lean` | code-byte fetch, REX/opcode steps of the prefix scan | 85 |
| `Decode.lean` | `fde_rex_modrm_run` (REX+op+ModRM) and `fde_plain_run` (one opcode byte) | 104 |
| `Regs.lean` | `regOfIdx` (Fin16 → `Reg64`), `gprSet`, `rgfi`/`write_rgfi` by a 16-way split | 70 |
| `Dispatch.lean` | opcode dispatch by `rfl` (0x01, 8B, 89, C3, E8, 0F, two-byte 80..8F) | 56 |
| `Common.lean` | operand size, rflags merge, `check_instruction_length`, `write_iptr`, segment choice | 125 |
| `Mem64.lean` | 1/4/8-byte `rme_size`/`rime_size`/`wme_size`/`wime_size`, stack pointer, signed `add_to_iptr` | 216 |
| `EffAddr.lean` | `[base+disp8]`, `[base+disp32]` effective address | 63 |
| `Frame.lean` | frame lemmas | 36 |
| **total** | | **1072** |
| `Parity.lean` (pass 2) | `logcount_int n = bitCount n` by unfolding the `while` loop | 66 |
| `Flags.lean` (pass 2) | rflags single-bit field read-after-write, `rflagsMerge_upd` | 44 |
| `Sib.lean` (pass 2) | `fde_rex_modrm_sib_run` (REX+op+ModRM+SIB), `SibIndex`, SIB effective addresses with disp8/disp32 | 127 |

Line counts are non-blank, non-comment lines (`grep -cv '^\s*$\|^\s*--'`), so docstrings count.

## Measurements

The command was `/usr/bin/time -f "%U %S %M" timeout 900 lake env lean <file>`, run once per
file after `lake build KrakenRefinement`, on a 48-core host with 377 GB RAM. Each figure covers
the whole file, including about 0.34 s user and 1.62 GB to import the model
(`doc/evidence/probe-M/P0_import_only.lean`: 0.34 s user, 1 618 668 KB).

| Form file | Forms | user CPU s | sys s | peak RSS | hand-written lines (file) | lines per form |
|---|---|---|---|---|---|---|
| `Forms/Add.lean` | 1 | 1.11 | 0.34 | 1.69 GB | 82 | 82 |
| `Forms/MovLoad.lean` | 2 (shared core) | 0.85 | 0.32 | 1.68 GB | 111 | ~56 |
| `Forms/MovStore.lean` | 2 (shared core) | 0.75 | 0.35 | 1.68 GB | 95 | ~48 |
| `Forms/Jcc.lean` | 1 (+ totality) | 1.37 | 0.34 | 1.73 GB | 88 | 88 |
| `Forms/Call.lean` | 1 | 0.64 | 0.34 | 1.68 GB | 54 | 54 |
| `Forms/Ret.lean` | 1 | 0.53 | 0.34 | 1.68 GB | 41 | 41 |
| `Forms/AddFlags.lean` (pass 2) | 1 (flags of `add`) | 1.08 | 0.35 | 1.71 GB | 121 | 121 (about 90 of them reusable for other `add`-family flags) |
| `Forms/MovLoadSib.lean` (pass 2) | 2 (shared core) | 0.81 | 0.33 | 1.69 GB | 123 | ~62 |
| `Forms/MovStoreSib.lean` (pass 2) | 2 (shared core) | 0.72 | 0.34 | 1.68 GB | 105 | ~53 |

Pass 2 library files: Parity 0.63 s, Flags 0.51 s, Sib 1.05 s (user CPU), each at most 1.70 GB
peak RSS. Same method, one run each.

Library files: Monad 0.49 s, Mode 0.87, Memory 0.84, Arith 1.11, Fetch 0.99, Decode 2.30,
Regs 3.42, Dispatch 2.10, Common 1.13, Mem64 1.84, EffAddr 0.59, Frame 0.43 (user CPU s). The
peak RSS of every library file is at most 1.75 GB. The whole `Model/` tree takes about 21 user
CPU-s, about 6 s of which is the repeated import.

## Go / no-go against the thresholds

| Threshold | Worst measured value | Verdict |
|---|---|---|
| ≤ 2 CPU-min per form | 1.37 CPU-s (`Jcc.lean`, including import) | met, with about 90× headroom |
| ≤ 8 GB per form | 1.73 GB (import alone is 1.62 GB) | met |
| ≤ 300 hand-written lines per form | 88 lines (`Jcc.lean`) | met |

**Verdict: GO for model-side layer (a).** (Pass 1 listed PF as a caveat that blocks the flag
bridge. Pass 2 removed it; see Finding 1.)

## Extrapolation to the ~73 leanXMSS forms (estimate, not measured)

- **CPU and memory.** Every form file in the pilot elaborates in 0.5 to 1.4 s at about 1.7 GB.
  If new forms resemble these, 73 forms cost roughly 73 × 1.5 s ≈ 2 CPU-min in total and stay
  well under 8 GB per file. The estimate assumes no new form needs a much larger case split than
  the 16-way register and condition splits already done.
- **Lines.** Forms reuse the library and need 41 to 88 lines each, or about 50 per form once a
  core lemma is shared between addressing variants. At 50 to 90 lines per form, 73 forms need
  roughly 3.7k to 6.6k lines. The library will also grow, by an estimated 1k to 2k lines, for
  accessors the pilot did not need:
  - SIB addressing. Every `[rsp+disp]` operand needs a SIB byte, so this is likely common in
    leanXMSS.
  - RIP-relative addressing.
  - 32-bit operand size with zero-extension.
  - imm8 and imm32 decoding.
  - `push` and `pop`.
  - Other `*_spec` flag functions.
- **Most likely to cost more than the pilot:** pass 1 named PF and SIB here. Pass 2 measured
  both. PF costs one library file (0.63 s, 66 lines) plus about 30 lines per flag spec. SIB costs
  one library file (1.05 s, 127 lines) plus a core of about 60 lines per opcode family.
  Neither changes the per-form figures materially. Measured, not extrapolated.

## Findings and tactics

1. **Superseded in pass 2: PF is NOT opaque on Lean v4.36.** The paragraphs below record the
   pass-1 belief. It was wrong for the toolchain in use. Since v4.36, `Lean.Loop.forIn` is
   defined through `repeatM` and has the unfolding lemma `Lean.Loop.forIn_eq_of_monadTail`
   (`Init.Internal.Order.While`) for every monad with `Lean.Order.MonadTail`, and `Id` has that
   instance. `Model/Parity.lean` uses it to prove `logcount_int_ofNat : logcount_int n = bitCount n`
   by strong induction on the loop variable (0.63 CPU-s). `Forms/AddFlags.lean` then proves all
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
   - For jcc, the condition is the model term itself: `hcond : (jcc_cmovcc_setcc_spec op).run σ = .ok cond σ`.
     `jcc_cond_total` shows that such a `cond` always exists. Mapping each of the 16 conditions
     to Kraken's flag predicates is left to layer (b).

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
- 43 linter warnings remain in `Model/` (counted per file with `lake env lean`) (unused simp arguments, deprecated `dif_pos`/`dif_neg`
  names, unused `[SailChoice]`). None is an error.
