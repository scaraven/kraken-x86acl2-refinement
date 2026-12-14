# Stage C2, batch B5 `Control`: `jmp rel`, `call r64`, `call [rip + e]`

Base `9d12214`, branch `stage-c2-control`. Check:
`timeout 3600 lake build KrakenRefinement.Sim.Forms.Control KrakenRefinement.Sim.Forms.Control.Sound`
-> `Build completed successfully (334 jobs).`

## What is proved

`KrakenRefinement/Sim/Forms/Control.lean` (namespace `KrakenRefinement.Sim.Control`):

```lean
def S_control (i : Instr) : Prop := JmpRel i ∨ CallReg i ∨ CallGot i
theorem instrSim_control : InstrSimFor Enc.enc S_control :=
  instrSim_or instrSim_jmpRel <| instrSim_or instrSim_callReg instrSim_callGot
```

`KrakenRefinement/Sim/Forms/Control/Classify.lean` (imports only `Kraken.X64.Semantics`): `jmpRelB`, `callRegB`,
`callGotB`, `controlB i := jmpRelB i || callRegB i || callGotB i`. `KrakenRefinement/Sim/Forms/Control/Sound.lean`:
`controlB_sound : controlB i = true → S_control i` (with one soundness lemma per form).

`#print axioms instrSim_control` = `[propext, Classical.choice, Quot.sound]`;
`#print axioms Classify.controlB_sound` = `[propext]`. No `sorry`, `admit`, `axiom`,
`native_decide`, `bv_decide`, `implemented_by` or `extern` in the new files.

## Forms proved

Every predicate is the one of `doc/evidence/stageC-plan.md` section 2, B5, with the same fixed
widths and operand kinds; registers, hints and values are universally quantified
(`InstrSimFor`).

| predicate | exact shape | instr. (census) | encodings covered (all hints) | model lemmas |
|---|---|---|---|---|
| `JmpRel` | `∃ aw w e, i = .regular aw w (.jmp (.rel e))` | 12 | `EB rel8`, `E9 rel32` (`enc_jmp_rel`: by the fit of the offset under `rel := .auto`, forced by `.short`/`.long`) | `jmp8_step`, `jmp32_step` |
| `CallReg` | `∃ aw r, i = .regular aw .W64 (.call (.reg (.low r .W64)))` | 12 | `FF /2` mod 11 (rax..rdi), `41 FF /2` mod 11 (r8..r15) (`enc_call_reg`; no hint changes it) | `call_ff_reg_step`, `call_ff_reg_rex_step` |
| `CallGot` | `∃ e, i = .regular .W64 .W64 (.call (.mem ⟨some .rip, none, e⟩))` | 11 | `FF 15 disp32` (`enc_call_got`; the only form `memMod` has for a rip base) | `call_ff_rip_step` |

Total 35 instructions, as the plan's B5 size.

### Census count test

`test/c2-control/ControlCount.lean`, run by `test/c2-control/run.sh LEANVM_FORMAL_DIR WORKDIR`
(the census project of `test/census/setup.sh` plus a symlink to `KrakenRefinement/Sim/Forms/Control/Classify.lean`; same
`signatures-x86_64.s`, sha256 `4cd020e3…`). All by `decide +kernel`, axioms `[propext]`:

* `control_count : programs.map (countInstrs controlB) = [1, 1, 6, 0, 3, 3, 3, 18]`
  (memcpy, memset, xmss_verify, keccak_f, Hasher::update, Hasher::finalize,
  LayerSignature::read, wots_leaf), `control_total : … .sum = 35`;
* per form: `jmpRelB` `[1, 1, 1, 0, 2, 0, 0, 7]` (12), `callRegB` `[0, 0, 0, 0, 1, 0, 2, 9]` (12),
  `callGotB` `[0, 0, 5, 0, 0, 3, 1, 2]` (11), the plan's 12 / 12 / 11;
* `control_new`: no instruction accepted by `controlB` is accepted by `pilotB || lib7B`
  (all eight counts 0), so the 35 are new against `S_pilot ∨ S_lib7`;
* `branch_count`: the corpus has 69 `jmp`/`call` instructions (classifier `branchB`, written in
  the test independently of the classifiers under test), and `branches_covered`: every one of
  them is accepted by `controlB || pilotB` (the other 34 are the pilot's `call rel`).

There is no difference from the plan's count.

The count test is not a Lake target of this repository (the programs come from leanVM's
`NativeRustcX64`, not a dependency), so the batch's `lake build` check does not run it; it moves
into the build when the corpus becomes a dependency (C3). A durable source for
`LEANVM_FORMAL_DIR` is leanVM commit `ae850bda` (PR #990 head) in the local leanVM clone, exported
without touching the checkout:

```
mkdir -p DIR && git -C /home/devops/leanEthereum/leanVM archive ae850bda formal | tar -x -C DIR
test/c2-control/run.sh DIR/formal WORKDIR
```

The export's `formal/` is a superset of the scratchpad copy `i2-branches/src990/formal` and agrees
with it on every common file (`diff -rq`), with `signatures-x86_64.s` sha256 `4cd020e3…`.

Measured: `run.sh` builds the project in 49 s wall; `lake env lean ControlCount.lean` takes
2.92 s user, peak RSS 1.86 GB.

## How the proofs go

* `jmp`: Kraken's step is `P ⟨dat, p.upper + e.interp p⟩` (`jmpRel_instrEffect`, `Iff.rfl`). The
  encoder's offset holds `(e.interp p).toInt` over the same range `p`, so the model's target
  `pc + len + signExtend offset` is Kraken's (`htgt` inside `instrSim_jmpRel`, for either offset
  width). The model runs `x86_near_jmp_op_en_d`, whose offset is the byte (or 4 bytes) read
  sign-extended to 64, truncated to 32 and sign-extended to 48 bits; `trunc_ext8`/`trunc_ext32`
  show this is the offset's signed value.
* `call r/m64`: `dispatch_FF_raw` states that opcode `FF` is the group-5 chain `grp5Chain`
  (transcribed from the model, checked by `rfl`), and `dispatch_FF_2` picks `/2`. One handler
  lemma after decode, `call_ff_exec_run`, is generic in the prefix length `L`, the prefix count,
  the REX byte, the ModRM/SIB bytes and the operand run (target and the number `n` of bytes after
  the ModRM byte). The register paths give it `operand_rm_reg8_run` (`n = 0`); the rip path gives
  it `effaddr_rip_at_run` with `L = 2` and `rme_size8_run` (`n = 4`).
* Kraken pushes the end of the instruction at `rsp - 8` after reading the target; so does the
  model (`x86_operand_from_modr_m_and_sib_bytes` runs before `read_sptr`), so `call rsp` and a
  stack window overlapping the GOT slot agree. The post-state step is `sim_call_post`
  (`KrakenRefinement/Sim/Forms/Control/Post.lean`), the tail of the pilot's `instrSim_call` factored out.
* The GOT slot: Kraken's `load` is under `require_access` and `Mem.loadInt`; `load64_all` gives
  its 8 bytes in Kraken's data memory, and `MemAgree.load` (from `R`) gives them in the model
  memory with canonical addresses. The stack window comes from `store64_all` the same way.
  So for `CallGot` the obligation is exercised only from states whose Kraken data memory holds
  the 8 GOT-slot bytes (otherwise the hypothesis `(instrEffect k i s.data).All …` is false, as
  `load64_all` shows, and the obligation is vacuous). No
  witness on a concrete Host shows such an `R`-related state; that the start relation maps the GOT
  into Kraken's data memory is an obligation of C3 (`userInit` / the start relation), not shown
  here.
* The three dispatch lemmas `dispatch_EB`, `dispatch_E9` (Jmp.lean) and `dispatch_FF_raw`
  (CallFF.lean) are `rfl` proofs under `set_option maxRecDepth 4000 in`, the value the pilot and
  library dispatch lemmas use (Model/Lib/Pop.lean, Model/Lib/MovImm.lean, Model/Forms/Jcc8.lean).

### `CanonSucc` and issue I-1a

Kraken does not check that a branch target is canonical (DESIGN §7, I-1a); the model faults on
a non-canonical target (`add_to_iptr` in `x86_near_jmp_op_en_d`, `canonical_address_p` in
`x86_call_ff_2_op_en_m`), as hardware does (#GP at the branch). The obligation's postcondition
`CanonSucc s'` makes this case vacuous: all three proofs use its first conjunct, the canonicity of
Kraken's successor pc, which is the branch target (`hC.1`), to discharge the model's check
(`htgt` of `jmp8_step`/`jmp32_step`/`call_ff_*_step`). They do not use the second conjunct (rsp):
the canonicity of the stack window `rsp - 8 .. rsp - 1` comes from its membership in Kraken's data
memory and `R`'s memory agreement, as in the pilot's `call`. So these forms are provable only
because of D-A (a); without `CanonSucc` the obligation is false for a non-canonical target, which
is I-1a itself, not a new finding.

## Forms not proved

None. All three B5 predicates are proved as stated in the plan.

## Findings

None new. The only disagreement met is I-1a (already recorded), handled by `CanonSucc` as above.

## Costs per file

`/usr/bin/time -f "%U %S %M" timeout 900 lake env lean <file>` after the build (imports from
`.olean`s; RSS includes about 1.6-1.7 GB for loading the imports). CPU = user + sys. Lines =
`grep -cv '^\s*$\|^\s*--'` (counts docstrings), `wc -l` in brackets.

| file | CPU s | peak RSS MB | lines [total] |
|---|---|---|---|
| Model/Forms/Control/Jmp.lean | 1.51 | 1675 | 116 [128] |
| Model/Forms/Control/CallFF.lean | 2.00 | 1681 | 199 [214] |
| Model/Forms/Control.lean | 0.61 | 1631 | 7 [9] |
| Sim/Forms/Control/Post.lean | 1.66 | 1724 | 43 [50] |
| Sim/Forms/Control/JmpRel.lean (incl. one encode example) | 1.22 | 1682 | 122 [135] |
| Sim/Forms/Control/CallReg.lean (incl. one encode example) | 2.33 | 1776 | 94 [106] |
| Sim/Forms/Control/CallGot.lean (incl. one encode example) | 1.22 | 1685 | 102 [117] |
| Sim/Forms/Control.lean | 0.61 | 1663 | 14 [20] |
| Sim/Forms/Control/Classify.lean | 0.72 | 1580 | 22 [30] |
| Sim/Forms/Control/Sound.lean | 0.88 | 1690 | 21 [29] |

Total 12.8 CPU-s and 740 counted lines [838]. Every file is far under the 60 CPU-s limit.

## The exact `S_control`

```lean
def JmpRel (i : Instr) : Prop := ∃ aw w e, i = .regular aw w (.jmp (.rel e))
def CallReg (i : Instr) : Prop := ∃ aw r, i = .regular aw .W64 (.call (.reg (.low r .W64)))
def CallGot (i : Instr) : Prop := ∃ e, i = .regular .W64 .W64 (.call (.mem ⟨some .rip, none, e⟩))
def S_control (i : Instr) : Prop := JmpRel i ∨ CallReg i ∨ CallGot i
```
