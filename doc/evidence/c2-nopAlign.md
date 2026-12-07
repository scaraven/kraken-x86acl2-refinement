# Stage C2, batch B6 `NopAlign`: alignment padding

Base `9d12214`. Check:
`timeout 3600 lake build KrakenRefinement.Sim.Forms.NopAlign KrakenRefinement.Sim.Forms.NopAlign.Sound`
-> `Build completed successfully (318 jobs).`

## What is proved

```lean
-- KrakenRefinement/Sim/Forms/NopAlign/Form.lean
def NopAlign (i : Instr) : Prop := ∃ aw w a, i = .regular aw w (.nopalign a none)
theorem instrSim_nopAlignForm : InstrSimFor Enc.enc NopAlign

-- KrakenRefinement/Sim/Forms/NopAlign.lean
def S_nopAlign (i : Instr) : Prop := NopAlign i
theorem instrSim_nopAlign : InstrSimFor Enc.enc S_nopAlign := instrSim_nopAlignForm

-- KrakenRefinement/Sim/Forms/NopAlign/Classify.lean (imports only Kraken.X64.Semantics)
def nopAlignB : Instr → Bool
  | .regular _ _ (.nopalign _ none) => true
  | _ => false

-- KrakenRefinement/Sim/Forms/NopAlign/Sound.lean
theorem nopAlignB_sound {i : Instr} (h : nopAlignB i = true) : S_nopAlign i
theorem nopAlignB_complete {i : Instr} (h : S_nopAlign i) : nopAlignB i = true
```

All declarations are in `KrakenRefinement.Sim.NopAlign` and `KrakenRefinement.Model.NopAlign`.
`S_nopAlign` has a single disjunct, so `instrSim_or` is not used.

`#print axioms instrSim_nopAlign`: `[propext, Classical.choice, Quot.sound]`;
`nopAlignB_sound`: `[propext]`. `test/c2-nopAlign/Check.lean` audits every constant of the
`{Sim,Model}.Forms.NopAlign*` modules: `NopAlign constants audited: 182; outside the standard
three: []`. No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`.

### Forms proved

| predicate | exact shape | census instr. | encodings covered (all hints) |
|---|---|---|---|
| `NopAlign` | `.regular aw w (.nopalign a none)`, `aw`, `w`, `a` free | 16 (14 non-empty) | `Enc.nops h.nops n` for every `n` and both `NopStyle`s: `n / m` NOPs of `m` bytes and one of `n % m` bytes (`m` = 10 or 11), i.e. every `Enc.nop1 1..11` |

The predicate is the plan's (stageC-plan.md, B6) exactly: width and operand kinds free, the fill
byte fixed to `none` (the plan's stated exception, issue I-4).

### Forms not proved

None of the plan's B6 forms. Out of the predicate by design (not attempted):
`.nopalign a (some p)` (issue I-4, `NopAlignFill` in `Statement/Align.lean`; `some 0x90` would
be provable but does not occur).

### Findings

None. No disagreement between Kraken and the model was met.

## How the proof goes

Kraken's step for `.nopalign` is `next s` (`nopalign_instrEffect`, `Iff.rfl`). The encoder's
bytes are `alignBytes h.nops addr a none = some (Enc.nops h.nops n)` (`enc_nopAlign`: some `m`
with `bs = Enc.nops h.nops m`; `Enc.length_nops` gives `m = instrSize k`).

Model side (new pieces, owned, in `Model/Forms/NopAlign/`):

* `Decode.lean`: the prefix-scan steps for `66` (operand size: written to `opr`) and `2E` (CS
  override: ignored in 64-bit mode, the prefix vector is unchanged), and
  `fde_legacy_plain_run`, the decode up to the one-byte dispatch for an opcode without ModRM
  after any prefix scan given as a hypothesis.
* `Prefix.lean`: the scans of the three prefixed strings `Enc.nop1` uses (`66`, `66 2E`,
  `66 66 2E`) to a concrete prefix vector (`pf66 op 1/2/3`); the unprefixed NOPs use the
  library's `fde_plain_run`.
* `Step.lean`: `dispatch_90` and `dispatch_1F` (by `rfl`, `maxRecDepth 4000` as for the other
  dispatch lemmas); `nop90_exec_run` (`x86_xchg` with opcode `90` and REX.B clear writes only
  `rip`); `nop1F_tail_run` (`x86_two_byte_nop`: effective address, length check, `rip`);
  `nop0F1F_exec_run` and `nop0F1F_sib_exec_run`, the two-byte decode of `0F 1F` without and
  with a SIB byte, for any position `L` of the `1F` byte and any prefix vector with `lck = 0`,
  `adr = 0` and the ModRM-present fact.
* `Nop1.lean`: the effective address of the five ModRM/SIB shapes (`00`, `40`, `44 00`, `80`,
  `84 00`: base `rax`, index `rax` scale 1, displacement 0, 8 or 32 bit) from the existing
  `effaddr_*` lemmas; `nop1_step_1` .. `nop1_step_11` and `nop1_step`: with the bytes of
  `Enc.nop1 n` at `pc`, one model step writes `rip := pc + n` and nothing else.
  `Nop1.lean` imports `KrakenRefinement.Encoder.Nops` (for `Enc.nop1`): the first `Model` file
  to import an `Encoder` module. `Encoder/Nops.lean` has no imports, so there is no cycle, but
  the C3 integrator will meet this new `Model -> Encoder` edge.
* `Loop.lean`: `nopList_run` (induction over a list of NOP lengths; a length 0 contributes no
  bytes and no step) and `nops_run` (`Enc.nops s n` as the list `[m, …, m, n % m]`):
  `∃ k, runN k σ = some { σ with regs := σ.regs.insert .rip (pc + n) }`.

The model step needs `rax` in the register file (the `0F 1F` memory forms read it for the
effective address, which they discard); `R` provides it (`hR.regs.1 .rax`). No memory is
accessed, so no data-memory hypothesis is needed.

The induction in `nopList_run` constructs `k` = number of NOPs (`n / m` plus one if `n % m ≠ 0`)
model steps; the theorems state only `∃ k`, not this count.
The empty padding (`n = 0`) needs no special case: `Encodable` gives `n = instrSize k ≥ 1`
anyway, and the loop lemma also holds for `n = 0` (zero steps).

## Census count

`test/c2-nopAlign/Count.lean`, run in a Lake project built by `test/c2-nopAlign/setup.sh`
(leanVM formal sources at PR #990 head, `signatures-x86_64.s` sha256 `4cd020e3…b1d0`, same as
`test/census`):

```
setup.sh <src990>/formal <WORKDIR> ; cd <WORKDIR>
timeout 1800 lake build Code EncCore      # 48 s wall
timeout 1200 lake env lean Count.lean     # 3.3 CPU-s, 2.30 GB
```

| theorem (`decide +kernel`) | statement | axioms |
|---|---|---|
| `nopAlign_count` | `programs.map (countInstrs nopAlignB) = [2, 2, 2, 1, 1, 0, 1, 7]` (16) | `[propext]` |
| `nopalign_all_count` | the same counts for every `.nopalign` (any fill): no fill byte in the corpus | `[propext]` |
| `nopAlign_disjoint` | no directive is in both `nopAlignB` and `pilotB \|\| lib7B` | `[propext]` |
| `lib7_nopAlign_count` | `pilotB \|\| lib7B \|\| nopAlignB` covers `[14, 14, 105, 414, 68, 47, 148, 323]` | `[propext]` |

Program order: memcpy, memset, xmss_verify, keccak_f, Hasher::update, Hasher::finalize,
LayerSignature::read, wots_leaf. The plan's instruction count for B6 is 16; the kernel count is
16, and per program it matches `test/census/results/raw-llvm.tsv` (rows with kind `nopalign`:
memcpy 2, memset 2, xmss_verify 2, keccak_f 1, update 1, finalize 0, read 1, wots_leaf 7; two
of them, xmss_verify index 52 and wots_leaf index 447, have size 0). No difference to explain.
A deliberately wrong count (`8` for wots_leaf) fails in the kernel.

## Costs

`/usr/bin/time -f "%U %S %M" timeout 900 lake env lean <file>` after building the imports.
CPU = user + sys; RSS includes about 1.6-1.7 GB for loading the imports. Lines =
`grep -cv '^\s*$\|^\s*--'` (docstrings included), total `wc -l` in brackets.

| file | CPU s | peak RSS MB | lines [total] |
|---|---|---|---|
| Model/Forms/NopAlign/Decode.lean | 1.4 | 1669 | 80 [89] |
| Model/Forms/NopAlign/Prefix.lean | 1.0 | 1659 | 66 [76] |
| Model/Forms/NopAlign/Step.lean | 1.2 | 1663 | 110 [122] |
| Model/Forms/NopAlign/Nop1.lean | 1.7 | 1698 | 218 [255] |
| Model/Forms/NopAlign/Loop.lean | 1.0 | 1661 | 112 [126] |
| Model/Forms/NopAlign.lean | 0.6 | 1630 | 6 [8] |
| Sim/Forms/NopAlign/Form.lean | 0.9 | 1671 | 64 [74] |
| Sim/Forms/NopAlign.lean | 0.6 | 1648 | 11 [17] |
| Sim/Forms/NopAlign/Classify.lean | 0.7 | 1578 | 11 [16] |
| Sim/Forms/NopAlign/Sound.lean | 0.8 | 1662 | 12 [17] |
| test/c2-nopAlign/Check.lean | 1.0 | 1674 | — |
| test/c2-nopAlign/Count.lean (census project) | 3.7 | 2247 | — |

Every file is far under the 60 CPU-s limit. Total for the batch's library and form files:
about 9.9 CPU-s and 690 counted lines.

## The exact `S_nopAlign`

```lean
def NopAlign (i : Instr) : Prop := ∃ aw w a, i = .regular aw w (.nopalign a none)
def S_nopAlign (i : Instr) : Prop := NopAlign i
```

## Limits

* No concrete model run is executed (no non-vacuity witness on a concrete `XState`); the
  obligation's premises are the same `R`/`Encodable`/Kraken premises as for every other form.
  `Check.lean` shows the encoder bytes on two census-like addresses (GNU 13 bytes, LLVM 15
  bytes) and that an aligned address encodes to nothing.
* `Enc.nops .gnu n` matches GNU as only up to 87 bytes (`Encoder/Nops.lean`); the proof is about
  the encoder's bytes, so this encoder-fidelity bound is unchanged by this batch.
