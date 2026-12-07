# Pilot, layer (b): the Kraken bridge for the six pilot forms (Stage B2)

Base `b17cf89`, branch `stage-b2`. Check: `timeout 3600 lake build KrakenRefinement` -> `Build
completed successfully (307 jobs)`.

## What is proved

`KrakenRefinement/Sim/Pilot.lean`:

```lean
def S_pilot (i : Instr) : Prop := AddRR i ∨ MovLoad i ∨ MovStore i ∨ Jcc i ∨ Call i ∨ Ret i
theorem instrSim_pilot : InstrSimFor Enc.enc S_pilot
theorem stepSim_pilot : StepSimFor Enc.enc S_pilot          -- stepSim_of_instrSim instrSim_pilot
theorem refinement_pilot : RefinementFor Enc.enc S_pilot    -- refinement_of_stepSim
```

`#print axioms` of `stepSim_pilot`, `refinement_pilot`, `refinement_pilot_witness` and
`pilot_witness_run`: `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`,
`native_decide`, `bv_decide` or `implemented_by` in the diff. Statement/, Glue/ and Encoder/ are
unchanged. Model/ gets three new files and three import lines in `Model.lean`.

The six forms (`Sim/Forms/*.lean`) are:

| Predicate | Kraken instruction | Encodings covered (all hints) | Model lemmas used |
|---|---|---|---|
| `AddRR` | `add r64, r64` (any address size) | `REX.W 01 /r` and, under `swap`, `REX.W 03 /r` | `add_rr_step_flags`, `add_ge_rr_step` (new) |
| `MovLoad` | `mov r64, [b + e]`, aw = W64, no index | `REX.W 8B` with mod 00/01/10; SIB `24` for b = rsp/r12 | `mov_load_core`, `mov_load_sib_core` |
| `MovStore` | `mov [b + e], r64`, aw = W64, no index | `REX.W 89`, the same addressing modes | `mov_store_core`, `mov_store_sib_core` |
| `Jcc` | `jcc cc l`, any cc (16), any aw/w | `70+cc rel8` and `0F 80+cc rel32` | `jcc8_step` (new), `jcc_step_cc` |
| `Call` | `call (.rel e)`, any aw/w | `E8 rel32` | `call_step` |
| `Ret` | `ret`, any aw/w | `C3` | `ret_step` |

`StepSimFor` quantifies over every `hints`, so `S` cannot restrict the encoding. Every encoding the
encoder can emit for these instructions is therefore covered. That is why the three Model files
were added:
- `Model/Forms/AddGE.lean`: `03 /r` (swap) for add;
- `Model/Forms/MovDisp0.lean`: mod = 00 (zero displacement under `disp := .auto`), with and without SIB;
- `Model/Forms/Jcc8.lean`: `70+cc rel8`. The existing `jcc_step_cc` covered only rel32.

### Non-vacuity (`Sim/Witness.lean`)

The program is at 0x401000 under the default hint `{}`:

```
48 8b 44 24 08   mov rax, [rsp + 8]
48 01 d8         add rax, rbx
48 89 44 24 08   mov [rsp + 8], rax
74 06            jz l
e8 00 00 00 00   call (next)
c3               ret
                 l:
```

The following are proved:
- `pilot_progIn : ProgIn S_pilot Host.prog`;
- `pilot_encodable : Encodable Enc.enc (fun _ => {})`, with the bytes above from `pilot_encode`;
- `pilot_R c : R Enc.enc (fun _ => {}) krStart (xStart c)`. Here `krStart` has rsp = 0x7FFF_0000_1000, every other register 0, and 24 mapped zero bytes at rsp-8 .. rsp+15. `xStart c` is `userState c` with rsp and rip set, and the code and stack bytes in memory;
- `krStart_step1C : Eventually step1C (·.pc = 0x401005) krStart` (Kraken executes the load);
- `refinement_pilot_witness`: `refinement_pilot` instantiated at these states, with every hypothesis except the Kraken proof discharged;
- `pilot_witness_run`: the model run that results for `krStart_step1C`.

So every hypothesis of `refinement_pilot` holds together on one concrete program that uses all
six forms. Two hypotheses are satisfied by explicit states: `R`, and Kraken's `Eventually
step1C`. The witness runs only one Kraken step, not the whole program.

## Restriction table

The counts come from the leanXMSS assembly
`src990/formal/lean_sig_asm/rustc/asm/signatures-x86_64.s` (4,017 instructions, AT&T syntax). It
was classified by `stageB2/scratch/count.py` (`python3 -I count.py <file>`).

| Restriction in `S_pilot` | Why: the lemma that needs it | leanXMSS instructions it excludes |
|---|---|---|
| mov: address size W64 | Encoder emits `67` for aw = W32 (`Encoder/Core.lean:465`); `mov_load_core` / `mov_store_core` decode no `67` prefix | 0 (no 32-bit addressing in the file) |
| mov: no index register | `memOperand` (Bridge/Mov) evaluates the model's `x86_effective_addr` run only for SIB index = 100 (none). `mov_*_core` and `mov_*_sib_core` take a general effective-address run (`hea`), so lifting this needs a new `memOperand` case (index × scale through `x86_effective_addr_from_sib`), not new step lemmas | 65 (41 loads, 24 stores) |
| mov: base is a register (no `rip`, no absolute) | Kraken's `AddrExpr` base must be `.reg b` in `MovLoad`/`MovStore`, and `memOperand` handles only that case. Rip-relative (mod 00, rm 101) and absolute (SIB base 101) also go through the same `hea` hypothesis, so they too need only a `memOperand` case | 29 (rip-relative loads) |
| mov and add: operand width 64 | Kraken side: `load64_all` / `store64_all` (8-byte `Mem.loadInt`/`storeInt`), `RegsAgree.set` writes a full GPR; model side: lemmas assume REX.W | 233 non-64-bit moves with memory (`movl` 65, `movb` 82, `movw` 6, `movzbl` 80); `addl`/`addb` are in the other-mnemonic row |
| add: register-register only | `add_rr_step_flags` / `add_ge_rr_step` are mod = 11 | 44 (`addq $imm` 42, memory 2) |
| call: `.rel` only | `call_step` is `E8 rel32`; indirect `call *` is `FF /2` with no model lemma | 83 (`callq *…`) |
| mov: register↔memory only | not a restriction of the pilot list (reg-reg and imm moves are other forms) | 385 (`movq reg,reg` 352, imm 33) |
| `PopToRsp` (statement-wide, not this stage) | `ProgIn` excludes it | n/a |

In S_pilot: 1,565 of 4,017 (39%). Of these, 786 are `movq` loads and 491 are `movq` stores with
base+disp, 104 are jcc, 94 are `addq r,r`, 81 are `callq` rel and 9 are `retq`. 1,613 instructions
have a mnemonic outside the pilot entirely (`xorq` 482, `leaq` 220, `movl` reg forms, ...).
Caveat: `callq foo@PLT` is counted as `.rel`. That assumes Kraken's parser turns a PLT call into
`.call (.rel (.label …))`, which this stage did not check.

## Costs

Method: `/usr/bin/time -f "%U %S %M" timeout 900 lake env lean <file>`, run on each file after a
full build, so imports come from `.olean`s. CPU = user + sys. RSS is the peak of the whole
process, so it includes about 1.69 GB for loading the imports: `Pilot.lean`, which only combines
the six obligations, peaks at 1.69 GB. Lines = `grep -cv '^\s*$\|^\s*--'`, which counts
docstrings. Total lines (`wc -l`) are in brackets.

| File | Layer | CPU s | peak RSS MB | lines [total] |
|---|---|---|---|---|
| Model/Forms/AddGE.lean | (a) addition | 1.1 | 1701 | 85 [94] |
| Model/Forms/MovDisp0.lean | (a) addition | 0.9 | 1692 | 121 [133] |
| Model/Forms/Jcc8.lean | (a) addition | 3.2 | 1790 | 82 [91] |
| Sim/Bridge/Basic.lean | library | 0.8 | 1701 | 71 [90] |
| Sim/Bridge/Regs.lean | library | 13.0 | 1732 | 56 [77] |
| Sim/Bridge/Flags.lean | library | 2.7 | 1854 | 121 [143] |
| Sim/Bridge/Mem.lean | library | 4.9 | 1823 | 225 [259] |
| Sim/Bridge/Mov.lean | library (mem operand) | 10.6 | 2136 | 327 [358] |
| Sim/Forms/Add.lean | form | 2.3 | 1864 | 121 [138] |
| Sim/Forms/MovLoad.lean | form | 0.9 | 1712 | 83 [95] |
| Sim/Forms/MovStore.lean | form | 1.8 | 1787 | 81 [90] |
| Sim/Forms/Jcc.lean | form | 1.5 | 1728 | 138 [153] |
| Sim/Forms/Call.lean | form | 1.0 | 1709 | 96 [106] |
| Sim/Forms/Ret.lean | form | 0.8 | 1708 | 67 [76] |
| Sim/Pilot.lean | assembly | 0.7 | 1695 | 26 [34] |
| Sim/Witness.lean | non-vacuity | 2.3 | 1781 | 276 [322] |

Per form (marginal layer (b) file, plus any Model addition the form needed):

| Form | CPU s | lines |
|---|---|---|
| add r64,r64 | 2.3 + 1.1 | 121 + 85 |
| mov load | 0.9 (+0.9 shared MovDisp0) | 83 (+121 shared) |
| mov store | 1.8 (shares MovDisp0) | 81 |
| jcc | 1.5 + 3.2 | 138 + 82 |
| call rel32 | 1.0 | 96 |
| ret | 0.8 | 67 |

Against D-G's proposed thresholds (≤ 2 CPU-min, ≤ 8 GB, ≤ 300 lines per form, measured on the
last two forms): the last two forms (call, ret) cost 1.0 s / 0.8 s, 1.7 GB, and 96 / 67 lines.
The worst form is add, at 3.4 s and 206 lines including its Model addition. These numbers cover
layer (b) and the Model additions only. The existing Model lemmas (layer (a), Stage B1) are not
re-measured here. The once-proved library costs 32 CPU-s and 800 lines.

## Extrapolation to ~73 forms

The per-form recipe below is mechanical once a form's operand bridge exists. The pilot spread was
67-138 lines and 0.8-2.3 CPU-s per form file.

- **Per-form files:** 73 × ~100 lines ≈ 7,300 lines and 73 × ~1.5 s ≈ 2 CPU-min of
  elaboration (parallel).
- **New library pieces** (estimates, not measured):
  - indexed SIB operand (a `memOperand` case with index and scale; the model step lemmas already take a general effective address): ~200 lines;
  - rip-relative operand (a `memOperand` case): ~150 lines;
  - immediate operands (imm8/imm32, sign-extension; `signExtend_ofInt` and `rbAcc_leBytes` already exist): ~100 lines;
  - sub-64-bit register writes (`set32` zero-extends, `set8`/`set16` merge) and 1/2/4-byte `loadN_all`/`storeN_all`: ~300 lines;
  - per ALU operation, a flags lemma like `FlagsAgree.add` for sub/cmp/and/or/xor/test/shifts/rotates: 40-80 lines each, ~600 lines.

  Library total: ~1,500 lines.
- **Model additions** (layer (a)): one per encoding the encoder can emit that Stage B1 did not
  cover. In the pilot that was 3 files for 6 forms, ~100 lines each. Most of the 73 forms will
  hit this, because hints are universal and every alternative encoding (swap, short/long
  immediates, accumulator forms, disp0) needs a lemma. This is the least certain term, at
  roughly 50-100 lines per form.

Total estimate: about 9,000-16,000 hand-written lines and well under 10 CPU-min. Proof
elaboration is not the bottleneck. The bottleneck is the line count of the encoder case analysis
(`enc_*` lemmas, one `by_cases` per fit condition) and the Model additions.

## The reusable bridge library (for Stage C)

| Lemma | File | Use |
|---|---|---|
| `fetch` | Bridge/Basic | from `R`, `Encodable`, `prog[k]? = some (.instr i)`, `s.pc = addrOf k`: the bytes `bs` with `Enc.enc.encode … = some bs`, `bs.length = instrSize k`, each byte in `σ.mem`, and each byte address canonical |
| `runN_one` | Bridge/Basic | a model step `run σ = .ok () σ'` gives `runN 1 σ = some σ'` |
| `R.of_regs`, `frame_of_regs` | Bridge/Basic | `R` and `Frame` after a step that changes only registers and flags |
| `R.of_store`, `frame_of_store`, `sameDom_store` | Bridge/Mem | the same after an 8-byte store inside `dmem` |
| `toBitVec_add_ofNat`, `add_ofNat_add_ofNat` | Bridge/Basic | Int64/BitVec pc arithmetic |
| `RegsAgree.set`, `RegsAgree.keep` | Bridge/Regs | GPR agreement after `gprSet`/`insert .rip`, or with registers unchanged |
| `get_low64`, `set_low64`, `get64_set64_self/ne`, `gprGet?_insert_rip/rflags`, `get?_zmms_gprSet`, `regOfIdx_ofNat_regNum` | Bridge/Regs | register-file rewriting |
| `FlagsAgree.keep`, `FlagsAgree.add`, `addFlags_bits`, `pf_eq` | Bridge/Flags | flag agreement when unchanged, or after `add` |
| `ccHolds_ccNum` | Bridge/Flags | the model's condition test on the encoded nibble equals Kraken's `cc.interp status`, for all 16 conditions |
| `load64_all`, `store64_all` | Bridge/Mem | from Kraken's `Effects.All` through `require_access`: the 8 bytes are mapped, and the continuation |
| `MemAgree.load`, `MemAgree.store`, `CodeAt.store`, `mem_of_loadBytes` | Bridge/Mem | data bytes in the model memory, before and after a store |
| `rbAcc8_ofBytes`, `toBytes8_toBitVec`, `int_ofBytes_eq` | Bridge/Mem | the model's little-endian read/write equals Kraken's `Int.ofBytes`/`storeInt` |
| `MemShape`, `enc_mov_load`, `enc_mov_store` | Bridge/Mov | the three displacement encodings (with SIB for rsp/r12) |
| `memOperand` | Bridge/Mov | from a `MemShape` and the fetched bytes: the modrm byte and the model's effective-address run equals Kraken's `regs.get64 b + e.interp` |
| `krAddr`, `krAddr_eq` | Bridge/Mov | Kraken's `AddrExpr.interp` for `[b + e]` as BitVec |
| `rbAcc_leBytes`, `signExtend_ofInt`, `leBytes_one`, `int64_toBitVec` | Bridge/Mov | encoded immediates and displacements read back by the model |
| `modrm_mod/reg/rm/sib`, `rex_bounds`, `rex_eq` | Bridge/Mov, Forms/Add | field extraction from the encoder's REX/ModRM/SIB bytes |
| `rel_target` | Forms/Jcc | a pc-relative target read back by the model is the label |

**Per-form recipe** (each pilot file follows it):
1. `def F (i : Instr) : Prop := ∃ fields, i = …`. Leave every field the encoder and Kraken ignore unconstrained.
2. `F_instrEffect`: Kraken's `instrEffect k i dat` as explicit continuations, by `Iff.rfl`. Use `rw [← get_low64]` first if Kraken reads `.low r .W64`.
3. `enc_F`: from `Enc.encode L a n h i = some bs`, derive `n = bs.length` and the byte shapes. Unfold `encode/encodeAt/operationForms/lits`. Use `by_cases` on each `Enc.inS` fit condition at its concrete offset (`a + 2`, `a + 6`, …), and `cases` on the hint fields that matter. Then `simp [Enc.firstFit, Enc.resolve, Enc.Piece.len] at he; obtain ⟨rfl, rfl⟩ := he`. If the value depends on `bs.length`, keep `ConstExpr.interp` folded.
4. `instrSim_F : InstrSimFor Enc.enc F`:
   - intro, then `fetch`, then `enc_F`;
   - if the displacement value mentions `bs.length`, `generalize … = v` before `rcases`;
   - rewrite the Kraken hypothesis with `F_instrEffect`, and peel memory with `load64_all`/`store64_all`;
   - obtain the model step from the model lemma, with byte facts from `fetch` and register facts from `hR.regs`;
   - build `R` with `R.of_regs`/`R.of_store`, `Frame` with `frame_of_*`, and `SameDom` by `Iff.rfl` or `sameDom_store`. Canonicity of the new pc and rsp comes from `CanonSucc` (`hC`).
5. Add `F` to `S` with `instrSim_or`.

## Counterexamples to Statement definitions

None found. No Statement definition was in the way. Every obligation was provable as stated, and
the non-vacuity witness shows the hypotheses are jointly satisfiable.
