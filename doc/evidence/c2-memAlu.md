# Stage C2, batch B3 `MemAlu`: 64-bit memory `xor` and 64-bit `lea`

Base `9d12214`. Check: `timeout 3600 lake build KrakenRefinement.Sim.Forms.MemAlu
KrakenRefinement.Sim.Forms.MemAlu.Sound` -> `Build completed successfully (334 jobs).`

## What is proved

`KrakenRefinement/Sim/Forms/MemAlu.lean` (namespace `KrakenRefinement.Sim.MemAlu`):

```lean
def S_memAlu (i : Instr) : Prop := XorMR64 i ∨ XorRM64 i ∨ Lea64 i
theorem instrSim_memAlu : InstrSimFor Enc.enc S_memAlu :=
  instrSim_or instrSim_xorMR64 (instrSim_or instrSim_xorRM64 instrSim_lea64)
```

with the form predicates

```lean
def XorMR64 (i : Instr) : Prop :=
  ∃ r b e, i = .regular .W64 .W64 (.xor (.mem ⟨some (.reg b), none, e⟩)
    (.regOrMem (.reg (.low r .W64))))
def XorRM64BD (i : Instr) : Prop :=
  ∃ d b e, i = .regular .W64 .W64 (.xor (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))
def XorRM64BI (i : Instr) : Prop :=
  ∃ d b x s e, i = .regular .W64 .W64 (.xor (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)))
def XorRM64 (i : Instr) : Prop := XorRM64BD i ∨ XorRM64BI i
def Lea64BD (i : Instr) : Prop :=
  ∃ d b e, i = .regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), none, e⟩)
def Lea64BI (i : Instr) : Prop :=
  ∃ d b x s e, i = .regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), some ⟨x, s⟩, e⟩)
def Lea64 (i : Instr) : Prop := Lea64BD i ∨ Lea64BI i
```

These are the plan's shapes (`doc/evidence/stageC-plan.md`, section 2, B3) with `BD b e =
⟨some (.reg b), none, e⟩` and `BI b x s e = ⟨some (.reg b), some ⟨x, s⟩, e⟩`: address and
operation size W64, every register, scale, displacement expression and hint. Index `rsp` is not
excluded by the predicates; the encoder rejects it, so `Encodable` excludes it (`enc_memShapeIdx`,
as in the pilot's `enc_mov_load_idx`).

`#print axioms`: `instrSim_memAlu`, `instrSim_xorMR64`, `instrSim_xorRM64`, `instrSim_lea64`:
`[propext, Classical.choice, Quot.sound]`; `memAluB_sound`: `[propext]`. No `sorry`, `admit`,
`axiom`, `native_decide`, `bv_decide`, `implemented_by` or `extern` in the diff.

Classifier: `memAluB := xorMR64B i || xorRM64B i || lea64B i` (`Sim/Forms/MemAlu/Classify.lean`,
imports only `Kraken.X64.Semantics`), `memAluB_sound : memAluB i = true → S_memAlu i`
(`Sim/Forms/MemAlu/Sound.lean`).

| form | encodings covered (every hint) | census instructions |
|---|---|---|
| `XorMR64` | `REX.W(R,B) 31 /r`, mod 00 / 01 / 10, SIB `24` for base rsp/r12, no mod 00 for rbp/r13 (the pilot's `MemShape`) | 104 |
| `XorRM64` | `REX.W(R,B) 33 /r` with the same base+disp shapes; `REX.W(R,X,B) 33 /r` with r/m 100, SIB `s x b`, mod 00 / 01 / 10 (`MemShapeIdx`) | 23 + 2 = 25 |
| `Lea64` | `REX.W(R,B) 8d /r` base+disp, `REX.W(R,X,B) 8d /r` base+index, the same shapes | 67 + 6 = 73 |

Each form also has an encodable census instance checked by `decide +kernel` (three `example`s in
`Sim/Forms/MemAlu.lean`: `xor [rsp - 120], rax` = `48 31 44 24 88`, `xor rdi, [rsi + r15*1 - 8]`
= `4a 33 7c 3e f8`, `lea rbp, [rsp + 32]` = `48 8d 6c 24 20`).

## Census count (`test/c2-memAlu/`)

`MemAluCount.lean`, checked with `decide +kernel` in a copy of the C1 census project
(`test/census/setup.sh` layout plus a `MemAluClassify` library for the light classifier;
`run.sh` does the same from a leanVM checkout). `run.sh` was also run end to end on the
PR #990 `formal/` tree (`signatures-x86_64.s` sha256 `4cd020e3…`) into a fresh work directory:
101-job Lake build of the programs, encoder and classifiers, then the same three `[propext]`
lines, 4.88 s user, 2.34 GB peak for `MemAluCount.lean`, 54 s wall in all, exit 0. Program order: memcpy, memset, xmss_verify,
keccak_f, Hasher::update, Hasher::finalize, LayerSignature::read, wots_leaf.

| theorem | per program | total | plan |
|---|---|---|---|
| `memAlu_count` (`countInstrs memAluB`) | 0, 0, 31, 25, 20, 20, 11, 95 | 202 | 202 |
| `xorMR64_count` | 0, 0, 0, 2, 17, 17, 0, 68 | 104 | 104 |
| `xorRM64_count` | 0, 0, 2, 23, 0, 0, 0, 0 | 25 | 23 + 2 |
| `lea64_count` | 0, 0, 29, 0, 3, 3, 11, 27 | 73 | 67 + 6 |
| `memAlu_disjoint` (`memAluB && (pilotB || lib7B)`) | all 0 | 0 | none in `S_pilot ∨ S_lib7` |
| `lib7_memAlu_count` (`pilotB || lib7B || memAluB`) | 12, 12, 134, 438, 87, 67, 158, 411 | 1,319 | 1,117 + 202 |

No difference from the plan. The per-program numbers also agree with a count of the census rows
of `test/census/results/raw-llvm.tsv` by form key (the eight `xor`/`lea` keys of B3 grouped by
function). Axioms of the three `#print axioms` lines: `[propext]`. Cost: 4.9 s user, 2.33 GB peak
(`/usr/bin/time lake env lean MemAluCount.lean`). The gate can fail: changing the last entry of
`memAlu_count` to 94 makes the kernel reject the `decide` proof.

## New pieces (owned by B3)

| piece | file | used in |
|---|---|---|
| `alu_eg_mem_run`: E-G ALU handler with a memory `r/m` at size 8 (read 8 bytes at `ea`, spec run, write back at `ea`), generic in the ALU number `m ∉ {7, 8, 38}`, the decode length `L` and the SIB byte, reduced to `write_user_rflags; write_iptr` on the stored state | `Model/Forms/MemAlu/Core.lean` | `XorMR64` |
| `alu_ge_mem_run`: G-E ALU handler with a memory source, generic in `m`, `L`, SIB | same | `XorRM64` |
| `lea_mem_run`: `x86_lea` at size 8 with a memory operand, generic in `L`, SIB | same | `Lea64` |
| `dispatch_31_sib`, `dispatch_33_sib`: the library's `dispatch_31`/`dispatch_33` for any SIB byte (and any mod) | same | `XorMR64`, `XorRM64` |
| `enc_memShape`, `enc_memShapeIdx`: the pilot's `MemShape`/`MemShapeIdx` from any instruction whose `encodeAt` is `withModRM [] true (regCode r) (memMod .W64 h.disp m) [o] [[]]`, any opcode `o`; `enc_xor_mr`, `enc_xor_rm`, `enc_xor_rm_idx`, `enc_lea`, `enc_lea_idx` are instances by `rfl` | `Sim/Forms/MemAlu/Enc.lean` | all three |
| `sim_store_flags_rip`: `InstrSimFor` conclusion for a step that stores 8 bytes, writes rflags (`updFlags`) and rip, any choice state | `Sim/Forms/MemAlu/Post.lean` | `XorMR64` |
| `logic_gpr_finish`: the tail of a logic operation with a register destination (any result `v`, AF undefined), from the reduced model run and Kraken's outcome for every AF | `Sim/Forms/MemAlu/XorRM.lean` | `XorRM64` |

The model lemmas start after the decode (hypothesis `hdec`) and take the effective-address run as
a hypothesis (`hea`), so one lemma per handler serves the non-SIB form (`fde_rex_modrm_run`,
`L = 3`) and both SIB forms (`fde_rex_modrm_sib_run`, `L = 4`), with `memOperand` or
`memOperandIdx` supplying `hea`.

## Forms not proved, findings

None. Every B3 form is proved as specified. No disagreement between Kraken and the model was
found: for `xor` both leave AF undefined and clear CF/OF (Kraken: `undefined fun af`; the model:
`gpr_xor_spec_8` with `afMask`, the bit drawn from the choice source), and `lea` accesses no
memory on either side (no canonicity or mapping condition on the computed address).

## Costs

Method: `/usr/bin/time -f "%U %S %M" timeout 900 lake env lean <file>` after building the
imports; CPU = user + sys; peak RSS includes about 1.6 to 1.7 GB for loading the imports. Lines =
`grep -cv '^\s*$\|^\s*--'` (counts docstrings), total `wc -l` in brackets.

| file | CPU s | peak RSS MB | lines [total] |
|---|---|---|---|
| Model/Forms/MemAlu/Core.lean | 1.3 | 1677 | 185 [197] |
| Model/Forms/MemAlu.lean | 0.6 | 1633 | 7 [9] |
| Sim/Forms/MemAlu/Enc.lean | 5.1 | 1738 | 125 [138] |
| Sim/Forms/MemAlu/Post.lean | 1.6 | 1726 | 48 [55] |
| Sim/Forms/MemAlu/XorMR.lean | 5.0 | 1767 | 114 [123] |
| Sim/Forms/MemAlu/XorRM.lean | 1.3 | 1716 | 182 [200] |
| Sim/Forms/MemAlu/Lea.lean | 1.1 | 1691 | 105 [120] |
| Sim/Forms/MemAlu.lean (with 3 encode examples) | 0.7 | 1664 | 37 [48] |
| Sim/Forms/MemAlu/Classify.lean | 0.7 | 1582 | 25 [33] |
| Sim/Forms/MemAlu/Sound.lean | 1.0 | 1694 | 28 [32] |
| test/c2-memAlu/MemAluCount.lean (census project) | 5.3 | 2274 | 39 [56] |

Every file is far under the 60 CPU-s limit. Total for the batch: about 18 CPU-s and 856 lines
(955 total) in `KrakenRefinement/`.
