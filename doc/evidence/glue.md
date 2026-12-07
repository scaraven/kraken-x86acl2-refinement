# Program-level glue: `StepSimFor` from a per-instruction obligation

Modules: `KrakenRefinement/Glue/{Fetch,Reduction,Unfold,Witness}.lean` (imported by
`KrakenRefinement.Glue`). Every theorem in them depends only on `propext`, `Classical.choice` and
`Quot.sound` (56 theorems audited by walking the environment, as `stmt-work/AxiomsAll.lean` does).

## Main results

| Theorem | Statement |
|---|---|
| `stepSim_of_instrSim` | `InstrSimFor E S → StepSimFor E S` (the reduction; `StepSimFor` is the unchanged one from `Statement/Main.lean`) |
| `stepSim_iff_instrSimProg` | `StepSimFor E S ↔ InstrSimProgFor E S` (nothing is lost: `InstrSimProgFor` is the exact form) |
| `instrSimProg_of_instrSim` | `InstrSimFor E S → InstrSimProgFor E S` (`InstrSimFor` is sufficient but NOT shown necessary; it is proved for no non-empty `S` yet, and `InstrSimProgFor` is the fallback if a form needs whole-program facts) |
| `instrSim_mono`, `instrSim_or` | the obligation is monotone in `S` and closed under unions |
| `instrSim_empty`, `stepSim_empty` | both hold for `S = fun _ => False` (programs with labels and data only) |

## What a per-form prover must prove

```lean
def instrEffect [Host] (k : Nat) (i : Instr) (d : MachineData) : Effects :=
  i.interp d ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)  -- next
    (fun pc d' => .done ⟨d', pc⟩)                                            -- jmp

def InstrSimFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (k : Nat) (i : Instr) (s : MachineState)
    (σ : XState) (Q : MachineState → Prop),
    Host.prog[k]? = some (.instr i : Directive) → S i → ¬ PopToRsp i →
    s.pc = Host.addrOf k → Encodable E hints → R E hints s σ →
    (instrEffect k i s.data).All (fun s' => Q s' ∧ CanonSucc s') →
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'
```

So: one instruction `i ∈ S` at one directive index `k`, Kraken's pc at its address, `R`-related
states, and Kraken's demonic effect for `i` satisfying `Q ∧ CanonSucc` in every outcome. The
conclusion is the same five facts as `StepSimFor`. `n` is free: `.nopalign` padding (one model
step per NOP instruction the encoder emits; `instrSize_pos` makes the padding at least one byte)
needs `n ≠ 1`, and so may other forms whose model step count is not fixed (for example `rep`
string instructions, whose model step count is expected to depend on the count register; this is
not established here).
`CanonSucc` reaches the obligation inside the postcondition, as `step1C` puts it there.

The obligation does not mention the rest of the program beyond what `R` and `Encodable` already
say (`CodeAt`, `CodeDisjoint` and `CodeFits` quantify over all directives). In particular it does
not assume `ProgIn S Host.prog`, so results for different forms combine with `instrSim_or`, which
`StepSimFor` does not allow directly (a program using forms from `S` and `T` is in neither).

`InstrSimProgFor` is the variant that assumes `ProgIn S Host.prog` instead of `S i ∧ ¬ PopToRsp i`.
It is what `StepSimFor` restricted to one instruction says, hence the equivalence. The converse
for `InstrSimFor` itself is not proved: `StepSimFor E S` only speaks about programs whose every
instruction is in `S`, while `InstrSimFor E S` must handle instruction `k` inside a program that
also contains instructions outside `S`. Deriving it would need a "host surgery" lemma (replace the
other instructions by members of `S` without changing layout, labels, `Encodable` or `R`). No such
lemma is proved, and it need not exist: for a single-form `S` there may be no member of `S` that
encodes to the size the layout fixes for another directive.

## What the glue discharges (Kraken facts, read from the fork's code)

`Executable.step e s` interprets `e.directivesAtAddress s.pc`: the directives of the FIRST maximal
run whose start address is `s.pc` (`Kraken/Layout.lean`, `dropWhile` then `takeWhile`), in order,
each directive's `next` continuing with the following one at `pc + size`.

* `Host.addr_determines_offset` makes equal addresses have equal `sizeBefore`; hence every
  directive of a run except the last has size `0`, and at most one directive of positive size
  starts at each address (`Glue.eq_of_addrOf_eq`). The fork's `Host.directivesAtAddress_addrOf`
  gives `directivesAtAddress (addrOf k) = pre ++ [c]` with every `c ∈ pre` of size `0`.
* A size-`0` directive of `Host.exe` is inert (`Glue.inert_of_mem_exe`, from the fork's
  `inert_of_size_zero`): it is a label, an empty `byteArray` or `word 0`, never an `.instr`
  (`instrSize_pos`).
* **No directive of positive size starts at `s.pc`** (no directive at all, or only labels and empty
  data): the step is `ret s`, so `step1 Host.exe s P = P s`
  (`step1_eq_of_forall_size_eq_zero`). The glue concludes with `n = 0`, `σ' = σ`, `s' = s`; `R` is
  the hypothesis, `Frame` is `frame_refl`, `SameDom` is `Iff.rfl`, `Q s` is the first half of
  `step1C`.
* **A directive of positive size starts at `s.pc`**: it is the directive at some `k` with
  `Host.addrOf k = s.pc` (`Glue.exists_index_of_mem_directivesAtAddress`), and
  `step1 Host.exe s P` is its `Directive.interp` with the step's continuations
  (`step1_eq_directive`). Then:
  * `.instr i`: `step1 Host.exe s P = (instrEffect k i s.data).All P` (`step1_eq_instrEffect`);
    the obligation is applied, with `S i ∧ ¬ PopToRsp i` from `ProgIn`.
  * `.byteArray bs` with `bs` non-empty, `.word (m+1) e`: `.unimplemented`, so `step1` is `False`.
  * `.label`: size `0`, impossible here.

## Unfolding lemmas for per-form proofs

| Lemma | Use |
|---|---|
| `step1_eq_instrEffect hk hpc P : step1 Host.exe s P = (instrEffect k i s.data).All P` | from `Host.prog[k]? = some (.instr i)` and `s.pc = Host.addrOf k`; also the way to transfer existing `step1C` facts (see `Glue/Witness.lean`) |
| `instrEffect_regular_all` (`rfl`) | `(instrEffect k (.regular a w op) d).All P = (Operation.interp (address_size := .mk a) op ⟨A, A'⟩ d next jmp).All P` with `A = Host.addrOf k`, `A' = A + .ofNat (Host.layout.instrSize k)`, `next d' = .done ⟨d', A'⟩`, `jmp pc d' = .done ⟨d', pc⟩` (the `require_exec_access` wrapper of `Instr.interp` passes through `Effects.All`) |
| `instrEffect_avx_all` (`rfl`) | the same for `.avx` (no `jmp`) |
| `label_eq_addrOf hk hfirst : Labels.label l = Host.addrOf k` | `Host.prog[k]? = some (.label l)` and no earlier `.label l`. Under `Host`, `Labels` is `Executable.labels Host.exe Host.gotSlot`, which takes the FIRST matching directive |
| `label_eq_neg_one` | no `.label l` anywhere: it resolves to `-1` |
| `Effects.All_require_read_access`, `…_write_access` (Kraken, `@[ksimp]`) | the access checks inside `load`/`store` |

From there a per-form proof continues inside `Operation.interp` (operand `interp`,
`MachineData.load`/`store`, `ConstExpr.interp` for label operands, which is `Labels.label l` or
`Labels.gotSlot l = Host.gotSlot l`). Note that `rip`-relative operands use the range
`⟨A, A'⟩` passed as `p`, so the encoded instruction length must equal `Host.layout.instrSize k`,
which `Encodable` gives.

## Non-vacuity

* `stepSim_empty E : StepSimFor E (fun _ => False)`: the glue alone proves `StepSimFor` for
  programs without instructions. It does not show that `R` is satisfiable for such programs
  (that is `RTotalStatement`, still open).
* `Glue.Witness.{push,pop,ret}_instrEffect`: on the leaf `push %rbx; pop %rbx; ret` of
  `Statement/Witness.lean`, the obligation's Kraken hypothesis holds at directives 0, 1, 2 (via
  `step1_eq_instrEffect` from the `step1C` facts proved there), including a `jmp` continuation.
