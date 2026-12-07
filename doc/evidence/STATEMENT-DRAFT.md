# STATEMENT-DRAFT: the design's sketches as compiling Lean

Package: `/home/devops/riscv-fuzz/kraken-refinement` (Lean v4.36.0, Kraken fork 6930e39c, vendored model).
New files (nothing else touched apart from one import line in `KrakenRefinement.lean`):

| file | content |
|---|---|
| `KrakenRefinement/Statement.lean` | aggregator, imported by `KrakenRefinement.lean` |
| `KrakenRefinement/Statement/Defs.lean` | XState, xstep, runN, memKey, Canonical, rspOf, CanonSucc, SameDom, PopToRsp, ProgIn, step1C, EncCtx, Encoder, ctxAt, codeBytes, byteAddr, CodeFits, Encodable, CodeConsistent, CodeDisjoint, gpr, gprGet?, zmmVec, tracked/Tracked, flagMask, csAttr, userInitVal, Pinned, UserMode64, RegsAgree, FlagsAgree, PcAgree, MemAgree, CodeAt, R, Frame |
| `KrakenRefinement/Statement/MemSpec.lean` | Region, MemSpec, toDMem, toXMem, get?, WF, AllCanonical; memKey_inj, getElem?_toDMem(_pairs), getElem?_toXMem, memAgree (F-1) |
| `KrakenRefinement/Statement/Main.lean` | StepSimFor, RefinementFor, RDeterminesStatement, Step1ConjStatement, RTotalStatement; proofs |
| `KrakenRefinement/Statement/UserInit.lean` | allRegisters, regsOf, userInitRegs, userState; userMode64_userState, csAttr_eq |
| `KrakenRefinement/Statement/Witness.lean` | leaf Host and `leaf_eventually_step1C`; `pop %rsp` exhibit |

Model probe (not part of the package): `<run>/stmt-work/XPopRsp.lean`, output `<run>/stmt-work/XPopRsp.out`.

## What compiles, what is proved

`timeout 1800 lake build`: `Build completed successfully (195 jobs)`. No `sorry`, `admit`,
`native_decide` (grep over `KrakenRefinement/Statement/` finds only the word in a docstring).

Statements (all `def … : Prop`, no sorry needed):
- `StepSimFor (E : Encoder) (S : Instr → Prop)`: open (the M5/M6 work).
- `RefinementFor E S`: follows from `StepSimFor` (proved, below).
- `RDeterminesStatement E`: **proved** (`rDetermines`).
- `Step1ConjStatement`: **proved** (`step1_conj`).
- `RTotalStatement E`: open (stated with the fixes listed below).

Proved theorems:
- (a) `refinement_of_stepSim (E S) : StepSimFor E S → RefinementFor E S`: induction on
  `Eventually`, generalizing σ; uses `runN_trans`, `frame_refl` (needs rflags present, from
  `R.flags`), `frame_trans` (needs `SameDom` and uniqueness of the middle rflags), `sameDom_trans`.
  Confirms the design's claim that `SameDom` in the conclusion makes the composition work.
- (b) `rDetermines`: R + R + SameDom → equal states. Lemmas `reg64s_ext`, `zmmVec_inj`, `gprs_eq`,
  `zmms_eq`, `flags_eq`, `dmem_eq` (via `ExtHashMap.ext_getElem?`, `UInt8.toBitVec_inj`).
- (c) `Effects.all_and`, `Effects.all_imp`, `step1_conj`, and
  `eventually_step1C_of_inv`: from `Eventually (step1 Host.exe) post s` and an invariant `Inv` with
  `∀ s Q, Inv s → step1 Host.exe s Q → step1 Host.exe s (Inv ∧ CanonSucc)`, conclude
  `Eventually step1C post s`. This is E-2 (3): leanVM can keep its `Eventually step1` proofs and
  supply `CanonSucc` as a separate per-step invariant, instead of restating ~300 postconditions.
- (d) `Witness.leaf_eventually_step1C : Eventually step1C leafPost ⟨d0, 0x401000⟩` for the leaf
  `push %rbx; pop %rbx; ret` (bytes 53 5b c3, size 1 each, at 0x401000 under a concrete `Host`
  `leafHost` with a proved `addr_determines_offset`), from rsp = 0x7FFF_0000_1000, return
  address 0x401100 on the stack. `leafPost` = pc is 0x401100, rbx restored, rsp + 8. Proof is
  three `step1C` steps (`step_push`, `step_pop`, `step_ret`) with unfolded step equations and
  closed-form load lemmas (`load0..2`, through `getElem?_union` and Kraken's `get?_At`).
  Why this target: it is the smallest program that exercises all three things `CanonSucc` constrains
  (rsp moved down by push, moved up by pop and ret, and pc taken from loaded data by `ret`), and
  the shape of every leanVM leaf epilogue. A leanVM proof could not be reused directly, because
  leanVM is not a dependency of this package. Limits: concrete values (not parametric in rsp or
  rbx); the layout is hand-made, not ELF-derived; the same state has no `R`/`Encodable` witness yet
  (that is G2 on this leaf, the natural next step: MemSpec and userInitRegs are the parts it needs).
- (e) `userMode64_userState c : UserMode64 (userState c)` for every `[SailChoice]` and choice state
  `c`. Built as `regsOf userInitVal allRegisters` (fold of `ExtDHashMap.insert`) with the closed-form
  lemma `get?_regsOf`, proved once by induction. `csAttr_eq : csAttr = 0x2FA` by `decide`.
  **Kernel evaluation of the hash map does not work at all** (it is stuck, not slow):
  `example : userInitRegs.get? .app_view = some true := by decide +kernel` fails in 0.73 s wall,
  1.66 GB peak RSS (the import cost), with "Reduction got stuck at match userInitRegs.get? …";
  `by rfl` fails likewise. So §5.2's rule "no hashing in the kernel" is forced, not a speed
  choice; witnesses go through closed-form lemmas as done here and in `MemSpec`.
- Also: `memKey_inj` (memKey injective on canonical addresses), `MemSpec.getElem?_toDMem`
  (the first region containing `a` decides, under `WF`: no region longer than 2^64),
  `MemSpec.getElem?_toXMem`, `MemSpec.memAgree` (a region-built pair satisfies `MemAgree`).

## A-1 residual: `pop %rsp`

Still false with the current `CanonSucc`, now shown on both sides:
- Kraken: `Witness.popRsp_step1C : step1C ⟨dP, 0x401000⟩ (pc' = 0x401001 ∧ rsp' = 0x1000)`, with
  rsp = 0x0000_7FFF_FFFF_FFF8 and 0x1000 stored there. pc' and rsp' are canonical, so `CanonSucc`
  holds. `popRsp_intermediate_not_canonical : ¬ Canonical (rsp + 8)`.
- Model (executed, `<run>/stmt-work/XPopRsp.out`, harness of `issues/1-…/XRet.lean`):
  ```
  pop %rax, rsp=0x00007ffffffffff8 (control): ERROR model exception: Model error: :NON-CANONICAL-STACK-ADDRESS
  pop %rsp, rsp=0x1000, [rsp]=0x2000 (control): OK rsp=0000000000002000 rip=000000000021 ms_reg=false fault_reg=false
  pop %rsp, rsp=0x00007ffffffffff8, [rsp]=0x1000: ERROR model exception: Model error: :NON-CANONICAL-STACK-ADDRESS
  ```
  (old harness state: trivial choice source, round-0 mode setup.)

**Decision taken: exclude the form**, not change `CanonSucc`. `PopToRsp i` (any `pop` whose
register destination has base `rsp`, every width, so also `pop %sp`) is excluded inside `ProgIn`:
`ProgIn S p := ∀ k i, p[k]? = some (.instr i) → S i ∧ ¬ PopToRsp i`. Reason: the precise fix needs
the pre-state (`Canonical (rsp + w)`), which a successor-only `CanonSucc` cannot express; a
relational `CanonSucc s s'` that demands `Canonical (rsp s + 8)` on every step would add a
data-dependent obligation to every leanVM step for a form rustc does not emit. The design should
record that CanonSucc's sufficiency is a per-form obligation checked when a form enters
`targetForms` (as E suggested), and that this exclusion lives in `ProgIn`, so it applies for every `S`.

## Axioms

`<run>/stmt-work/Axioms.lean`, output `<run>/stmt-work/axioms.out`: all 35 theorems depend only on a
subset of `[propext, Classical.choice, Quot.sound]` (e.g. `refinement_of_stepSim`, `rDetermines`,
`step1_conj`, `eventually_step1C_of_inv`, `leaf_eventually_step1C`, `popRsp_step1C`,
`userMode64_userState`: all three; `memKey_inj`, `reg64s_ext`, `zmmVec_inj`, `leaf_sizeBefore`:
`[propext]`; `csAttr_eq`: `[propext, Quot.sound]`).

## Cost

Per module, `lake env lean` (wall / user / peak RSS; about 0.6 s and 1.66 GB of it is loading the imports):
Defs 1.00 s / 0.95 s / 1.69 GB; MemSpec 0.81 / 0.69 / 1.70 GB; Main 0.93 / 0.87 / 1.70 GB;
UserInit 1.28 / 1.01 / 1.71 GB; Witness 1.09 / 1.18 / 1.73 GB. Rebuilding all six new modules
with `lake build`: 4.8 s wall. No raised `maxHeartbeats`; one note: `rfl` against Kraken's step
must state operand reads exactly as Kraken does (`s.regs.get (.low .rbx .W64)`, not `get64 .rbx`),
otherwise the defeq check runs into the heartbeat limit (seen once, fixed by restating).

## Every place the design's sketch had to change (for the DESIGN.md sync)

1. **`R.regs` was ill-typed** (E-6). Now `gprGet? m : Reg64 → Option (BitVec 64)`, one clause per
   constructor (`m.get? .rax`, …), and `RegsAgree d σ := (∀ r, gprGet? σ.regs r = some (d.regs.get64 r)) ∧ σ.regs.get? .zmms = some (zmmVec d.zmms)`. `gpr : Reg64 → Register` is kept for documentation.
2. **Double instance binding** (E-6): definitions take `[Host]`/`[SailChoice]` as section variables;
   the five statements bind them only inside `∀ [Host] [SailChoice]`. No section variable is in
   scope at the statements.
3. **The encoder is an explicit parameter** `E : Encoder`, `structure Encoder where Hint : Type; encode : Labels → EncCtx Hint → Instr → Option (List UInt8)` (PROVISIONAL, §4.3). `hints : Nat → E.Hint`; `StepSimFor E S`, `RefinementFor E S`, `R E hints`, `Encodable E hints`, `codeBytes E hints k`. The `Labels` argument is the instance `Host` fixes (`inferInstance`).
4. **`Encodable` includes the length check** `bs.length = Host.layout.instrSize k` (§2.3's text said so; §3.1's sketch only had `isSome`), stated as `∃ bs, encode … = some bs ∧ bs.length = …`.
5. **UInt8 vs BitVec 8**: `CodeAt` and `MemAgree` compare `σ.mem[…]? = some b.toBitVec` (the sketch compared a `UInt8` with a `BitVec 8`).
6. **Binder types**: `∀ (k : Nat) (i : Instr), p[k]? = some (.instr i : Directive)` (otherwise `GetElem?` is stuck); likewise in `CodeFits`, `Encodable`.
7. **`ProgIn` carries the exclusion** `¬ PopToRsp i` (A-1, above).
8. **`userInit` is a dependent function** `userInitVal : (r : Register) → RegisterType r`, not a
   register map, so the specification contains no hash map. `UserMode64` pins
   `σ.regs.get? r = some (userInitVal r)` for `Pinned r`. `haltAddrReg := 0` (E-8c: it is Pinned
   and had no value). CS attributes `csAttr` built with the model's
   `_update_code_segment_descriptor_attributesbits_{r,msb_of_type,s,dpl,p,l}` = 0x2FA (proved).
   Other values as in the §3.3 table.
9. **`UserMode64` drops `∀ r, r ∈ σ.regs`**: every register is covered by `R.regs/zmms/flags/pc`,
   the Pinned clause, and the msrs and seg_hidden_bases clauses. `b[i]! = 0 ∀ i < 4` became four
   clauses `b[0] = 0 ∧ … ∧ b[3] = 0` with `b : Vector (BitVec 64) 6`.
10. **R is a structure over named clause definitions** `RegsAgree`, `FlagsAgree`, `PcAgree`,
    `MemAgree`, `CodeAt`, `CodeDisjoint`, `UserMode64`.
11. **`RTotalStatement` gained two hypotheses**: `CodeConsistent E hints` (E-5: overlapping code after
    wrap) and **`Nonempty SailChoice.src.α`** (new finding: `ChoiceSource.α` can be empty, and then
    no model state exists, so `R_total` as sketched is false for that source). `step_sim` is
    unaffected (vacuous for such a source).
12. **MemSpec (F-1)**: R's `dmem` clause stays pointwise over `ExtHashMap`; `MemSpec` is the witness
    builder, with `toDMem`/`toXMem` and the closed-form lemmas. Hypotheses: `MemSpec.WF` (each
    region ≤ 2^64 bytes) and `MemSpec.AllCanonical`. First region wins.
13. **Decidability**: `Canonical` and `CanonSucc` have `Decidable` instances (used by the witnesses).
14. **New lemma not in the design**: `eventually_step1C_of_inv` (cost route for D-A (a), E-2 (3)).
15. **addr32 (F-5)**: nothing in the statement excludes it, per settled decision 5. Address sizes W8
    and W16 have no 64-bit encoding, so they are excluded only through `Encodable` (an obligation on
    the eventual encoder: it must return `none`). The addr32 `rep` count-0 `undefined` is demonic in
    Kraken, so the statement needs no special case; the proof does. If the user narrows decision 5,
    add `address_size = .W64` to `ProgIn` next to `PopToRsp`.
16. Names: `xstep` calls `Out.Functions.x86_fetch_decode_execute`; `Tracked r` is `tracked r = true`
    with a `Bool` function (decidable); `flagMask = 0x0CD5` unchanged.
17. Not changed: `CanonSucc`, `step1C`, `SameDom`, `Frame`, `memKey`, `Canonical`, `PcAgree`,
    `FlagsAgree`, the StepSim/Refinement shapes (`∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R … ∧ Frame s σ σ' ∧ SameDom s s'`).
18. §2.7's progress sketch (`¬ step1 … (fun _ => False)`) is not in the code; E-6 is right that it
    should read `step1 Host.exe s (fun _ => True)`.

## Open (not done here)

- `StepSimFor` itself and `RTotalStatement`.
- An `R`, `ProgIn`, `Encodable` witness on the leaf's own state (G2 on a toy Host), which would show
  all hypotheses jointly satisfiable on one state. The parts are in place (`MemSpec.memAgree`,
  `get?_regsOf`); it needs an `R`-shaped register file (tracked registers inserted over
  `userInitRegs`) and a table encoder for 53/5b/c3.
- `Eventually step1C` on a corpus leaf in leanVM's own proof style (E-2 (1)); the lifting lemma
  (c) is the intended route.
