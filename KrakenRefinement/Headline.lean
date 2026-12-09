import KrakenRefinement.Programs.ProgInXmss
import KrakenRefinement.Programs.Start
import KrakenRefinement.Programs.I2
import KrakenRefinement.Sim.Xmss
import KrakenRefinement.Statement.RedZone

/-!
# The headline: Kraken's x86-64 semantics is sound for the leanXMSS programs

Kraken (the kevaundray fork the leanXMSS proofs use) and the x86isa model (regenerated through
Sail) are two independent descriptions of the same 64-bit user-mode machine. The theorems below
say: **whatever Kraken proves a run of these programs eventually reaches, with every step's
successor at a canonical pc and rsp, the model also reaches.**

Concretely, `RefinementFor Enc.enc S_xmss` (`Statement/Main.lean`) reads: take a code layout
(`Host`), a source of the model's nondeterministic choices (`SailChoice`), a Kraken state `s`
and a model state `σ` related by `R` (same registers, flags, pc and data memory; the model's
memory holds the verified encoder's bytes of every instruction; the model is in 64-bit user
mode). If every instruction of the program is in `S_xmss` and none is a `pop` into `rsp`
(`ProgIn`), and the encoder produces bytes of exactly the layout's sizes for every instruction
(`Encodable`), then for every postcondition `post` that Kraken proves is eventually reached under
`step1C` (`Eventually step1C post s`), the model runs `n` steps without fault to a state `σ'`
that is again `R`-related to a Kraken state `s'` satisfying `post`; on the way the model changes
only the data memory and the tracked registers and flags (`Frame`), and the data-memory domain is
unchanged (`SameDom`).

The premise is not Kraken's own `step1`: `step1C` is `step1` with every successor required to
have a canonical pc and rsp (`CanonSucc`, provisional decision D-A). Kraken itself does not check
this (issue I-1): it accepts a jump, call or return to a non-canonical target, where hardware
faults. The intended route from a leanVM proof `Eventually (step1 Host.exe Host.gotSlot) post s` to the
headline is `eventually_step1C_of_inv_until` (`Statement/Main.lean`), given an invariant that
implies canonical pc and rsp along the run. That route is exercised only on a concrete
three-instruction leaf (`Headline/Lift.lean`, the invariant being the run itself), not on a leanVM
proof (DESIGN §5.1 guard G4a, not delivered). The `pop` into `rsp` exclusion and the rsp half of
`CanonSucc` are model artefacts (x86isa checks rsp earlier than hardware, issue I-1b).

`headline` assumes nothing interrupts the program: no signal handler overwrites the stack below
the red zone between instructions, so it also covers a Kraken proof that keeps live data below
`rsp - 128` (Kraken #92). `headline_sig` is the variant with such an adversarial environment
(DESIGN §3.9), for every window size `W`, under the stronger Kraken premise `step1H W`.

* `headline`: that statement, for every host; `S_xmss` (`Sim/Xmss.lean`) is the union of the
  pilot set, the C1 library and the six C2 batches. `headline_sig`: the signal variant.
* `headline_six` and `headline_<p>Host`: the same with `ProgIn` and `Encodable` discharged, on
  the vendored leanVM programs at the layout of an ELF this project assembled and linked from
  leanVM's assembly text (LLVM 23.1.1 MC through rustc's `global_asm!`, `rust-lld --no-relax`,
  this project's own `_start` stub; `vendor/leanxmss/LeanXmssElf/PROVENANCE`). leanVM builds no
  such binary; that ELF is a stand-in, and the claim for a leanVM-produced binary (Claim E) is not
  made. Hosts: `sixHost` (memcpy, memset, keccak_f, Hasher::update, Hasher::finalize and
  LayerSignature::read in one host) and each function's own host. What is left is `R` at the
  start and `Eventually step1C`.
* `headline_start`: on six start states at the functions' entry addresses in that layout, the
  remaining `R` premise is satisfiable on `sixHost`, for every choice source with an inhabited
  state type. The states are synthetic (`Programs/Start.lean`): a stack with a return address,
  the two GOT words, a zeroed argument buffer and the ELF's `.rodata` (the Keccak round
  constants). They are not leanVM's preconditions, and no run of any of the six functions to
  its `ret` from them is proved; `memcpy_first_step` (`Headline/Witness.lean`) is one step.
  Satisfiability of `R` is shown on `sixHost` only, not on the single-function hosts.
* `headline_i2`: xmss_verify and wots_leaf are in `S_xmss`, but no host that places them at
  their ELF addresses is `Encodable` (issue I-2), so the headline gives nothing for them at
  that layout. They are 784 of the 1819 instructions, and xmss_verify is the entry point.

Evidence, costs, the trusted base and the findings carried here: `doc/evidence/headline.md`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs

namespace KrakenRefinement

/-! ## The general statement -/

/-- Kraken's semantics refines the x86isa model on every program over `S_xmss`. -/
theorem headline : RefinementFor Enc.enc S_xmss := refinement_xmss

/-- The signal variant (DESIGN §3.9, Kraken #92): `headline` assumes nothing interrupts the
program, so it also holds for a Kraken proof that keeps live data below the red zone. Here an
adversarial environment may overwrite the `W` bytes below `rsp - 128` before every Kraken step
(the first included) and after the last one; under the stronger Kraken premise
`Eventually (step1H W) (PostH W post)` the model reaches `post` for every such environment. -/
theorem headline_sig (W : Nat) : RefinementSigFor W Enc.enc S_xmss :=
  refinementSig_of_stepSim W Enc.enc S_xmss stepSim_xmss

/-- `headline` at one host whose program is in `S_xmss` and which is `Encodable`. -/
theorem headline_at (H : Host) {hints : Nat → Enc.enc.Hint}
    (hp : ProgIn S_xmss (letI := H; Host.prog)) (he : @Encodable H Enc.enc hints) :
    letI := H
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc hints s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' :=
  fun s σ post hR hev => @headline H _ hints s σ post hp he hR hev

/-! ## The vendored programs at the layout of the locally linked ELF -/

/-- The six `Encodable` programs in one host at their ELF addresses, default hints. -/
theorem headline_six :
    letI := sixHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at sixHost sixHost_progIn six_encodable

/-- memcpy in its own host. -/
theorem headline_memcpyHost :
    letI := memcpyHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at memcpyHost memcpyHost_progIn memcpy_encodable

/-- memset in its own host. -/
theorem headline_memsetHost :
    letI := memsetHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at memsetHost memsetHost_progIn memset_encodable

/-- keccak_f in its own host. -/
theorem headline_keccakFHost :
    letI := keccakFHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at keccakFHost keccakFHost_progIn keccakF_encodable

/-- Hasher::update in its own host (covers a run up to its first call: Kraken has no step at
the gap a call to another function lands on). -/
theorem headline_updateHost :
    letI := updateHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at updateHost updateHost_progIn update_encodable

/-- Hasher::finalize in its own host (up to its first call, as for update). -/
theorem headline_finalizeHost :
    letI := finalizeHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at finalizeHost finalizeHost_progIn finalize_encodable

/-- LayerSignature::read in its own host (up to its first call, as for update). -/
theorem headline_layerReadHost :
    letI := layerReadHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at layerReadHost layerReadHost_progIn layerRead_encodable

/-! ## Non-vacuity: synthetic start states at the entry addresses -/

/-- On `sixHost`, each of the six start states (`Programs/Start.lean`: the function's entry,
a stack with a return address, the GOT words, a zeroed argument buffer, `.rodata`) has an
`R`-partner, and the headline applies to it. The states are synthetic; no whole-function run
from them is proved here. -/
theorem headline_start [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := sixHost
    ∀ s ∈ [startMemcpy, startMemset, startKeccakF, startUpdate, startFinalize, startLayerRead],
      (∃ σ, R Enc.enc (fun _ => {}) s σ) ∧
      ∀ (σ : XState) (post : MachineState → Prop),
        R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
        ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
          Frame s σ σ' ∧ SameDom s s' := by
  intro s hs
  refine ⟨?_, fun σ post => headline_six s σ post⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := start_R hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-! ## The gap: xmss_verify and wots_leaf (issue I-2) -/

/-- xmss_verify and wots_leaf are in `S_xmss`, but each has an empty `.nopalign 16` at its ELF
address (directive 52 at `0x204b40`, directive 447 at `0x2067f0`): no `Layout` gives every
instruction its ELF size, and no host that contains the program and puts that directive at its
ELF address is `Encodable`, for any hints. `ElfFn.host` is such a host. So `headline` gives
nothing for these two programs at their ELF layout. With the directive erased (not leanVM's
program) both are `Encodable` (`xmssVerifyDropped_encodable`, `wotsLeafDropped_encodable`). -/
theorem headline_i2 :
    ProgIn S_xmss xmssVerifyFn.code ∧ ProgIn S_xmss wotsLeafFn.code ∧
    (¬ ∃ L : Kraken.Layout xmssVerifyFn.code,
      ∀ k i, xmssVerifyFn.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (xmssVerifyFn.codeBytes.getD k []).length) ∧
    (¬ ∃ L : Kraken.Layout wotsLeafFn.code,
      ∀ k i, wotsLeafFn.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (wotsLeafFn.codeBytes.getD k []).length) ∧
    (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat),
      xmssVerifyFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 52) = 0x204b40 →
      ¬ Encodable Enc.enc hints) ∧
    (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat),
      wotsLeafFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 447) = 0x2067f0 →
      ¬ Encodable Enc.enc hints) ∧
    (∀ hints, ¬ @Encodable (xmssVerifyFn.host xmssVerify_wf) Enc.enc hints) ∧
    (∀ hints, ¬ @Encodable (wotsLeafFn.host wotsLeaf_wf) Enc.enc hints) :=
  ⟨xmssVerify_progIn, wotsLeaf_progIn, xmssVerify_noLayout, wotsLeaf_noLayout,
    fun hints _ hin ha => xmssVerify_not_encodable hints hin ha,
    fun hints _ hin ha => wotsLeaf_not_encodable hints hin ha,
    xmssVerify_host_not_encodable, wotsLeaf_host_not_encodable⟩

end KrakenRefinement
