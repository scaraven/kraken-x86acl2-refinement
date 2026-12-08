import KrakenRefinement.Programs.ProgInXmss
import KrakenRefinement.Programs.Start
import KrakenRefinement.Programs.I2
import KrakenRefinement.Sim.Xmss

/-!
# The headline: Kraken's x86-64 semantics is sound for the leanXMSS programs

Kraken (the kevaundray fork the leanXMSS proofs use) and the x86isa model (regenerated through
Sail) are two independent descriptions of the same 64-bit user-mode machine. The theorems below
say: **whatever Kraken proves about a run of these programs also happens on the model.**

Concretely, `RefinementFor Enc.enc S_xmss` (`Statement/Main.lean`) reads: take a code layout
(`Host`), a source of the model's nondeterministic choices (`SailChoice`), a Kraken state `s`
and a model state `σ` related by `R` (same registers, flags, pc and data memory; the model's
memory holds the verified encoder's bytes of every instruction; the model is in 64-bit user
mode). If every instruction of the program is in `S_xmss` (`ProgIn`) and the encoder produces
bytes of exactly the layout's sizes for every instruction (`Encodable`), then for every
postcondition `post` that Kraken proves is eventually reached (`Eventually step1C post s`), the
model runs `n` steps without fault to a state `σ'` that is again `R`-related to a Kraken state
`s'` satisfying `post`; on the way the model changes only the data memory and the tracked
registers and flags (`Frame`), and the data-memory domain is unchanged (`SameDom`).

* `headline`: that statement, for every host; `S_xmss` (`Sim/Xmss.lean`) is the union of the
  pilot set, the C1 library and the six C2 batches.
* `headline_six` and `headline_<p>Host`: the same with `ProgIn` and `Encodable` discharged, on
  the real vendored programs at their ELF layout: `sixHost` (memcpy, memset, keccak_f,
  Hasher::update, Hasher::finalize and LayerSignature::read in one host) and each function's own
  host. What is left is `R` at the start and Kraken's `Eventually`.
* `headline_start`: on the six D0 start states the remaining `R` premise is satisfiable, for
  every choice source with an inhabited state type, so the headline applies to the real entry
  states.
* `headline_i2`: xmss_verify and wots_leaf are in `S_xmss`, but no host that places them at
  their ELF addresses is `Encodable` (issue I-2), so the headline gives nothing for them.

Evidence, costs, the trusted base and the findings carried here: `doc/evidence/headline.md`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs

namespace KrakenRefinement

/-! ## The general statement -/

/-- Kraken's semantics refines the x86isa model on every program over `S_xmss`. -/
theorem headline : RefinementFor Enc.enc S_xmss := refinement_xmss

/-- `headline` at one host whose program is in `S_xmss` and which is `Encodable`. -/
theorem headline_at (H : Host) {hints : Nat → Enc.enc.Hint}
    (hp : ProgIn S_xmss (letI := H; Host.prog)) (he : @Encodable H Enc.enc hints) :
    letI := H
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc hints s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' :=
  fun s σ post hR hev => @headline H _ hints s σ post hp he hR hev

/-! ## The real programs at their ELF layout -/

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

/-! ## Non-vacuity: the real entry states -/

/-- On `sixHost`, each of the six D0 start states (`Programs/Start.lean`: the function's entry,
a stack with a return address, the GOT words, an argument buffer) has an `R`-partner, and the
headline applies to it. -/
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
nothing for these two programs at their ELF layout. -/
theorem headline_i2 :
    ProgIn S_xmss xmssVerifyFn.code ∧ ProgIn S_xmss wotsLeafFn.code ∧
    (¬ ∃ L : Layout, ∀ k i, xmssVerifyFn.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (xmssVerifyFn.codeBytes.getD k []).length) ∧
    (¬ ∃ L : Layout, ∀ k i, wotsLeafFn.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (wotsLeafFn.codeBytes.getD k []).length) ∧
    (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat),
      xmssVerifyFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 52) = 0x204b40 →
      ¬ Encodable Enc.enc hints) ∧
    (∀ [Host] (hints : Nat → Enc.enc.Hint) (off : Nat),
      wotsLeafFn.code.IsInfixAt Host.prog off → Host.addrOf (off + 447) = 0x2067f0 →
      ¬ Encodable Enc.enc hints) ∧
    (∀ hints, ¬ @Encodable (xmssVerifyFn.host xmssVerify_noWrap) Enc.enc hints) ∧
    (∀ hints, ¬ @Encodable (wotsLeafFn.host wotsLeaf_noWrap) Enc.enc hints) :=
  ⟨xmssVerify_progIn, wotsLeaf_progIn, xmssVerify_noLayout, wotsLeaf_noLayout,
    fun hints _ hin ha => xmssVerify_not_encodable hints hin ha,
    fun hints _ hin ha => wotsLeaf_not_encodable hints hin ha,
    xmssVerify_host_not_encodable, wotsLeaf_host_not_encodable⟩

end KrakenRefinement
