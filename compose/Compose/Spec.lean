import KrakenRefinement.Headline990.Step1
import Elf.X64.Basic

/-!
# A leanVM `Spec`, carried to the x86isa model

leanVM states each function's contract as `NativeRustcX64.Spec entry P Q`
(`formal/elf/Elf/X64/Basic.lean` at 3a2085219b): for every Kraken data state `m` with `P m`, Kraken's
own `step1` inevitably reaches the return address `retOf m` with RSP 8 above, in a state related to
`m` by `Q`. `spec_refines` composes that with `headline_990_ret`: on a host whose program is in
`S_xmss3a20`, `Encodable` and passes the lift's stack check, every model state `R`-related to the
Kraken state at `entry` runs `n` steps without fault to a model state `R`-related to a Kraken state
that satisfies the contract's postcondition, with the model's memory outside the Kraken domain and
its untracked registers unchanged (`Frame`), and the same data-memory domain (`SameDom`).

The lift's hypotheses on the start state are the only ones beyond `P`: `DomMargin m.dmem` (every
mapped byte in `[2^13, 2^47 - 2^12)`), a mapped `rsp` (implied by leanVM's `StackOk`,
`rsp_mem_of_stackOk`, which every precondition here contains) and a canonical return address.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement KrakenRefinement.Lift KrakenRefinement.Programs3a20

namespace KrakenCompose

/-- leanVM's `StackOk m n` maps the 8 bytes at `rsp`, so `rsp` is a mapped address. -/
theorem rsp_mem_of_stackOk {m : MachineData} {n : Nat} (h : NativeRustcX64.StackOk m n) :
    KrakenRefinement.rspOf m ∈ m.dmem := by
  obtain ⟨-, -, hmap⟩ := h
  have hi := hmap n (by omega)
  rw [BitVec.sub_add_cancel] at hi
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [Std.ExtHashMap.get?_eq_getElem?] at hi)

/-- **A leanVM contract holds on the model.** For a host over `S_xmss3a20` that is `Encodable` and
passes the stack check: from a model state `σ` `R`-related to Kraken's `⟨m, entry⟩` with `P m`, the
lift's hypotheses on `m`, the model runs `n` steps without fault to `σ'`, `R`-related to a Kraken
state `s'` at the return address, RSP 8 above, with `Q m s'.data`. -/
theorem spec_refines [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {entry : Int64}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : NativeRustcX64.Spec entry P Q)
    (hp : ProgIn S_xmss3a20 Host.prog) (he : Encodable Enc.enc hints)
    (hst : StackDiscipline Host.prog)
    {m : MachineData} {σ : XState} (hP : P m) (hrsp : KrakenRefinement.rspOf m ∈ m.dmem)
    (hm : DomMargin m.dmem) (hr : Canonical (NativeRustcX64.retOf m).toBitVec)
    (hR : R Enc.enc hints ⟨m, entry⟩ σ) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = NativeRustcX64.retOf m ∧
        NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf m + 8#64 ∧ Q m s'.data) ∧
      R Enc.enc hints s' σ' ∧ Frame ⟨m, entry⟩ σ σ' ∧ SameDom ⟨m, entry⟩ s' :=
  headline_990_ret (Q := Q m) hp he hst hm hrsp hr hR (hspec m hP)

end KrakenCompose
