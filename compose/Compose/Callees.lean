import Compose.Programs
import Compose.Spec

/-!
# leanVM's five callee contracts, on the x86isa model

For each x86-64 callee that leanVM proves a contract for at 3a2085219b (memcpy, memset, keccak_f,
`Hasher::update`, `Hasher::finalize`), `<f>_refines` composes leanVM's `<f>_spec` (instantiated at
`verifyHost`, the layout of the ELF leanVM's own recipe links, with the `Placed` facts of
`Compose.Programs`) with `spec_refines`: from any model state `σ` `R`-related to the Kraken state
at the function's entry whose data `m` satisfies leanVM's precondition, the lift's margin and a
canonical return address, the model runs `n` steps without fault to a state `R`-related to a
Kraken state at the return address, RSP 8 above, satisfying leanVM's postcondition.

`Hasher::update` and `Hasher::finalize` call memcpy, memset (through the GOT) and keccak_f;
leanVM's theorems take those callees' contracts as hypotheses, which `update_spec'` and
`finalize_spec'` discharge with `memcpy_spec`, `memset_spec` and `keccakF_spec` on the same host.

The host's side conditions are those of `KrakenRefinement`: `verifyHost_progIn` (`ProgIn
S_xmss3a20`), `verify_encodable` (`Encodable`, the encoder gives every instruction its ELF bytes)
and `stack_verifyHost` (the lift's stack check, by kernel evaluation). The precondition's `StackOk`
gives a mapped `rsp` (`rsp_mem_of_stackOk`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement KrakenRefinement.Lift KrakenRefinement.Programs3a20

namespace KrakenCompose

section
attribute [local instance] verifyHost

/-- leanVM's `Hasher::update` contract on `verifyHost`, its callees' contracts discharged. -/
theorem update_spec' : NativeRustcX64.Spec (label NativeRustcX64.Common.Update.entryLabel)
    NativeRustcX64.UpdatePre NativeRustcX64.UpdatePost :=
  NativeRustcX64.Hasher.Update.update_spec update_placed
    (NativeRustcX64.Mem.Memcpy.memcpy_spec memcpy_placed)
    (NativeRustcX64.keccakF_spec keccakF_placed)

/-- leanVM's `Hasher::finalize` contract on `verifyHost`, its callees' contracts discharged. -/
theorem finalize_spec' : NativeRustcX64.Spec (label NativeRustcX64.Common.Finalize.entryLabel)
    NativeRustcX64.FinalizePre NativeRustcX64.FinalizePost :=
  NativeRustcX64.Hasher.Finalize.finalize_spec finalize_placed
    (NativeRustcX64.Mem.Memcpy.memcpy_spec memcpy_placed)
    (NativeRustcX64.Mem.Memset.memset_spec memset_placed)
    (NativeRustcX64.keccakF_spec keccakF_placed)

/-- **memcpy(dst, src, n) on the model** (`verifyHost`, from leanVM's `memcpy_spec`). -/
theorem memcpy_refines [SailChoice] {m : MachineData} {σ : XState}
    (hP : NativeRustcX64.MemcpyPre m) (hm : DomMargin m.dmem)
    (hr : Canonical (NativeRustcX64.retOf m).toBitVec)
    (hR : R Enc.enc (fun _ => {}) ⟨m, label NativeRustcX64.Common.Memcpy.entryLabel⟩ σ) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = NativeRustcX64.retOf m ∧
        NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf m + 8#64 ∧
        NativeRustcX64.MemcpyPost m s'.data) ∧
      R Enc.enc (fun _ => {}) s' σ' ∧
      Frame ⟨m, label NativeRustcX64.Common.Memcpy.entryLabel⟩ σ σ' ∧
      SameDom ⟨m, label NativeRustcX64.Common.Memcpy.entryLabel⟩ s' :=
  spec_refines (NativeRustcX64.Mem.Memcpy.memcpy_spec memcpy_placed)
    verifyHost_progIn verify_encodable
    stack_verifyHost hP (rsp_mem_of_stackOk hP.1) hm hr hR

/-- **memset(dst, c, n) on the model** (`verifyHost`, from leanVM's `memset_spec`). -/
theorem memset_refines [SailChoice] {m : MachineData} {σ : XState}
    (hP : NativeRustcX64.MemsetPre m) (hm : DomMargin m.dmem)
    (hr : Canonical (NativeRustcX64.retOf m).toBitVec)
    (hR : R Enc.enc (fun _ => {}) ⟨m, label NativeRustcX64.Common.Memset.entryLabel⟩ σ) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = NativeRustcX64.retOf m ∧
        NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf m + 8#64 ∧
        NativeRustcX64.MemsetPost m s'.data) ∧
      R Enc.enc (fun _ => {}) s' σ' ∧
      Frame ⟨m, label NativeRustcX64.Common.Memset.entryLabel⟩ σ σ' ∧
      SameDom ⟨m, label NativeRustcX64.Common.Memset.entryLabel⟩ s' :=
  spec_refines (NativeRustcX64.Mem.Memset.memset_spec memset_placed)
    verifyHost_progIn verify_encodable
    stack_verifyHost hP (rsp_mem_of_stackOk hP.1) hm hr hR

/-- **keccak_f(a) on the model** (`verifyHost`, from leanVM's `keccakF_spec`). -/
theorem keccakF_refines [SailChoice] {m : MachineData} {σ : XState}
    (hP : NativeRustcX64.KeccakFPre m) (hm : DomMargin m.dmem)
    (hr : Canonical (NativeRustcX64.retOf m).toBitVec)
    (hR : R Enc.enc (fun _ => {}) ⟨m, label NativeRustcX64.Common.KeccakF.entryLabel⟩ σ) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = NativeRustcX64.retOf m ∧
        NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf m + 8#64 ∧
        NativeRustcX64.KeccakFPost m s'.data) ∧
      R Enc.enc (fun _ => {}) s' σ' ∧
      Frame ⟨m, label NativeRustcX64.Common.KeccakF.entryLabel⟩ σ σ' ∧
      SameDom ⟨m, label NativeRustcX64.Common.KeccakF.entryLabel⟩ s' :=
  spec_refines (NativeRustcX64.keccakF_spec keccakF_placed) verifyHost_progIn verify_encodable
    stack_verifyHost hP (rsp_mem_of_stackOk hP.1) hm hr hR

/-- **Hasher::update(h, data, n) on the model** (`verifyHost`, from leanVM's `update_spec`). -/
theorem update_refines [SailChoice] {m : MachineData} {σ : XState}
    (hP : NativeRustcX64.UpdatePre m) (hm : DomMargin m.dmem)
    (hr : Canonical (NativeRustcX64.retOf m).toBitVec)
    (hR : R Enc.enc (fun _ => {}) ⟨m, label NativeRustcX64.Common.Update.entryLabel⟩ σ) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = NativeRustcX64.retOf m ∧
        NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf m + 8#64 ∧
        NativeRustcX64.UpdatePost m s'.data) ∧
      R Enc.enc (fun _ => {}) s' σ' ∧
      Frame ⟨m, label NativeRustcX64.Common.Update.entryLabel⟩ σ σ' ∧
      SameDom ⟨m, label NativeRustcX64.Common.Update.entryLabel⟩ s' :=
  spec_refines (update_spec') verifyHost_progIn verify_encodable
    stack_verifyHost hP (rsp_mem_of_stackOk hP.1) hm hr hR

/-- **Hasher::finalize(out, h) on the model** (`verifyHost`, from leanVM's `finalize_spec`). -/
theorem finalize_refines [SailChoice] {m : MachineData} {σ : XState}
    (hP : NativeRustcX64.FinalizePre m) (hm : DomMargin m.dmem)
    (hr : Canonical (NativeRustcX64.retOf m).toBitVec)
    (hR : R Enc.enc (fun _ => {}) ⟨m, label NativeRustcX64.Common.Finalize.entryLabel⟩ σ) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = NativeRustcX64.retOf m ∧
        NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf m + 8#64 ∧
        NativeRustcX64.FinalizePost m s'.data) ∧
      R Enc.enc (fun _ => {}) s' σ' ∧
      Frame ⟨m, label NativeRustcX64.Common.Finalize.entryLabel⟩ σ σ' ∧
      SameDom ⟨m, label NativeRustcX64.Common.Finalize.entryLabel⟩ s' :=
  spec_refines (finalize_spec') verifyHost_progIn verify_encodable
    stack_verifyHost hP (rsp_mem_of_stackOk hP.1) hm hr hR

end

end KrakenCompose
