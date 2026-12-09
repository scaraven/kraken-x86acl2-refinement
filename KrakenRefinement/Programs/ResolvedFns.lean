import KrakenRefinement.Programs.Resolved
import KrakenRefinement.Programs.EncMemcpy
import KrakenRefinement.Programs.EncMemset
import KrakenRefinement.Programs.EncKeccakF
import KrakenRefinement.Programs.EncUpdate
import KrakenRefinement.Programs.EncFinalize
import KrakenRefinement.Programs.EncLayerRead
import KrakenRefinement.Programs3a20.EncMemcpy
import KrakenRefinement.Programs3a20.EncMemset
import KrakenRefinement.Programs3a20.EncKeccakF
import KrakenRefinement.Programs3a20.EncUpdate
import KrakenRefinement.Programs3a20.EncFinalize
import KrakenRefinement.Programs3a20.EncXmssVerify
import KrakenRefinement.Programs.I2

/-!
# Every label the per-function leanXMSS hosts reference resolves

The guards of `Programs/Resolved.lean` for the sixteen per-function hosts in the tree. Twelve are
the hosts the headline instances are stated on: the six ae850bda hosts of `Programs/Enc*.lean` (`memcpyHost`, `memsetHost`,
`keccakFHost`, `updateHost`, `finalizeHost`, `layerReadHost`) and the six 3a2085219b hosts of
`Programs3a20/Enc*.lean` (`memcpyHost`, `memsetHost`, `keccakFHost`, `updateHost`,
`finalizeHost`, `xmssVerifyHost`). The other four are the ae850bda hosts of `Programs/I2.lean`: the hosts
of `xmssVerifyFn` and `wotsLeafFn` (the two ae850bda functions that I-2 makes not `Encodable`, so
no headline instance is stated on them) and of their `Dropped` variants (which are `Encodable`, so
`headline` applies to them). For each, every label any directive uses has an address, so
by `step_labels_irrelevant` no step of the host depends on the value of `unresolvedLabel`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)

namespace KrakenRefinement.Programs

/-- The guard for the host of one function, from the same fact about `f.labels`. -/
theorem ElfFn.labels_resolved (f : ElfFn) (hw : f.WF)
    (h : ∀ l ∈ Program.usedLabels f.prog, (f.labels.label? l).isSome) :
    letI := f.host hw
    ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome := by
  show ∀ l ∈ Program.usedLabels f.prog,
    ((letI := f.host hw; (inferInstance : Labels)).label? l).isSome
  rw [f.toImage.host_labels hw]
  exact h

/-- The guard is the hypothesis of `step_labels_irrelevant` for the host of `f`. -/
theorem ElfFn.step_labels_irrelevant (f : ElfFn) (hw : f.WF)
    (h : ∀ l ∈ Program.usedLabels f.prog, (f.labels.label? l).isSome) :
    letI := f.host hw
    ∀ {L : Labels}, Host.exe.labels Host.gotSlot ⊆ L → ∀ (s : MachineState)
      (ret : MachineState → Effects),
      Host.exe.step s ret L = Host.exe.step s ret (Host.exe.labels Host.gotSlot) :=
  @fun L hL => @Programs.step_labels_irrelevant (f.host hw) (f.labels_resolved hw h) L hL

/-- Every label of the ae850bda function bodies resolves in its own host. -/
theorem ae85Hosts_labels_resolved :
    (letI := memcpyHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := memsetHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := keccakFHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := updateHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := finalizeHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := layerReadHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) :=
  ⟨memcpyFn.labels_resolved memcpy_wf (by decide +kernel),
   memsetFn.labels_resolved memset_wf (by decide +kernel),
   keccakFFn.labels_resolved keccakF_wf (by decide +kernel),
   updateFn.labels_resolved update_wf (by decide +kernel),
   finalizeFn.labels_resolved finalize_wf (by decide +kernel),
   layerReadFn.labels_resolved layerRead_wf (by decide +kernel)⟩

/-- Every label of the 3a2085219b function bodies resolves in its own host. -/
theorem a3a20Hosts_labels_resolved :
    (letI := Programs3a20.memcpyHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := Programs3a20.memsetHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := Programs3a20.keccakFHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := Programs3a20.updateHost; ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := Programs3a20.finalizeHost;
      ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := Programs3a20.xmssVerifyHost;
      ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) :=
  ⟨Programs3a20.memcpyFn.labels_resolved Programs3a20.memcpy_wf (by decide +kernel),
   Programs3a20.memsetFn.labels_resolved Programs3a20.memset_wf (by decide +kernel),
   Programs3a20.keccakFFn.labels_resolved Programs3a20.keccakF_wf (by decide +kernel),
   Programs3a20.updateFn.labels_resolved Programs3a20.update_wf (by decide +kernel),
   Programs3a20.finalizeFn.labels_resolved Programs3a20.finalize_wf (by decide +kernel),
   Programs3a20.xmssVerifyFn.labels_resolved Programs3a20.xmssVerify_wf (by decide +kernel)⟩

/-- Every label of the two ae850bda functions I-2 excludes, and of their `Dropped` variants,
resolves in its own host. -/
theorem i2Hosts_labels_resolved :
    (letI := xmssVerifyFn.host xmssVerify_wf;
      ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := wotsLeafFn.host wotsLeaf_wf;
      ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := xmssVerifyDroppedFn.host xmssVerifyDropped_wf;
      ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) ∧
    (letI := wotsLeafDroppedFn.host wotsLeafDropped_wf;
      ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome) :=
  ⟨xmssVerifyFn.labels_resolved xmssVerify_wf (by decide +kernel),
   wotsLeafFn.labels_resolved wotsLeaf_wf (by decide +kernel),
   xmssVerifyDroppedFn.labels_resolved xmssVerifyDropped_wf (by decide +kernel),
   wotsLeafDroppedFn.labels_resolved wotsLeafDropped_wf (by decide +kernel)⟩

/-- The guards are not empty: the distinct labels each function body uses, in the order of the
first two theorems above, and for the two I-2 functions. -/
theorem fnHosts_usedLabels_count :
    [memcpyFn, memsetFn, keccakFFn, updateFn, finalizeFn, layerReadFn].map
        (fun f => (Program.usedLabels f.prog).eraseDups.length) = [4, 4, 2, 6, 5, 3] ∧
      [Programs3a20.memcpyFn, Programs3a20.memsetFn, Programs3a20.keccakFFn,
          Programs3a20.updateFn, Programs3a20.finalizeFn, Programs3a20.xmssVerifyFn].map
        (fun f => (Program.usedLabels f.prog).eraseDups.length) = [4, 4, 2, 6, 5, 23] ∧
      [xmssVerifyFn, wotsLeafFn].map
        (fun f => (Program.usedLabels f.prog).eraseDups.length) = [8, 21] := by
  decide +kernel

end KrakenRefinement.Programs
