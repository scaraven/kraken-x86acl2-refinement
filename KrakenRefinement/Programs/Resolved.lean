import KrakenRefinement.Programs.Start
import KrakenRefinement.Programs3a20.Start
import Kraken.X64.LabelSet
import Kraken.X64.Monotonicity

/-!
# Every label the leanXMSS hosts reference resolves

Upstream Kraken evaluates a label with no definition to the opaque `unresolvedLabel l`
(`Kraken/Layout.lean`), about which nothing can be proved. The headline theorems quantify over
every `Host`, so they stay true for a program that references an undefined label, but a Kraken
proof about such a program would be about an unknown address. These guard theorems show that
this does not happen on the real programs: under `sixHost` (ae850bda, six function bodies) and
`verifyHost` (3a2085219b, xmss_verify and its callees), every label any directive uses
(`Program.usedLabels`; GOT slots are separate, `Host.gotSlot` gives every slot an address)
has an address, so `label!` never reaches `unresolvedLabel`.

That `usedLabels` covers every label a step reads is Kraken's own `Directives.interp_mono`
(`Kraken/X64/Monotonicity.lean`): interpretation is unchanged when the labels are extended, given
every used label resolves. `sixHost_step_labels_irrelevant` and `verifyHost_step_labels_irrelevant`
combine the two: one `Executable.step` of either host is the same under any `Labels` that agrees
with the host's on its defined labels and GOT slots, whatever it gives the undefined ones, so no
step of these programs depends on the value of `unresolvedLabel`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)

namespace KrakenRefinement.Programs

/-- Every label the six ae850bda bodies use is defined in `sixHost`. -/
theorem sixHost_labels_resolved :
    letI := sixHost
    ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome := by
  show ∀ l ∈ Program.usedLabels sixImage.prog,
    ((letI := sixHost; (inferInstance : Labels)).label? l).isSome
  rw [sixHost_labels]
  decide +kernel

/-- Every label xmss_verify and its callees use is defined in `verifyHost`. -/
theorem verifyHost_labels_resolved :
    letI := Programs3a20.verifyHost
    ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome := by
  show ∀ l ∈ Program.usedLabels Programs3a20.verifyImage.prog,
    ((letI := Programs3a20.verifyHost; (inferInstance : Labels)).label? l).isSome
  rw [Programs3a20.verifyHost_labels]
  decide +kernel

/-- The guards are not empty: the six bodies use 22 distinct labels, xmss_verify and its callees
40. -/
theorem usedLabels_count :
    (Program.usedLabels sixImage.prog).eraseDups.length = 22 ∧
      (Program.usedLabels Programs3a20.verifyImage.prog).eraseDups.length = 40 := by
  decide +kernel

/-- A step of a host all of whose used labels resolve is the same under every extension of the
host's labels: it reads no label outside `Program.usedLabels`, by `Directives.interp_mono`. -/
theorem step_labels_irrelevant [Host]
    (hres : ∀ l ∈ Program.usedLabels Host.prog, (label? l).isSome)
    {L : Labels} (hL : Host.exe.labels Host.gotSlot ⊆ L) (s : MachineState)
    (ret : MachineState → Effects) :
    Host.exe.step s ret L = Host.exe.step s ret (Host.exe.labels Host.gotSlot) := by
  symm
  refine Directives.interp_mono hL _ (fun c hc l hl => ?_) _ _ _
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress Host.prog hc
  exact hres l (List.mem_flatMap.mpr ⟨_, List.getElem_mem i.isLt, hl⟩)

/-- No step of `sixHost` depends on what an undefined label evaluates to. -/
theorem sixHost_step_labels_irrelevant :
    letI := sixHost
    ∀ {L : Labels}, Host.exe.labels Host.gotSlot ⊆ L → ∀ (s : MachineState)
      (ret : MachineState → Effects),
      Host.exe.step s ret L = Host.exe.step s ret (Host.exe.labels Host.gotSlot) :=
  @fun L hL => @step_labels_irrelevant sixHost sixHost_labels_resolved L hL

/-- No step of `verifyHost` depends on what an undefined label evaluates to. -/
theorem verifyHost_step_labels_irrelevant :
    letI := Programs3a20.verifyHost
    ∀ {L : Labels}, Host.exe.labels Host.gotSlot ⊆ L → ∀ (s : MachineState)
      (ret : MachineState → Effects),
      Host.exe.step s ret L = Host.exe.step s ret (Host.exe.labels Host.gotSlot) :=
  @fun L hL => @step_labels_irrelevant Programs3a20.verifyHost verifyHost_labels_resolved L hL

end KrakenRefinement.Programs
