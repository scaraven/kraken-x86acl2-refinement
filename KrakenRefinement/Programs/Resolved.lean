import KrakenRefinement.Programs.Start
import KrakenRefinement.Programs3a20.Start
import Kraken.X64.LabelSet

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

end KrakenRefinement.Programs
