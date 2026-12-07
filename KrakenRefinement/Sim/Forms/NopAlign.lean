import KrakenRefinement.Sim.Forms.NopAlign.Form

/-!
# B6 `NopAlign`: the batch's instruction set

`S_nopAlign` has one form, `NopAlign` (`.nopalign a none`), so `instrSim_nopAlign` is that form's
obligation (there is no second disjunct for `instrSim_or`).
-/

namespace KrakenRefinement.Sim.NopAlign

/-- Batch B6: alignment padding without a fill byte. -/
def S_nopAlign (i : Instr) : Prop := NopAlign i

theorem instrSim_nopAlign : InstrSimFor Enc.enc S_nopAlign := instrSim_nopAlignForm

end KrakenRefinement.Sim.NopAlign
