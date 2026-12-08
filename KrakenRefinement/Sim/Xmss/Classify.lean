import KrakenRefinement.Sim.Lib.Classify
import KrakenRefinement.Sim.Forms.AluReg.Classify
import KrakenRefinement.Sim.Forms.AluImm.Classify
import KrakenRefinement.Sim.Forms.MemAlu.Classify
import KrakenRefinement.Sim.Forms.NarrowMem.Classify
import KrakenRefinement.Sim.Forms.Control.Classify
import KrakenRefinement.Sim.Forms.NopAlign.Classify

/-!
# Boolean classifier for `S_xmss` (light: imports only Kraken and the classifier modules)

`xmssB` is the disjunction of the eight classifiers in the order of `S_xmss`
(`Sim/Xmss.lean`): `pilotB`, `lib7B` and the six batch classifiers. Its soundness,
`xmssB_sound : xmssB i = true → S_xmss i`, is in `Sim/Xmss/Sound.lean`. This module imports no
model code, so kernel counts over the vendored programs can use it cheaply
(`Programs/Census.lean`).
-/

namespace KrakenRefinement.Sim.Classify

/-- The Boolean mirror of `S_xmss`, disjunct for disjunct. -/
def xmssB (i : Instr) : Bool :=
  pilotB i || lib7B i || AluReg.Classify.aluRegB i || AluImm.Classify.aluImmB i ||
    MemAlu.memAluB i || NarrowMem.narrowMemB i || Control.Classify.controlB i ||
    NopAlign.nopAlignB i

end KrakenRefinement.Sim.Classify
