import KrakenRefinement.Sim.Xmss
import KrakenRefinement.Sim.Xmss.Classify
import KrakenRefinement.Sim.Lib.ClassifySound
import KrakenRefinement.Sim.Forms.AluReg.Sound
import KrakenRefinement.Sim.Forms.AluImm.Sound
import KrakenRefinement.Sim.Forms.MemAlu.Sound
import KrakenRefinement.Sim.Forms.NarrowMem.Sound
import KrakenRefinement.Sim.Forms.Control.Sound
import KrakenRefinement.Sim.Forms.NopAlign.Sound

/-!
# Soundness of `xmssB`

`xmssB_sound`: an instruction `xmssB` accepts is in `S_xmss`, disjunct by disjunct from the
soundness lemmas of the eight classifiers.
-/

namespace KrakenRefinement.Sim.Classify

/-- An instruction `xmssB` accepts is in `S_xmss`. -/
theorem xmssB_sound {i : Instr} (h : xmssB i = true) : S_xmss i := by
  simp only [xmssB, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact .inl (pilotB_sound h)
  · exact .inr (.inl (lib7B_sound h))
  · exact .inr (.inr (.inl (AluReg.Classify.aluRegB_sound h)))
  · exact .inr (.inr (.inr (.inl (AluImm.Classify.aluImmB_sound h))))
  · exact .inr (.inr (.inr (.inr (.inl (MemAlu.memAluB_sound h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (NarrowMem.narrowMemB_sound h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (Control.Classify.controlB_sound h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (NopAlign.nopAlignB_sound h)))))))

end KrakenRefinement.Sim.Classify
