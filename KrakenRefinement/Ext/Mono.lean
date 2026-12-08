import KrakenRefinement.Programs3a20.Set
import KrakenRefinement.Headline.Step1

/-!
# The refinement statements are antitone in the instruction set

`RefinementFor E S`, `RefinementSigFor W E S` and `RefinementStep1For E S` use `S` only through
the premise `ProgIn S Host.prog` (`Statement/Main.lean`, `Statement/RedZone.lean`,
`Headline/Step1.lean`). A larger `S` weakens that premise, so a refinement theorem for a larger
set implies the one for every smaller set. This is how the extended headline `headline_ext`
(`HeadlineExt.lean`) gives back `headline`, `headline_990` and `headline_sig`
(design: `doc/design/EXTEND-ABC.md` §2.2, §2.6).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Programs3a20

/-- `RefinementFor` is antitone in the instruction set. -/
theorem refinementFor_mono {E : Encoder} {S T : Instr → Prop} (hST : ∀ i, S i → T i)
    (h : RefinementFor E T) : RefinementFor E S :=
  fun hints s σ post hp he hR hev => h hints s σ post (progIn_mono hST hp) he hR hev

/-- `RefinementSigFor` is antitone in the instruction set. -/
theorem refinementSigFor_mono {W : Nat} {E : Encoder} {S T : Instr → Prop}
    (hST : ∀ i, S i → T i) (h : RefinementSigFor W E T) : RefinementSigFor W E S :=
  fun hints s σ post env hp he hR henv hev =>
    h hints s σ post env (progIn_mono hST hp) he hR henv hev

/-- `RefinementStep1For` is antitone in the instruction set. -/
theorem refinementStep1For_mono {E : Encoder} {S T : Instr → Prop} (hST : ∀ i, S i → T i)
    (h : RefinementStep1For E T) : RefinementStep1For E S :=
  fun hints s σ post hp => h hints s σ post (progIn_mono hST hp)

end KrakenRefinement.Ext
