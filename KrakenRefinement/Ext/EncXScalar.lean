import KrakenRefinement.HeadlineExt
import KrakenRefinement.Glue.EncTransfer

/-!
# The scalar forms under the extended encoder (EXTEND-ABC §2.4, stage E9)

`instrSim_ext_encX` instantiates `instrSim_transfer` with `Enc.encExtX` and `instrSim_ext`: every
proved scalar form of `S_ext` that is not `IsVex` is simulated under `Enc.encX`, in every program,
including programs with VEX and SSE instructions. It is the inhabitant that shows the hypotheses
of `instrSim_transfer` can be met by the concrete encoders, and the piece E10's `headline_extX`
builds on. The conjunct `¬ Enc.IsVex i` is the transfer's side condition `hSV` made part of the
set; E10 removes it by proving `∀ i, S_ext i → ¬ Enc.IsVex i` batch by batch (§2.4).
-/

namespace KrakenRefinement.Ext

/-- Every scalar `S_ext` form outside `IsVex` is simulated under `Enc.encX`. -/
theorem instrSim_ext_encX : InstrSimFor Enc.encX (fun i => S_ext i ∧ ¬ Enc.IsVex i) :=
  instrSim_transfer Enc.encExtX (fun _ h => h.2) (instrSim_mono (fun _ h => h.1) instrSim_ext)

/-- The refinement under `Enc.encX` for programs over those forms. -/
theorem headline_ext_encX : RefinementFor Enc.encX (fun i => S_ext i ∧ ¬ Enc.IsVex i) :=
  refinement_of_stepSim _ _ (stepSim_of_instrSim instrSim_ext_encX)

/-- The two transfer lemmas compose: restricting `headline_ext_encX` back to `Enc.enc` gives a
refinement over `Enc.enc` again. -/
example : RefinementFor Enc.enc (fun i => S_ext i ∧ ¬ Enc.IsVex i) :=
  refinementFor_enc_restrict Enc.encExtX (fun _ h => h.2) (fun _ h => h) headline_ext_encX

end KrakenRefinement.Ext
