import KrakenRefinement.Sim.Xmss
import KrakenRefinement.Sim.Xmss.Sound
import KrakenRefinement.Programs3a20.MovMI32.Sim

/-!
# `S_xmss3a20`: `S_xmss` and `mov dword [b + e], imm32`

leanVM 3a2085219b's xmss_verify has two instructions, both `movl $imm32, disp(%rsp)`
(`MovMI32`; `Programs3a20/Census.lean`), that the classifier `xmssB` (sound for `S_xmss`
(`Sim/Xmss.lean`), not complete) does not accept. By inspection no `S_xmss` form is a 32-bit store
of an immediate; that non-membership is not proved, and nothing depends on it. `S_xmss3a20`
adds the form, and the headline's reductions give `RefinementFor Enc.enc S_xmss3a20`
(`refinement_xmss3a20`) from `instrSim_xmss` and `instrSim_movMI32`, exactly as
`refinement_xmss` is obtained. `S_xmss` itself, and every theorem about it, is unchanged; the
five callees (memcpy, memset, keccak_f, Hasher::update, Hasher::finalize), each in its own host,
stay in `S_xmss`.
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify MovMI32

/-- The instructions of leanVM 3a2085219b's six programs: `S_xmss` and `MovMI32`. -/
def S_xmss3a20 (i : Instr) : Prop := S_xmss i ∨ MovMI32 i

theorem S_xmss3a20_of_xmss {i : Instr} (h : S_xmss i) : S_xmss3a20 i := .inl h

/-- `ProgIn` is monotone in the instruction set. -/
theorem progIn_mono {S T : Instr → Prop} (hST : ∀ i, S i → T i) {p : Program} (h : ProgIn S p) :
    ProgIn T p := fun k i hk => ⟨hST i (h k i hk).1, (h k i hk).2⟩

theorem instrSim_xmss3a20 : InstrSimFor Enc.enc S_xmss3a20 :=
  instrSim_or instrSim_xmss instrSim_movMI32

theorem stepSim_xmss3a20 : StepSimFor Enc.enc S_xmss3a20 :=
  stepSim_of_instrSim instrSim_xmss3a20

/-- Kraken's semantics refines the model on every program over `S_xmss3a20`. -/
theorem refinement_xmss3a20 : RefinementFor Enc.enc S_xmss3a20 :=
  refinement_of_stepSim Enc.enc S_xmss3a20 stepSim_xmss3a20

/-- The Boolean mirror of `S_xmss3a20`. -/
def xmss3a20B (i : Instr) : Bool := xmssB i || movMI32B i

theorem xmss3a20B_sound {i : Instr} (h : xmss3a20B i = true) : S_xmss3a20 i := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl (xmssB_sound h)
  · exact .inr (movMI32B_sound h)

end KrakenRefinement.Programs3a20
