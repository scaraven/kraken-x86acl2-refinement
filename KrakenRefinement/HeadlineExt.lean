import KrakenRefinement.Ext.Mono
import KrakenRefinement.Ext.Set
import KrakenRefinement.Headline.Witness
import KrakenRefinement.Headline990.Step1
-- Batch proofs (EXTEND-ABC §5.1): each stage appends the `import` of its `instrSim_<b>` here.
import KrakenRefinement.Sim.Forms.Unary2
import KrakenRefinement.Sim.Forms.Shift2
import KrakenRefinement.Sim.Forms.ExtMisc
import KrakenRefinement.Sim.Forms.AluCarry
import KrakenRefinement.Sim.Forms.Reg32
import KrakenRefinement.Sim.Forms.Rot816
import KrakenRefinement.Sim.Forms.Narrow
import KrakenRefinement.Sim.Forms.Addr32
import KrakenRefinement.Sim.Forms.NarrowRI
import KrakenRefinement.Sim.Forms.Bt
import KrakenRefinement.Sim.Forms.Rep
import KrakenRefinement.Sim.Forms.MemSrc
import KrakenRefinement.Sim.Forms.MemIx
import KrakenRefinement.Sim.Forms.Bts
import KrakenRefinement.Sim.Forms.Bts16
import KrakenRefinement.Sim.Forms.NarrowShift
import KrakenRefinement.Sim.Forms.NarrowCarry
import KrakenRefinement.Sim.Forms.NarrowMul
import KrakenRefinement.Sim.Forms.NarrowImul
import KrakenRefinement.Sim.Forms.BitCount
import KrakenRefinement.Sim.Forms.Rmw
import KrakenRefinement.Sim.Forms.RmwCarry
import KrakenRefinement.Sim.Forms.RmwUnary
import KrakenRefinement.Sim.Forms.RmwShift
import KrakenRefinement.Sim.Forms.RmwShiftN
import KrakenRefinement.Sim.Forms.RmwShxd
import KrakenRefinement.Sim.Forms.AddrAny
import KrakenRefinement.Sim.Forms.Xchg
import KrakenRefinement.Sim.Forms.T3
import KrakenRefinement.Sim.Forms.T4
import KrakenRefinement.Sim.Forms.T4.Shxd16Forms
import KrakenRefinement.Sim.Forms.T4.Shxd16M
import KrakenRefinement.Sim.Forms.T4.BtcM
import KrakenRefinement.Sim.Forms.RmwAny
import KrakenRefinement.Sim.Forms.RmwAny32
import KrakenRefinement.Sim.Forms.BitCount32
import KrakenRefinement.Sim.Forms.PushPop.Batch
import KrakenRefinement.Sim.Forms.PushPop.Batch32
import KrakenRefinement.Sim.Forms.P2.BtcMR
import KrakenRefinement.Sim.Forms.Adx
import KrakenRefinement.Sim.Forms.Rot816X
import KrakenRefinement.Sim.Forms.RmwShiftNAll

/-!
# The extended headline: `RefinementFor Enc.enc S_ext`

`headline_ext` is the refinement theorem for `S_ext` (`Ext/Set.lean`), the instruction set that
grew by one or two batches per stage E1-E8 and E11 of `doc/design/EXTEND-ABC.md` (its §5.1 has
the coverage table). Its text never changed; what it says grew with `S_ext`. The proof is the
headline's: per-instruction simulation (`instrSim_ext`), lifted by `stepSim_of_instrSim` and
`refinement_of_stepSim`.

The existing headlines stay as they are, with their own proofs. `headline_of_ext`,
`headline_990_of_ext` and `headline_sig_of_ext` prove their statements again from the extended
ones through `refinementFor_mono`/`refinementSigFor_mono` (`Ext/Mono.lean`) and
`xmss3a20_le_ext`, so the extension provably strengthens them. `headline_ext_step1` is the step1
form (tier 1, EXTEND-ABC §2.6): it covers the `S_ext` programs that pass the existing
`StackDiscipline`.

**Extension point.** A stage that lands batch `S_<b>` appends, per batch, one `import` line
above and one `| exact <Ns>.instrSim_<b>` line at the end of `instrSim_A` or `instrSim_B`
(protocol: `Ext/Set.lean`). Nothing else in this file changes: `instrSim_A`/`instrSim_B` split
the `∨` of `S_A`/`S_B` whatever their length, and close each disjunct with the first alternative
that fits.

Non-vacuity (from E0; each batch has its own witness under `Ext/`):
`headline_ext_memcpy_witness` applies `headline_ext` on `sixHost` from `startMemcpy` with every
premise discharged and a run of one Kraken step;
`headline_ext_step1_hyps` discharges every premise of `headline_ext_step1` that does not depend
on the postcondition (all but the run and `post ⊆ CanonSucc`) on the six start states of
`verifyHost`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs
open KrakenRefinement.Programs3a20 (S_xmss3a20 instrSim_xmss3a20 progIn_mono verifyHost)
open KrakenRefinement.Lift KrakenRefinement.Ext

namespace KrakenRefinement

/-! ## Per-instruction simulation for the batches (the extension point) -/

/-- Every landed A batch is simulated. -/
theorem instrSim_A : InstrSimFor Enc.enc S_A := by
  delta S_A
  repeat' first
    | with_reducible apply instrSim_or
    | exact instrSim_empty _
    | exact Sim.Unary2.instrSim_unary2
    | exact Sim.Shift2.instrSim_shift2
    | exact Sim.ExtMisc.instrSim_extMisc
    | exact AluCarry.instrSim_aluCarry
    | exact Reg32.instrSim_reg32
    | exact Sim.Narrow.instrSim_narrow
    | exact Sim.Narrow.instrSim_narrowRI
    | exact Sim.Bt.instrSim_bt
    | exact Sim.MemSrc.instrSim_memSrc
    | exact Sim.MemIx.instrSim_memIx
    | exact Sim.Bts.instrSim_bts
    | exact Sim.Bts.instrSim_bts16
    | exact Sim.NarrowShift.instrSim_narrowShift
    | exact Sim.NarrowCarry.instrSim_narrowCarry
    | exact Sim.NarrowMul.instrSim_narrowMul
    | exact Sim.NarrowImul.instrSim_narrowImul
    | exact Sim.BitCount.instrSim_bitCount
    | exact Sim.Rmw.instrSim_rmwAlu
    | exact Sim.Rmw.instrSim_rmwCarry
    | exact Sim.Rmw.instrSim_rmwUnary
    | exact Sim.Rmw.instrSim_rmwShift
    | exact Sim.Rmw.instrSim_rmwShiftN
    | exact Sim.Rmw.instrSim_rmwShxd
    | exact Sim.AddrAny.instrSim_addrAny
    | exact Sim.Xchg.instrSim_xchg
    | exact Sim.T3.instrSim_t3
    | exact Sim.T4.instrSim_t4Mul
    | exact Sim.T4.instrSim_t4Shxd16
    | exact Sim.T4.instrSim_t4Shxd16M
    | exact Sim.T4.instrSim_t4BtcM
    | exact Sim.Rmw.instrSim_rmwAny
    | exact Sim.Rmw.instrSim_rmwAny32
    | exact Sim.BitCount32.instrSim_bitCountAny32
    | exact Sim.PushPop.instrSim_p1
    | exact Sim.PushPop.instrSim_p1a32
    | exact Sim.P2.instrSim_p2BtcMR
    | exact Sim.Adx.instrSim_adx
    | exact Sim.Rmw.instrSim_rmwShiftNAll

/-- Every landed B batch is simulated. -/
theorem instrSim_B : InstrSimFor Enc.enc S_B := by
  delta S_B
  repeat' first
    | with_reducible apply instrSim_or
    | exact instrSim_empty _
    | exact Sim.Rot816.instrSim_rot816
    | exact Sim.Addr32.instrSim_addr32
    | exact Sim.Rep.instrSim_string
    | exact Sim.Rot816X.instrSim_rot816X

/-- Every `S_ext` form is simulated. Fixed from E0: the batches enter through `instrSim_A` and
`instrSim_B`. -/
theorem instrSim_ext : InstrSimFor Enc.enc S_ext :=
  instrSim_or instrSim_xmss3a20 (instrSim_or instrSim_A instrSim_B)

/-! ## The extended headlines -/

/-- Kraken's semantics refines the x86isa model on every program over `S_ext`. -/
theorem headline_ext : RefinementFor Enc.enc S_ext :=
  refinement_of_stepSim Enc.enc S_ext (stepSim_of_instrSim instrSim_ext)

/-- `headline_ext` with a red zone of `W` bytes and signal-handler clobbers (`RefinementSigFor`). -/
theorem headline_ext_sig (W : Nat) : RefinementSigFor W Enc.enc S_ext :=
  refinementSig_of_stepSim W Enc.enc S_ext (stepSim_of_instrSim instrSim_ext)

/-- `headline_ext` from Kraken's plain `step1`, for programs under the existing
`StackDiscipline` (tier 1 of EXTEND-ABC §2.6). -/
theorem headline_ext_step1 : RefinementStep1For Enc.enc S_ext :=
  refinementStep1_of_refinement headline_ext

/-! ## The existing headlines, derived from the extended ones -/

/-- `headline`'s statement, from `headline_ext`. -/
theorem headline_of_ext : RefinementFor Enc.enc S_xmss :=
  refinementFor_mono (fun i h => xmss3a20_le_ext i (Or.inl h)) headline_ext

/-- `headline_990`'s statement, from `headline_ext`. -/
theorem headline_990_of_ext : RefinementFor Enc.enc S_xmss3a20 :=
  refinementFor_mono xmss3a20_le_ext headline_ext

/-- `headline_sig`'s statement, from `headline_ext_sig`. -/
theorem headline_sig_of_ext (W : Nat) : RefinementSigFor W Enc.enc S_xmss :=
  refinementSigFor_mono (fun i h => xmss3a20_le_ext i (Or.inl h)) (headline_ext_sig W)

/-! ## Guards: the premises are satisfiable -/

/-- `headline_ext` on `sixHost` from `startMemcpy` (all premises discharged, the one-step run
`memcpy_first_step`): a model run of at least one step to a state `R`-related to a Kraken state
with rax = `buf`. The statement is `headline_memcpy_witness`'s. -/
theorem headline_ext_memcpy_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := sixHost
    ∃ σ, R Enc.enc (fun _ => {}) startMemcpy σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = buf.toBitVec ∧
        s'.pc = Host.addrOf 9 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := sixHost
  obtain ⟨⟨σ, hR⟩, -⟩ := headline_start hne startMemcpy (by simp)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMemcpy σ _
      (progIn_mono (fun i h => xmss3a20_le_ext i (Or.inl h)) sixHost_progIn) six_encodable hR
      memcpy_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMemcpy σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- Every premise of `headline_ext_step1` that does not depend on the postcondition holds on
each of the six start states of `verifyHost` (`start990_lift_hyps`, with `ProgIn S_ext`). -/
theorem headline_ext_step1_hyps [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := verifyHost
    ∀ s ∈ Programs3a20.starts,
      (∃ σ, R Enc.enc (fun _ => {}) s σ) ∧ ProgIn S_ext Host.prog ∧
      Encodable Enc.enc (fun _ => {}) ∧ StackDiscipline Host.prog ∧
      DomMargin s.data.dmem ∧ StackNear s.data := by
  intro s hs
  obtain ⟨hR, hp, he, hst, hm, hn, -⟩ := start990_lift_hyps hne s hs
  exact ⟨hR, progIn_mono xmss3a20_le_ext hp, he, hst, hm, hn⟩

end KrakenRefinement
