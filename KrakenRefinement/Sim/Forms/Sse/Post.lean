import KrakenRefinement.Sim.Bridge.Post
import KrakenRefinement.Model.Lib.Zmm

/-!
# E10 vector forms: the shared conclusion of a step that writes `zmms` and `rip`

`sim_zmm_rip`: the conclusion of `InstrSimFor` for a one-step model run that writes the vector
register file `zmms` with `zmmVec z` and `rip`, with Kraken's successor changing only its vector
registers (to `z`) and the pc.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

theorem gprGet?_insert_zmms (m : RegFile) (v : Vector (BitVec 512) 32) (q : Reg64) :
    gprGet? (m.insert .zmms v) q = gprGet? m q :=
  gprGet?_insert_of_not_gpr m v gpr_ne_zmms q

theorem ne_zmms_of_not_tracked {q : Register} (hq : ¬ Tracked q) : q ≠ .zmms := by
  rintro rfl; exact hq (by decide)

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing `zmms` (with `zmmVec z`) and `rip`; Kraken sets its vector registers
to `z` and keeps the rest of its data. -/
theorem sim_zmm_rip (hR : R E hints s σ) {pc : BitVec 64} {z : RegZmms}
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (σ.regs.insert .zmms (zmmVec z)).insert .rip pc })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = z)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  have hfl : ((σ.regs.insert .zmms (zmmVec z)).insert .rip pc).get? .rflags = some f := by
    rw [get?_insert_ne (by decide), get?_insert_ne (by decide), hf]
  have hfr : ∀ q, ¬ Tracked q → ((σ.regs.insert .zmms (zmmVec z)).insert .rip pc).get? q =
      σ.regs.get? q := fun q hq => by
    rw [get?_insert_ne (Model.not_tracked_ne hq).2.symm,
      get?_insert_ne (ne_zmms_of_not_tracked hq).symm]
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, frame_of_regs rfl hfr hf hfl rfl,
    fun a => by rw [hdmem]⟩
  refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags hs hdf (by rw [hfl, hf])) ⟨?_, hcan⟩ hdmem
    rfl (UserMode64.of_regs hR.mode hfr hf hfl rfl)
  · refine ⟨fun q => ?_, ?_⟩
    · simp only [gprGet?_insert_rip, gprGet?_insert_zmms, hregs]; exact hR.regs.1 q
    · rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self, hz]
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]

end Post

end KrakenRefinement.Sim
