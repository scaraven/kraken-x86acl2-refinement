import KrakenRefinement.Sim.Bridge.Post

/-!
# B5 `Control`: the post-state of a call

`sim_call_post`: the conclusion of `InstrSimFor` from a one-step model run that pushes `ret` at
`rsp - 8` with `wr64`, sets `rsp` to `rsp - 8` and `rip` to `tgt`, when Kraken's successor makes
the same push (`set64 .rsp`, then `Mem.storeInt`) and continues at `tgt`. This is the tail of the
pilot's `instrSim_call`, factored so that `call r64` and `call [rip + e]` share it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.Control

variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s : MachineState}
  {σ : XState} {Q : MachineState → Prop}

theorem sim_call_post (hR : R E hints s σ) (he : Encodable E hints) {tgt ret : BitVec 64}
    {pc' : Int64}
    (hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip tgt) .rsp (s.data.regs.get64 .rsp - Width.W64.bytesv)
        mem := wr64 σ.mem (s.data.regs.get64 .rsp - Width.W64.bytesv) ret })
    (hQ : Q ⟨{ { s.data with
        regs := s.data.regs.set64 .rsp (s.data.regs.get64 .rsp - Width.W64.bytesv) } with
        dmem := Mem.storeInt s.data.dmem (s.data.regs.get64 .rsp - Width.W64.bytesv) 8 ret.toInt },
        pc'⟩)
    (htgt : tgt = pc'.toBitVec) (hcan : Canonical pc'.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  subst htgt
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_store hwin rfl⟩
  · refine R.of_store hR he hwin rfl rfl ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hcan⟩ ?_
    · refine RegsAgree.set hR.regs .rsp _ rfl rfl (fun q => ?_) ?_
      · by_cases hq : Reg64.rsp = q
        · subst hq; rw [gprGet?_gprSet_self, gprGet?_gprSet_self]
        · rw [gprGet?_gprSet_ne _ _ hq, gprGet?_gprSet_ne _ _ hq, gprGet?_insert_rip]
      · rw [get?_zmms_gprSet, get?_insert_ne (by decide)]
    · rw [rflags_gprSet, get?_insert_ne (by decide)]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), Std.ExtDHashMap.get?_insert_self]
    · exact userMode64_rip_gpr hm .rsp _ _ rfl
  · exact frame_of_store hwin rfl (fun q hq => frame_rip_gpr _ .rsp _ _
      (gpr_ne_of_not_tracked hq .rsp).symm (Model.not_tracked_ne hq).2) hf
      (by rw [rflags_gprSet, get?_insert_ne (by decide)]; exact hf) rfl

end KrakenRefinement.Sim.Control
