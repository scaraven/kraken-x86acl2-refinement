import KrakenRefinement.Sim.Bridge.Post
import KrakenRefinement.Sim.Lib.Flags

/-!
# Bridge library: the conclusion of `InstrSimFor` for flag-setting steps (Stage C1)

Like `sim_gpr_rip` (Bridge/Post), for one-step model runs that write the status flags as
`updFlags f c p a z s o` (Model/Lib/AluSpec), and may draw from the choice source (any new
`choiceState`; `R` and `Frame` do not mention it):
* `sim_gpr_flags_rip`: GPR `d`, rflags, rip (add/sub/and/or/xor, inc/dec, neg, shifts, ...);
* `sim_flags_rip`: rflags and rip only (cmp, test).
Kraken's successor must change exactly the same: that register (`set64`), its status, the pc.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing GPR `d` with `v`, rflags with `updFlags` of six Booleans, and `rip`. -/
theorem sim_gpr_flags_rip (hR : R E hints s σ) (d : Reg64) {v pc : BitVec 64} {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (c p a z sf o : Bool) (cs : SailChoice.src.α)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with
        regs := ((gprSet σ.regs d v).insert .rflags (updFlags f (bool_to_bits c) (bool_to_bits p)
          (bool_to_bits a) (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o))).insert .rip pc
        choiceState := cs })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs.set64 d v) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = ⟨c, p, a, z, sf, o⟩) (hdf : s'.data.df = s.data.df)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun a => by rw [hdmem]⟩
  · refine R.of_regs hR ?_ ?_ ⟨?_, hcan⟩ hdmem rfl ?_
    · refine RegsAgree.set hR.regs d v hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip, gprGet?_insert_rflags]
      · rw [get?_insert_ne (by decide), get?_insert_ne (by decide), get?_zmms_gprSet]
    · exact FlagsAgree.upd hR.flags hf c p a z sf o
        (by rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self]) hs hdf
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_gpr_flags_rip hR.mode d _ hf (updFlags_mask ..).symm _ rfl
  · refine frame_of_regs rfl (fun q hq => ?_) hf
      (by rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self])
      (updFlags_mask ..).symm
    exact frame_gpr_flags_rip _ d _ _ _ (gpr_ne_of_not_tracked hq d).symm
      (Model.not_tracked_ne hq).1 (Model.not_tracked_ne hq).2

/-- One model step writing rflags with `updFlags` of six Booleans and `rip`. -/
theorem sim_flags_rip (hR : R E hints s σ) {pc : BitVec 64} {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (c p a z sf o : Bool) (cs : SailChoice.src.α)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with
        regs := (σ.regs.insert .rflags (updFlags f (bool_to_bits c) (bool_to_bits p)
          (bool_to_bits a) (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o))).insert .rip pc
        choiceState := cs })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = ⟨c, p, a, z, sf, o⟩) (hdf : s'.data.df = s.data.df)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hfl' : (((σ.regs.insert .rflags (updFlags f (bool_to_bits c) (bool_to_bits p)
      (bool_to_bits a) (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o))).insert .rip pc)).get?
      .rflags = some (updFlags f (bool_to_bits c) (bool_to_bits p)
      (bool_to_bits a) (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o)) := by
    rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self]
  have hfr : ∀ q, ¬ Tracked q → (((σ.regs.insert .rflags (updFlags f (bool_to_bits c)
      (bool_to_bits p) (bool_to_bits a) (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o))).insert
      .rip pc)).get? q = σ.regs.get? q := fun q hq => by
    rw [get?_insert_ne (Model.not_tracked_ne hq).2.symm,
      get?_insert_ne (Model.not_tracked_ne hq).1.symm]
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, frame_of_regs rfl hfr hf hfl' (updFlags_mask ..).symm,
    fun a => by rw [hdmem]⟩
  refine R.of_regs hR ?_ ?_ ⟨?_, hcan⟩ hdmem rfl ?_
  · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
    · simp only [gprGet?_insert_rip, gprGet?_insert_rflags]
    · rw [get?_insert_ne (by decide), get?_insert_ne (by decide)]
  · exact FlagsAgree.upd hR.flags hf c p a z sf o hfl' hs hdf
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]
  · exact UserMode64.of_regs hR.mode hfr hf hfl' (updFlags_mask ..).symm

end Post

end KrakenRefinement.Sim
