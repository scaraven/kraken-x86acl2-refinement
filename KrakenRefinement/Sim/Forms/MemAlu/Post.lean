import KrakenRefinement.Sim.Lib.Post

/-!
# B3 `MemAlu`: the conclusion of `InstrSimFor` for a read-modify-write step

`sim_store_flags_rip`: one model step that stores 8 bytes with `wr64`, writes rflags as
`updFlags f c p a z s o` and `rip`, and may draw from the choice source; Kraken's successor
stores at the same address (inside its data memory) by `Mem.storeInt`, sets its status to the
same six Booleans and changes nothing else but the pc. It is `sim_store_rip` (Bridge/Post) with
the flag part of `sim_flags_rip` (Sim/Lib/Post).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.MemAlu

variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

theorem sim_store_flags_rip (hR : R E hints s σ) (he : Encodable E hints) {ad v pc : BitVec 64}
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) (c p a z sf o : Bool)
    (cs : SailChoice.src.α) (hwin : ∀ j < 8, ad + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with
        regs := (σ.regs.insert .rflags (updFlags f (bool_to_bits c) (bool_to_bits p)
          (bool_to_bits a) (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o))).insert .rip pc
        mem := wr64 σ.mem ad v
        choiceState := cs })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem ad 8 v.toInt)
    (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = ⟨c, p, a, z, sf, o⟩) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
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
  refine ⟨1, _, _, runN_one hrun, hQ, ?_,
    frame_of_store hwin rfl hfr hf hfl' (updFlags_mask ..).symm, sameDom_store hwin hd⟩
  refine R.of_store hR he hwin hd rfl ?_ ?_ ⟨?_, hcan⟩ ?_
  · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
    · simp only [gprGet?_insert_rip, gprGet?_insert_rflags]
    · rw [get?_insert_ne (by decide), get?_insert_ne (by decide)]
  · exact FlagsAgree.upd hR.flags hf c p a z sf o hfl' hs hdf
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]
  · exact UserMode64.of_regs hR.mode hfr hf hfl' (updFlags_mask ..).symm

end KrakenRefinement.Sim.MemAlu
