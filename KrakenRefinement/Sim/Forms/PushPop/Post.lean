import KrakenRefinement.Sim.Forms.NarrowMem.MemN

/-!
# Round 4 stage P1: the post-state of a step that moves `rsp` and stores

`sim_rsp_storeN_rip`: the conclusion of `InstrSimFor` for a one-step model run that writes `rip`,
then `rsp`, and stores `n` bytes inside Kraken's data memory, with Kraken's successor writing the
same `rsp` and storing the same bytes (`push imm`, `push [m]`; `pop [m]` after
`gprSet_insert_rip`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.PushPop

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing `rip` with `pc`, `rsp` with `sp'`, and the `n` bytes of `v` at `a`;
Kraken writes the same `rsp`, stores at the same address (inside its data memory) and keeps
everything else. -/
theorem sim_rsp_storeN_rip {n : Nat} (hn : n ≤ 8) (hR : R E hints s σ) (he : Encodable E hints)
    {a pc sp' : BitVec 64} {v : BitVec (8 * n)}
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := gprSet (σ.regs.insert .rip pc) .rsp sp', mem := wrN n σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a n v.toInt)
    (hregs : s'.data.regs = s.data.regs.set64 .rsp sp') (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_storeN hwin hd⟩
  · refine R.of_storeN hn hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ ?_
    · refine RegsAgree.set hR.regs .rsp _ hregs hz (fun q => ?_) ?_
      · by_cases hq : Reg64.rsp = q
        · subst hq; rw [gprGet?_gprSet_self, gprGet?_gprSet_self]
        · rw [gprGet?_gprSet_ne _ _ hq, gprGet?_gprSet_ne _ _ hq, gprGet?_insert_rip]
      · rw [get?_zmms_gprSet, get?_insert_ne (by decide)]
    · rw [rflags_gprSet, get?_insert_ne (by decide)]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip_gpr hR.mode .rsp _ _ rfl
  · exact frame_of_storeN hwin rfl (fun q hq => frame_rip_gpr _ .rsp _ _
      (gpr_ne_of_not_tracked hq .rsp).symm (Model.not_tracked_ne hq).2) hf
      (by rw [rflags_gprSet, get?_insert_ne (by decide)]; exact hf) rfl

end Post

end KrakenRefinement.Sim.PushPop
