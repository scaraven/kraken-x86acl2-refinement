import KrakenRefinement.Sim.Bridge.Regs
import KrakenRefinement.Sim.Bridge.Flags
import KrakenRefinement.Sim.Bridge.Mem

/-!
# Bridge library, part 6: shared steps of the per-form proofs

* `bytes_getD`, `prefix_bytes`: the fetched bytes in `getD` form, and the first two of them.
* `sim_gpr_rip`: the conclusion of `InstrSimFor` for a one-step model run that writes one GPR and
  `rip` (loads, `ret`), with Kraken's successor changing only that register and the pc.
* `sim_store_rip`: the same for a model run that writes `rip` and stores 8 bytes with `wr64`
  (stores), with Kraken's successor changing only its data memory (by `Mem.storeInt`) and the pc.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Fetched bytes -/

section Bytes
variable [SailChoice] {σ : XState} {pc : BitVec 64} {bs : List UInt8}

/-- The fetched bytes (`fetch`) with `getD` in place of the bounds-checked index. -/
theorem bytes_getD
    (h : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (j : Nat) (hj : j < bs.length) :
    σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) := by
  rw [List.getElem?_eq_getElem hj]; exact h j hj

/-- The first two fetched bytes, from the first two entries of the byte list. -/
theorem prefix_bytes {x y : UInt8}
    (h : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hp : bs[0]? = some x ∧ bs[1]? = some y) :
    σ.mem[memKey pc]? = some x.toBitVec ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some y.toBitVec := by
  have hlen : 1 < bs.length := (List.getElem?_eq_some_iff.mp hp.2).1
  have h0 := bytes_getD h 0 (by omega)
  have h1 := bytes_getD h 1 hlen
  rw [hp.1] at h0
  rw [hp.2] at h1
  exact ⟨by simpa using h0, h1⟩

end Bytes

/-! ## The conclusion of `InstrSimFor` -/

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing GPR `d` with `v` and `rip` with `pc`; Kraken writes the same register
and keeps everything else of its data. -/
theorem sim_gpr_rip (hR : R E hints s σ) (d : Reg64) {v pc : BitVec 64}
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (gprSet σ.regs d v).insert .rip pc })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs.set64 d v) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun a => by rw [hdmem]⟩
  · refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ hdmem rfl ?_
    · refine RegsAgree.set hR.regs d _ hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide), get?_zmms_gprSet]
    · rw [get?_insert_ne (by decide), rflags_gprSet]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_gpr_rip hR.mode d _ _ rfl
  · refine frame_of_regs rfl (fun q hq => ?_) hf
      (by rw [get?_insert_ne (by decide), rflags_gprSet]; exact hf) rfl
    exact frame_gpr_rip _ d _ _ (gpr_ne_of_not_tracked hq d).symm (Model.not_tracked_ne hq).2

/-- One model step writing `rip` with `pc` and storing `v` at `a` with `wr64`; Kraken stores at
the same address (inside its data memory) and keeps everything else of its data. -/
theorem sim_store_rip (hR : R E hints s σ) (he : Encodable E hints) {a v pc : BitVec 64}
    (hwin : ∀ j < 8, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := σ.regs.insert .rip pc, mem := wr64 σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 8 v.toInt)
    (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_store hwin hd⟩
  · refine R.of_store hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ ?_
    · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip hR.mode _ rfl
  · exact frame_of_store hwin rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end Post

end KrakenRefinement.Sim
