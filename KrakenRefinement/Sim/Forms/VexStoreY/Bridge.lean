import KrakenRefinement.Sim.Forms.Sse.Mem
import KrakenRefinement.Model.Forms.Vex.StoreY

/-!
# Stage P4 (round 4): Kraken's 32-byte vector store against the model's

The 32-byte twins of the 16-byte store lemmas of `Sim/Forms/Sse/Mem.lean`, for the VEX.256
stores that the I-7 translator fix made provable (`Model/Forms/Vex/StoreY.lean`):

* `storeAvx_all256`: what Kraken's `storeAvx` at 32 bytes gives when its outcome satisfies
  `Effects.All`: the address is 32-byte aligned if the alignment check is on, and the 32 bytes are
  in the data memory;
* `MemAgree.store32`, `R.of_store32`, `sim_store32_rip`: the store bridge for the model's
  `wrN 32`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Sse

theorem storeAvx_all256 {d : MachineData} {addr : BitVec 64} {v : BitVec 256}
    {ret : MachineData → Effects} {ca : Bool} {P : MachineState → Prop}
    (h : (d.storeAvx addr (w := .W256) v ret ca).All P) :
    (ca = true → isAligned 32 addr = true) ∧
      (∃ bs, Mem.loadBytes d.dmem addr 32 = some bs) ∧
      (ret { d with dmem := Mem.storeInt d.dmem addr 32 v.toInt }).All P := by
  unfold MachineData.storeAvx at h
  by_cases hal : (ca && !isAligned 32 addr) = true
  · simp only [AvxWidth.bytes, hal, ↓reduceIte, Effects.All] at h
  · simp only [AvxWidth.bytes, hal, Bool.false_eq_true, ↓reduceIte,
      Effects.All_require_write_access] at h
    refine ⟨fun hc => by simpa [hc] using hal, ?_⟩
    simp only [Mem.loadInt] at h
    cases hl : Mem.loadBytes d.dmem addr 32 with
    | none => simp [hl, Effects.All] at h
    | some bs => exact ⟨⟨bs, rfl⟩, by simpa [hl] using h⟩

theorem sub_toNat_lt32_of_eq {a p : BitVec 64} {j : Nat} (hj : j < 32)
    (h : p = a + BitVec.ofNat 64 j) : (p - a).toNat = j := by
  subst h
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

theorem MemAgree.store32 {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)}
    {a : BitVec 64} {v : BitVec (8 * 32)} (h : MemAgree m xm)
    (hwin : ∀ j < 32, a + BitVec.ofNat 64 j ∈ m) :
    MemAgree (Mem.storeInt m a 32 v.toInt) (wrN 32 xm a v) := by
  have hcw : ∀ j < 32, Canonical (a + BitVec.ofNat 64 j) := fun j hj =>
    (h _ _ (Std.ExtHashMap.getElem?_eq_some_getElem (hwin j hj))).1
  intro p b hp
  rw [getElem?_storeInt m a 32 (by omega) _ p] at hp
  by_cases hin : (p - a).toNat < 32
  · have hpa : p = a + BitVec.ofNat 64 (p - a).toNat := eq_add_of_sub_toNat
    have hb : (Int.toBytes 32 v.toInt)[(p - a).toNat]? = some b := by
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hin)] at hp ⊢
      simpa using hp
    refine ⟨hpa ▸ hcw _ hin, ?_⟩
    rw [hpa, getElem?_wrN32_self xm a v hin, ← toBytesN_toBitVec v hin, hb]
    rfl
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or] at hp
    obtain ⟨hc, hx⟩ := h p b hp
    refine ⟨hc, ?_⟩
    rw [getElem?_wrN_of_ne 32 xm a v (fun k hk e => hin ?_), hx]
    have := memKey_inj (hcw k hk) hc e
    rw [sub_toNat_lt32_of_eq (by omega) this.symm]; exact hk

variable [SailChoice]

section Host
variable [Host] {E : Encoder} {hints : Nat → E.Hint}

theorem R.of_store32 {s s' : MachineState} {σ σ' : XState}
    (hR : R E hints s σ) (he : Encodable E hints) {a : BitVec 64} {v : BitVec (8 * 32)}
    (hwin : ∀ j < 32, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 32 v.toInt) (hm : σ'.mem = wrN 32 σ.mem a v)
    (hregs : RegsAgree s'.data σ') (hflags : FlagsAgree s'.data σ') (hpc : PcAgree s' σ')
    (hmode : UserMode64 σ') : R E hints s' σ' where
  regs := hregs
  flags := hflags
  pc := hpc
  dmem := hd ▸ hm ▸ MemAgree.store32 hR.dmem hwin
  code := CodeAt.storeN hR.code he hR.disj hR.dmem hwin hm
  disj := fun k j hj hm' => hR.disj k j hj ((mem_storeIntN hwin _).mp (hd ▸ hm'))
  mode := hmode

variable {s s' : MachineState} {σ : XState} {Q : MachineState → Prop}

/-- One model step writing `rip` with `pc` and storing the 32 bytes of `v` at `a` with `wrN`;
Kraken stores at the same address (inside its data memory) and keeps everything else. -/
theorem sim_store32_rip (hR : R E hints s σ) (he : Encodable E hints)
    {a pc : BitVec 64} {v : BitVec (8 * 32)}
    (hwin : ∀ j < 32, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := σ.regs.insert .rip pc, mem := wrN 32 σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 32 v.toInt)
    (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_storeN hwin hd⟩
  · refine R.of_store32 hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ ?_
    · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip hR.mode _ rfl
  · exact frame_of_storeN hwin rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end Host

end KrakenRefinement.Sim.Sse
