import KrakenRefinement.Sim.Forms.NarrowMem.MemN
import KrakenRefinement.Model.Forms.Sse.Mem

/-!
# Legacy SSE memory operands: Kraken's 16-byte vector accesses against the model's

* `loadAvx_all`, `storeAvx_all`: what Kraken's `loadAvx`/`storeAvx` at 16 bytes give when their
  outcome satisfies `Effects.All`: the address is 16-byte aligned if the alignment check is on
  (an unaligned access is `gp_unaligned`, whose `All` is `False`), and the 16 bytes are in the
  data memory (otherwise the access is `unimplemented`, again `False`); `loadAvx_intro`,
  `storeAvx_intro` are the converses, for non-vacuity witnesses;
* `MemAgree.store16`, `R.of_store16`, `sim_store16_rip`: the 16-byte twins of the `n ≤ 8`
  store bridge of `Sim/Forms/NarrowMem/MemN.lean` (the model's `wrN 16`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Sse

/-! ## Kraken's 16-byte accesses -/

theorem loadAvx_all {d : MachineData} {addr : BitVec 64}
    {ret : BitVec 128 → MachineData → Effects} {ca : Bool} {P : MachineState → Prop}
    (h : (d.loadAvx addr .W128 ret ca).All P) :
    (ca = true → isAligned 16 addr = true) ∧ ∃ bs, Mem.loadBytes d.dmem addr 16 = some bs ∧
      (ret (BitVec.ofInt 128 (Int.ofBytes bs)) d).All P := by
  unfold MachineData.loadAvx at h
  by_cases hal : (ca && !isAligned 16 addr) = true
  · simp only [hal, ↓reduceIte, Effects.All] at h
  · simp only [hal, Bool.false_eq_true, ↓reduceIte, Effects.All_require_read_access] at h
    refine ⟨fun hc => by simpa [hc] using hal, ?_⟩
    simp only [Mem.loadInt] at h
    cases hl : Mem.loadBytes d.dmem addr 16 with
    | none => simp [hl, Effects.All] at h
    | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

/-- The converse of `loadAvx_all`: an aligned (or unchecked) load that succeeds with bytes `bs`
continues with them. -/
theorem loadAvx_intro {d : MachineData} {addr : BitVec 64}
    {ret : BitVec 128 → MachineData → Effects} {ca : Bool} {P : MachineState → Prop}
    {bs : List UInt8} (hal : ca = true → isAligned 16 addr = true)
    (hl : Mem.loadBytes d.dmem addr 16 = some bs)
    (h : (ret (BitVec.ofInt 128 (Int.ofBytes bs)) d).All P) :
    (d.loadAvx addr .W128 ret ca).All P := by
  unfold MachineData.loadAvx
  have hc : (ca && !isAligned 16 addr) = false := by
    cases ca <;> simp_all
  simp only [hc, Bool.false_eq_true, ↓reduceIte, Effects.All_require_read_access, Mem.loadInt]
  rw [show (16 : Nat) = AvxWidth.W128.bytes from rfl] at hl
  simp only [hl, Option.map_some]
  exact h

theorem storeAvx_all {d : MachineData} {addr : BitVec 64} {v : BitVec 128}
    {ret : MachineData → Effects} {ca : Bool} {P : MachineState → Prop}
    (h : (d.storeAvx addr (w := .W128) v ret ca).All P) :
    (ca = true → isAligned 16 addr = true) ∧
      (∃ bs, Mem.loadBytes d.dmem addr 16 = some bs) ∧
      (ret { d with dmem := Mem.storeInt d.dmem addr 16 v.toInt }).All P := by
  unfold MachineData.storeAvx at h
  by_cases hal : (ca && !isAligned 16 addr) = true
  · simp only [hal, ↓reduceIte, Effects.All] at h
  · simp only [hal, Bool.false_eq_true, ↓reduceIte, Effects.All_require_write_access] at h
    refine ⟨fun hc => by simpa [hc] using hal, ?_⟩
    simp only [Mem.loadInt] at h
    cases hl : Mem.loadBytes d.dmem addr 16 with
    | none => simp [hl, Effects.All] at h
    | some bs => exact ⟨⟨bs, rfl⟩, by simpa [hl] using h⟩

/-- The converse of `storeAvx_all`: an aligned (or unchecked) store into 16 bytes of the data
memory continues with the stored memory. -/
theorem storeAvx_intro {d : MachineData} {addr : BitVec 64} {v : BitVec 128}
    {ret : MachineData → Effects} {ca : Bool} {P : MachineState → Prop} {bs : List UInt8}
    (hal : ca = true → isAligned 16 addr = true) (hl : Mem.loadBytes d.dmem addr 16 = some bs)
    (h : (ret { d with dmem := Mem.storeInt d.dmem addr 16 v.toInt }).All P) :
    (d.storeAvx addr (w := .W128) v ret ca).All P := by
  unfold MachineData.storeAvx
  have hc : (ca && !isAligned 16 addr) = false := by
    cases ca <;> simp_all
  simp only [hc, Bool.false_eq_true, ↓reduceIte, Effects.All_require_write_access, Mem.loadInt]
  rw [show (16 : Nat) = AvxWidth.W128.bytes from rfl] at hl
  simp only [hl, Option.map_some]
  exact h

/-! ## The 16-byte store bridge -/

theorem sub_toNat_lt16_of_eq {a p : BitVec 64} {j : Nat} (hj : j < 16)
    (h : p = a + BitVec.ofNat 64 j) : (p - a).toNat = j := by
  subst h
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

theorem MemAgree.store16 {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)}
    {a : BitVec 64} {v : BitVec (8 * 16)} (h : MemAgree m xm)
    (hwin : ∀ j < 16, a + BitVec.ofNat 64 j ∈ m) :
    MemAgree (Mem.storeInt m a 16 v.toInt) (wrN 16 xm a v) := by
  have hcw : ∀ j < 16, Canonical (a + BitVec.ofNat 64 j) := fun j hj =>
    (h _ _ (Std.ExtHashMap.getElem?_eq_some_getElem (hwin j hj))).1
  intro p b hp
  rw [getElem?_storeInt m a 16 (by omega) _ p] at hp
  by_cases hin : (p - a).toNat < 16
  · have hpa : p = a + BitVec.ofNat 64 (p - a).toNat := eq_add_of_sub_toNat
    have hb : (Int.toBytes 16 v.toInt)[(p - a).toNat]? = some b := by
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hin)] at hp ⊢
      simpa using hp
    refine ⟨hpa ▸ hcw _ hin, ?_⟩
    rw [hpa, getElem?_wrN16_self xm a v hin, ← toBytesN_toBitVec v hin, hb]
    rfl
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or] at hp
    obtain ⟨hc, hx⟩ := h p b hp
    refine ⟨hc, ?_⟩
    rw [getElem?_wrN_of_ne 16 xm a v (fun k hk e => hin ?_), hx]
    have := memKey_inj (hcw k hk) hc e
    rw [sub_toNat_lt16_of_eq (by omega) this.symm]; exact hk

variable [SailChoice]

section Host
variable [Host] {E : Encoder} {hints : Nat → E.Hint}

theorem R.of_store16 {s s' : MachineState} {σ σ' : XState}
    (hR : R E hints s σ) (he : Encodable E hints) {a : BitVec 64} {v : BitVec (8 * 16)}
    (hwin : ∀ j < 16, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 16 v.toInt) (hm : σ'.mem = wrN 16 σ.mem a v)
    (hregs : RegsAgree s'.data σ') (hflags : FlagsAgree s'.data σ') (hpc : PcAgree s' σ')
    (hmode : UserMode64 σ') : R E hints s' σ' where
  regs := hregs
  flags := hflags
  pc := hpc
  dmem := hd ▸ hm ▸ MemAgree.store16 hR.dmem hwin
  code := CodeAt.storeN hR.code he hR.disj hR.dmem hwin hm
  disj := fun k j hj hm' => hR.disj k j hj ((mem_storeIntN hwin _).mp (hd ▸ hm'))
  mode := hmode

variable {s s' : MachineState} {σ : XState} {Q : MachineState → Prop}

/-- One model step writing `rip` with `pc` and storing the 16 bytes of `v` at `a` with `wrN`;
Kraken stores at the same address (inside its data memory) and keeps everything else. -/
theorem sim_store16_rip (hR : R E hints s σ) (he : Encodable E hints)
    {a pc : BitVec 64} {v : BitVec (8 * 16)}
    (hwin : ∀ j < 16, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := σ.regs.insert .rip pc, mem := wrN 16 σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 16 v.toInt)
    (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_storeN hwin hd⟩
  · refine R.of_store16 hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ ?_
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
