import KrakenRefinement.Sim.Lib.MovLoad32
import KrakenRefinement.Model.Lib.MovStore32

/-!
# Stage C1 library: 4-byte stores, Kraken against the model

The 4-byte twins of the pilot's 8-byte store bridge (`Sim/Bridge/Mem.lean`, `Sim/Bridge/Post.lean`):
* values: `toBytes4_toBitVec` (Kraken's stored byte `j` is the model's `wbByte v j`);
* Kraken step: `store32_all` (a 4-byte `MachineData.store` under `Effects.All`);
* after the store: `MemAgree.store4` (Kraken's `Mem.storeInt _ _ 4` against `wr32`),
  `mem_storeInt4`, `CodeAt.store4`, `R.of_store4`, `sameDom_store4`, `frame_of_store4`;
* `sim_store4_rip`: the conclusion of `InstrSimFor` for a one-step model run that writes `rip`
  and stores 4 bytes with `wr32`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- Bytes are determined by the model's 4-byte read. -/
theorem byte_eq_of_rbAcc4_eq {f g : Nat → BitVec 8} (h : rbAcc 4 f 4 = rbAcc 4 g 4) {j : Nat}
    (hj : j < 4) : f j = g j := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have := congrArg (·.getLsbD (8 * j + b)) h
  rw [getLsbD_rbAcc 4 f (by omega), getLsbD_rbAcc 4 g (by omega)] at this
  rwa [show (8 * j + b) / 8 = j by omega, show (8 * j + b) % 8 = b by omega] at this

/-- Byte `j` of Kraken's 4-byte store of `v` is the model's `wbByte v j`. -/
theorem toBytes4_toBitVec (v : BitVec 32) {j : Nat} (hj : j < 4) :
    ((Int.toBytes 4 v.toInt)[j]?.getD 0).toBitVec = wbByte (n := 4) v j :=
  byte_eq_of_rbAcc4_eq (f := fun j => ((Int.toBytes 4 v.toInt)[j]?.getD 0).toBitVec)
    (by rw [rbAcc4_ofBytes, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, rbAcc_wbByte]) hj

/-- A Kraken 4-byte store under `Effects.All`: all 4 bytes are in the data memory, and the
continuation gets `storeInt`. -/
theorem store32_all {d : MachineData} {addr : BitVec 64} {v : BitVec 32}
    {ret : MachineData → Effects} {P : MachineState → Prop}
    (h : (d.store addr (w := .W32) v ret).All P) :
    (∃ bs, Mem.loadBytes d.dmem addr 4 = some bs) ∧
      (ret { d with dmem := Mem.storeInt d.dmem addr 4 v.toInt }).All P := by
  unfold MachineData.store at h
  rw [Effects.All_require_write_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 4 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨⟨bs, rfl⟩, by simpa [hl] using h⟩

theorem mem_of_loadBytes4 {m : DataMem} {a : BitVec 64} {bs : List UInt8}
    (hl : Mem.loadBytes m a 4 = some bs) : ∀ j < 4, a + BitVec.ofNat 64 j ∈ m := fun j hj => by
  have := (loadBytes_some hl).2 j hj
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [this])

/-- A 4-byte store inside the data memory keeps its domain. -/
theorem mem_storeInt4 {m : DataMem} {a : BitVec 64} {x : Int}
    (hwin : ∀ j < 4, a + BitVec.ofNat 64 j ∈ m) (p : BitVec 64) :
    p ∈ Mem.storeInt m a 4 x ↔ p ∈ m := by
  rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
    mem_At_iff, Int.toBytes_length]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact h
    · exact hwin i hi
  · exact Or.inl

/-- `MemAgree` after Kraken's 4-byte store and the model's `wr32` of the same value. -/
theorem MemAgree.store4 {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)} {a : BitVec 64}
    {v : BitVec 32} (h : MemAgree m xm) (hwin : ∀ j < 4, a + BitVec.ofNat 64 j ∈ m) :
    MemAgree (Mem.storeInt m a 4 v.toInt) (wr32 xm a v) := by
  have hcw : ∀ j < 4, Canonical (a + BitVec.ofNat 64 j) := fun j hj =>
    (h _ _ (Std.ExtHashMap.getElem?_eq_some_getElem (hwin j hj))).1
  intro p b hp
  rw [getElem?_storeInt m a 4 (by decide) _ p] at hp
  by_cases hin : (p - a).toNat < 4
  · have hpa : p = a + BitVec.ofNat 64 (p - a).toNat := eq_add_of_sub_toNat
    have hb : (Int.toBytes 4 v.toInt)[(p - a).toNat]? = some b := by
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hin)] at hp ⊢
      simpa using hp
    refine ⟨hpa ▸ hcw _ hin, ?_⟩
    rw [hpa, getElem?_wr32_self xm a v hin, ← toBytes4_toBitVec v hin, hb]
    rfl
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or] at hp
    obtain ⟨hc, hx⟩ := h p b hp
    refine ⟨hc, ?_⟩
    rw [getElem?_wr32_of_ne xm a v (fun k hk e => hin ?_), hx]
    have := memKey_inj (hcw k hk) hc e
    rw [sub_toNat_lt_of_eq (by omega) this.symm]; exact hk

variable [SailChoice]

section Host
variable [Host] {E : Encoder} {hints : Nat → E.Hint}

/-- Code bytes are never overwritten by a 4-byte store inside the data memory. -/
theorem CodeAt.store4 {m : DataMem} {σ : XState} {a : BitVec 64} {v : BitVec 32}
    (hc : CodeAt E hints σ) (he : Encodable E hints) (hdisj : CodeDisjoint E hints m)
    (hmem : MemAgree m σ.mem) (hwin : ∀ j < 4, a + BitVec.ofNat 64 j ∈ m) {σ' : XState}
    (hσ : σ'.mem = wr32 σ.mem a v) : CodeAt E hints σ' := by
  intro k j hj
  rw [hσ, getElem?_wr32_of_ne _ a v (fun i hi e => ?_)]
  · exact hc k j hj
  · obtain ⟨b, hb⟩ : ∃ b, m[a + BitVec.ofNat 64 i]? = some b :=
      ⟨_, Std.ExtHashMap.getElem?_eq_some_getElem (hwin i hi)⟩
    have := memKey_inj (hmem _ _ hb).1 (canonical_byteAddr he hj) e
    exact hdisj k j hj (this ▸ hwin i hi)

/-- `R` after Kraken's 4-byte store and the model's `wr32` at the same address. -/
theorem R.of_store4 {s s' : MachineState} {σ σ' : XState} (hR : R E hints s σ)
    (he : Encodable E hints) {a : BitVec 64} {v : BitVec 32}
    (hwin : ∀ j < 4, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 4 v.toInt) (hm : σ'.mem = wr32 σ.mem a v)
    (hregs : RegsAgree s'.data σ') (hflags : FlagsAgree s'.data σ') (hpc : PcAgree s' σ')
    (hmode : UserMode64 σ') : R E hints s' σ' where
  regs := hregs
  flags := hflags
  pc := hpc
  dmem := hd ▸ hm ▸ MemAgree.store4 hR.dmem hwin
  code := CodeAt.store4 hR.code he hR.disj hR.dmem hwin hm
  disj := fun k j hj hm' => hR.disj k j hj ((mem_storeInt4 hwin _).mp (hd ▸ hm'))
  mode := hmode

end Host

omit [SailChoice] in
theorem sameDom_store4 {s s' : MachineState} {a : BitVec 64} {x : Int}
    (hwin : ∀ j < 4, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 4 x) : SameDom s s' := fun p => by
  rw [hd]; exact mem_storeInt4 hwin p

/-- The `Frame` of a step that writes 4 bytes inside the data memory and changes only tracked
registers and rflags status bits. -/
theorem frame_of_store4 {s : MachineState} {σ σ' : XState} {a : BitVec 64} {v : BitVec 32}
    (hwin : ∀ j < 4, a + BitVec.ofNat 64 j ∈ s.data.dmem) (hm : σ'.mem = wr32 σ.mem a v)
    (hr : ∀ r, ¬ Tracked r → σ'.regs.get? r = σ.regs.get? r) {f f' : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (hf' : σ'.regs.get? .rflags = some f')
    (hfm : f &&& ~~~flagMask = f' &&& ~~~flagMask) : Frame s σ σ' :=
  ⟨fun k hk => by rw [hm, getElem?_wr32_of_ne _ a v (fun i hi e => hk _ (hwin i hi) e.symm)], hr,
    f, f', hf, hf', hfm⟩

section Post
variable [Host] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState} {σ : XState}
  {Q : MachineState → Prop}

/-- One model step writing `rip` with `pc` and storing the 4 bytes of `v` at `a` with `wr32`;
Kraken stores at the same address (inside its data memory) and keeps everything else of its
data. -/
theorem sim_store4_rip (hR : R E hints s σ) (he : Encodable E hints) {a pc : BitVec 64}
    {v : BitVec 32} (hwin : ∀ j < 4, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := σ.regs.insert .rip pc, mem := wr32 σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 4 v.toInt)
    (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_store4 hwin hd⟩
  · refine R.of_store4 hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ ?_
    · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip hR.mode _ rfl
  · exact frame_of_store4 hwin rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end Post

end KrakenRefinement.Sim
