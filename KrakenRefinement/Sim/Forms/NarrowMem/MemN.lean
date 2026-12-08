import KrakenRefinement.Sim.Lib.Store32
import KrakenRefinement.Sim.Lib.Post
import KrakenRefinement.Model.Forms.NarrowMem.Mem

/-!
# B4 `NarrowMem`: `n`-byte loads and stores, Kraken against the model

The `n`-byte twins (`n ≤ 8`) of the 4-byte store bridge (`Sim/Lib/Store32.lean`) and the 4-byte
load facts (`Sim/Lib/MovLoad32.lean`), with the model's `wrN n`; B4 uses `n = 1, 2`:
* values: `rbAccN_ofBytes`, `toBytesN_toBitVec`;
* Kraken steps: `store8_all`, `store16_all`, `load8_all`, `load16_all`;
* after a store: `MemAgree.storeN`, `mem_storeIntN`, `CodeAt.storeN`, `R.of_storeN`,
  `sameDom_storeN`, `frame_of_storeN`, and `sim_storeN_rip` (the conclusion of `InstrSimFor`
  for a one-step model run that writes `rip` and stores `n` bytes); `sim_storeN_flags_rip` also
  writes the status flags;
* loads: `MemAgree.loadN`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Sim.NarrowMem

/-- The model's `n`-byte read of Kraken's bytes is Kraken's loaded value. -/
theorem rbAccN_ofBytes (n : Nat) (bs : List UInt8) :
    rbAcc n (fun j => (bs[j]?.getD 0).toBitVec) n = BitVec.ofInt (8 * n) (Int.ofBytes bs) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rbAcc n _ hi, int_ofBytes_eq, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat,
    testBit_ofBytes]
  simp [hi]
  rfl

theorem byte_eq_of_rbAccN_eq {n : Nat} {f g : Nat → BitVec 8} (h : rbAcc n f n = rbAcc n g n)
    {j : Nat} (hj : j < n) : f j = g j := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have := congrArg (·.getLsbD (8 * j + b)) h
  rw [getLsbD_rbAcc n f (by omega), getLsbD_rbAcc n g (by omega)] at this
  rwa [show (8 * j + b) / 8 = j by omega, show (8 * j + b) % 8 = b by omega] at this

/-- Byte `j` of Kraken's `n`-byte store of `v` is the model's `wbByte v j`. -/
theorem toBytesN_toBitVec {n : Nat} (v : BitVec (8 * n)) {j : Nat} (hj : j < n) :
    ((Int.toBytes n v.toInt)[j]?.getD 0).toBitVec = wbByte (n := n) v j :=
  byte_eq_of_rbAccN_eq (f := fun j => ((Int.toBytes n v.toInt)[j]?.getD 0).toBitVec)
    (by rw [rbAccN_ofBytes, BitVec.ofInt_ofBytes_toBytes (8 * n) n rfl, rbAcc_wbByte]) hj

theorem store8_all {d : MachineData} {addr : BitVec 64} {v : BitVec 8}
    {ret : MachineData → Effects} {P : MachineState → Prop}
    (h : (d.store addr (w := .W8) v ret).All P) :
    (∃ bs, Mem.loadBytes d.dmem addr 1 = some bs) ∧
      (ret { d with dmem := Mem.storeInt d.dmem addr 1 v.toInt }).All P := by
  unfold MachineData.store at h
  rw [Effects.All_require_write_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 1 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨⟨bs, rfl⟩, by simpa [hl] using h⟩

theorem store16_all {d : MachineData} {addr : BitVec 64} {v : BitVec 16}
    {ret : MachineData → Effects} {P : MachineState → Prop}
    (h : (d.store addr (w := .W16) v ret).All P) :
    (∃ bs, Mem.loadBytes d.dmem addr 2 = some bs) ∧
      (ret { d with dmem := Mem.storeInt d.dmem addr 2 v.toInt }).All P := by
  unfold MachineData.store at h
  rw [Effects.All_require_write_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 2 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨⟨bs, rfl⟩, by simpa [hl] using h⟩

theorem load8_all {d : MachineData} {addr : BitVec 64} {ret : BitVec 8 → MachineData → Effects}
    {P : MachineState → Prop} (h : (d.load addr .W8 ret).All P) :
    ∃ bs, Mem.loadBytes d.dmem addr 1 = some bs ∧
      (ret (BitVec.ofInt 8 (Int.ofBytes bs)) d).All P := by
  unfold MachineData.load at h
  rw [Effects.All_require_read_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 1 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

theorem load16_all {d : MachineData} {addr : BitVec 64} {ret : BitVec 16 → MachineData → Effects}
    {P : MachineState → Prop} (h : (d.load addr .W16 ret).All P) :
    ∃ bs, Mem.loadBytes d.dmem addr 2 = some bs ∧
      (ret (BitVec.ofInt 16 (Int.ofBytes bs)) d).All P := by
  unfold MachineData.load at h
  rw [Effects.All_require_read_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 2 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

theorem MemAgree.loadN {n : Nat} {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)}
    {a : BitVec 64} {bs : List UInt8} (h : MemAgree m xm) (hl : Mem.loadBytes m a n = some bs) :
    (∀ k < n, Canonical (a + BitVec.ofNat 64 k)) ∧
      ∀ k < n, xm[memKey (a + BitVec.ofNat 64 k)]? = some ((bs[k]?.getD 0).toBitVec) := by
  obtain ⟨-, hb⟩ := loadBytes_some hl
  exact ⟨fun k hk => (h _ _ (hb k hk)).1, fun k hk => (h _ _ (hb k hk)).2⟩

theorem mem_of_loadBytesN {n : Nat} {m : DataMem} {a : BitVec 64} {bs : List UInt8}
    (hl : Mem.loadBytes m a n = some bs) : ∀ j < n, a + BitVec.ofNat 64 j ∈ m := fun j hj => by
  have := (loadBytes_some hl).2 j hj
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [this])

theorem mem_storeIntN {n : Nat} {m : DataMem} {a : BitVec 64} {x : Int}
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ m) (p : BitVec 64) :
    p ∈ Mem.storeInt m a n x ↔ p ∈ m := by
  rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
    mem_At_iff, Int.toBytes_length]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact h
    · exact hwin i hi
  · exact Or.inl

theorem MemAgree.storeN {n : Nat} (hn : n ≤ 8) {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)}
    {a : BitVec 64} {v : BitVec (8 * n)} (h : MemAgree m xm)
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ m) :
    MemAgree (Mem.storeInt m a n v.toInt) (wrN n xm a v) := by
  have hcw : ∀ j < n, Canonical (a + BitVec.ofNat 64 j) := fun j hj =>
    (h _ _ (Std.ExtHashMap.getElem?_eq_some_getElem (hwin j hj))).1
  intro p b hp
  rw [getElem?_storeInt m a n (by omega) _ p] at hp
  by_cases hin : (p - a).toNat < n
  · have hpa : p = a + BitVec.ofNat 64 (p - a).toNat := eq_add_of_sub_toNat
    have hb : (Int.toBytes n v.toInt)[(p - a).toNat]? = some b := by
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hin)] at hp ⊢
      simpa using hp
    refine ⟨hpa ▸ hcw _ hin, ?_⟩
    rw [hpa, getElem?_wrN_self hn xm a v hin, ← toBytesN_toBitVec v hin, hb]
    rfl
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or] at hp
    obtain ⟨hc, hx⟩ := h p b hp
    refine ⟨hc, ?_⟩
    rw [getElem?_wrN_of_ne n xm a v (fun k hk e => hin ?_), hx]
    have := memKey_inj (hcw k hk) hc e
    rw [sub_toNat_lt_of_eq (by omega) this.symm]; exact hk

variable [SailChoice]

section Host
variable [Host] {E : Encoder} {hints : Nat → E.Hint}

theorem CodeAt.storeN {n : Nat} {m : DataMem} {σ : XState} {a : BitVec 64} {v : BitVec (8 * n)}
    (hc : CodeAt E hints σ) (he : Encodable E hints) (hdisj : CodeDisjoint E hints m)
    (hmem : MemAgree m σ.mem) (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ m) {σ' : XState}
    (hσ : σ'.mem = wrN n σ.mem a v) : CodeAt E hints σ' := by
  intro k j hj
  rw [hσ, getElem?_wrN_of_ne n _ a v (fun i hi e => ?_)]
  · exact hc k j hj
  · obtain ⟨b, hb⟩ : ∃ b, m[a + BitVec.ofNat 64 i]? = some b :=
      ⟨_, Std.ExtHashMap.getElem?_eq_some_getElem (hwin i hi)⟩
    have := memKey_inj (hmem _ _ hb).1 (canonical_byteAddr he hj) e
    exact hdisj k j hj (this ▸ hwin i hi)

theorem R.of_storeN {n : Nat} (hn : n ≤ 8) {s s' : MachineState} {σ σ' : XState}
    (hR : R E hints s σ) (he : Encodable E hints) {a : BitVec 64} {v : BitVec (8 * n)}
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a n v.toInt) (hm : σ'.mem = wrN n σ.mem a v)
    (hregs : RegsAgree s'.data σ') (hflags : FlagsAgree s'.data σ') (hpc : PcAgree s' σ')
    (hmode : UserMode64 σ') : R E hints s' σ' where
  regs := hregs
  flags := hflags
  pc := hpc
  dmem := hd ▸ hm ▸ MemAgree.storeN hn hR.dmem hwin
  code := CodeAt.storeN hR.code he hR.disj hR.dmem hwin hm
  disj := fun k j hj hm' => hR.disj k j hj ((mem_storeIntN hwin _).mp (hd ▸ hm'))
  mode := hmode

end Host

omit [SailChoice] in
theorem sameDom_storeN {n : Nat} {s s' : MachineState} {a : BitVec 64} {x : Int}
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a n x) : SameDom s s' := fun p => by
  rw [hd]; exact mem_storeIntN hwin p

theorem frame_of_storeN {n : Nat} {s : MachineState} {σ σ' : XState} {a : BitVec 64}
    {v : BitVec (8 * n)} (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hm : σ'.mem = wrN n σ.mem a v)
    (hr : ∀ r, ¬ Tracked r → σ'.regs.get? r = σ.regs.get? r) {f f' : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (hf' : σ'.regs.get? .rflags = some f')
    (hfm : f &&& ~~~flagMask = f' &&& ~~~flagMask) : Frame s σ σ' :=
  ⟨fun k hk => by rw [hm, getElem?_wrN_of_ne n _ a v (fun i hi e => hk _ (hwin i hi) e.symm)],
    hr, f, f', hf, hf', hfm⟩

section Post
variable [Host] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState} {σ : XState}
  {Q : MachineState → Prop}

/-- One model step writing `rip` with `pc` and storing the `n` bytes of `v` at `a` with `wrN`;
Kraken stores at the same address (inside its data memory) and keeps everything else. -/
theorem sim_storeN_rip {n : Nat} (hn : n ≤ 8) (hR : R E hints s σ) (he : Encodable E hints)
    {a pc : BitVec 64} {v : BitVec (8 * n)} (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := σ.regs.insert .rip pc, mem := wrN n σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a n v.toInt)
    (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_storeN hwin hd⟩
  · refine R.of_storeN hn hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ ?_
    · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip hR.mode _ rfl
  · exact frame_of_storeN hwin rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

/-- `sim_storeN_rip` with the status flags written as `updFlags f c p a z s o` (and the choice
source possibly advanced); Kraken's status is the same six Booleans. -/
theorem sim_storeN_flags_rip {n : Nat} (hn : n ≤ 8) (hR : R E hints s σ) (he : Encodable E hints)
    {ad pc : BitVec 64} {v : BitVec (8 * n)} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (c p a z sf o : Bool) (cs : SailChoice.src.α)
    (hwin : ∀ j < n, ad + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with
        regs := (σ.regs.insert .rflags (updFlags f (bool_to_bits c) (bool_to_bits p)
          (bool_to_bits a) (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o))).insert .rip pc
        mem := wrN n σ.mem ad v
        choiceState := cs })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem ad n v.toInt)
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
    frame_of_storeN hwin rfl hfr hf hfl' (updFlags_mask ..).symm, sameDom_storeN hwin hd⟩
  refine R.of_storeN hn hR he hwin hd rfl ?_ ?_ ⟨?_, hcan⟩ ?_
  · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
    · simp only [gprGet?_insert_rip, gprGet?_insert_rflags]
    · rw [get?_insert_ne (by decide), get?_insert_ne (by decide)]
  · exact FlagsAgree.upd hR.flags hf c p a z sf o hfl' hs hdf
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]
  · exact UserMode64.of_regs hR.mode hfr hf hfl' (updFlags_mask ..).symm

end Post

end KrakenRefinement.Sim.NarrowMem
