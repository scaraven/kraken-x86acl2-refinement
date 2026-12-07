import KrakenRefinement.Sim.Bridge.Basic
import KrakenRefinement.Statement.MemSpec

/-!
# Bridge library, part 4: 8-byte loads and stores

Kraken (`MachineData.load`/`store`, `Mem.loadInt`/`storeInt`) against the model (`rbAcc`,
`wr64`, Model/LittleEndian):

* values: `rbAcc8_ofBytes` (the model's 8-byte read of Kraken's bytes is Kraken's `Int.ofBytes`
  value), `toBytes8_toBitVec` (Kraken's stored byte `j` is the model's `wbByte v j`);
* Kraken steps: `load64_all`, `store64_all` (under `Effects.All`, a load or store either hits the
  data memory or the postcondition is `False`);
* `MemAgree.load`: the model holds the loaded bytes, at canonical addresses;
* after a store: `MemAgree.store`, `mem_storeInt` (same domain), `CodeAt.store` (code bytes are
  never written: `CodeDisjoint` plus canonicity), `R.of_store`, `frame_of_store`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Little-endian values -/

theorem int_ofBytes_eq (bs : List UInt8) : Int.ofBytes bs = (Nat.ofBytes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [Int.ofBytes_cons, Nat.ofBytes_cons, ih]; omega

theorem testBit_ofBytes (bs : List UInt8) (i : Nat) :
    (Nat.ofBytes bs).testBit i = (bs[i / 8]?.getD 0).toNat.testBit (i % 8) := by
  induction bs generalizing i with
  | nil => simp [Nat.ofBytes]
  | cons b bs ih =>
    rw [Nat.ofBytes_cons, Nat.mul_comm, show (256 : Nat) = 2 ^ 8 from rfl,
      Nat.testBit_two_pow_mul_add _ (by simpa using b.toNat_lt)]
    by_cases hi : i < 8
    · simp [hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · simp only [hi, ↓reduceIte]
      rw [ih]
      have h1 : i / 8 = (i - 8) / 8 + 1 := by omega
      have h2 : i % 8 = (i - 8) % 8 := by omega
      simp [h1, h2]

/-- The model's 8-byte read of Kraken's bytes is Kraken's loaded value. -/
theorem rbAcc8_ofBytes (bs : List UInt8) :
    rbAcc 8 (fun j => (bs[j]?.getD 0).toBitVec) 8 = BitVec.ofInt 64 (Int.ofBytes bs) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rbAcc 8 _ hi, int_ofBytes_eq, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat,
    testBit_ofBytes]
  simp [hi]
  rfl

/-- Bytes are determined by the model's 8-byte read. -/
theorem byte_eq_of_rbAcc_eq {f g : Nat → BitVec 8} (h : rbAcc 8 f 8 = rbAcc 8 g 8) {j : Nat}
    (hj : j < 8) : f j = g j := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have := congrArg (·.getLsbD (8 * j + b)) h
  rw [getLsbD_rbAcc 8 f (by omega), getLsbD_rbAcc 8 g (by omega)] at this
  rwa [show (8 * j + b) / 8 = j by omega, show (8 * j + b) % 8 = b by omega] at this

/-- Byte `j` of Kraken's 8-byte store of `v` is the model's `wbByte v j`. -/
theorem toBytes8_toBitVec (v : BitVec 64) {j : Nat} (hj : j < 8) :
    ((Int.toBytes 8 v.toInt)[j]?.getD 0).toBitVec = wbByte (n := 8) v j :=
  byte_eq_of_rbAcc_eq (f := fun j => ((Int.toBytes 8 v.toInt)[j]?.getD 0).toBitVec)
    (by rw [rbAcc8_ofBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl, rbAcc_wbByte]) hj

/-! ## Kraken loads and stores -/

theorem mapM_map_some {α : Type} {f : α → Option UInt8} : ∀ {l : List α} {bs : List UInt8},
    (l.map f).mapM id = some bs → bs.length = l.length ∧ ∀ j (hj : j < l.length), f l[j] = bs[j]?
  | [], bs, h => by
    simp at h; subst h; simp
  | a :: l, bs, h => by
    simp only [List.map_cons, List.mapM_cons] at h
    cases hb : f a with
    | none => simp [hb] at h
    | some b =>
      cases hr : (l.map f).mapM id with
      | none => simp [hb, hr] at h
      | some bs' =>
        simp only [hb, hr] at h
        cases (show some (b :: bs') = some bs from h)
        obtain ⟨hl, hj⟩ := mapM_map_some hr
        refine ⟨by simp [hl], fun j hj' => ?_⟩
        cases j with
        | zero => simpa using hb
        | succ j => simpa using hj j (by simpa using hj')

theorem loadBytes_some {m : DataMem} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : Mem.loadBytes m a n = some bs) :
    bs.length = n ∧ ∀ j < n, m[a + BitVec.ofNat 64 j]? = some (bs[j]?.getD 0) := by
  obtain ⟨hl, hb⟩ := mapM_map_some h
  simp only [List.length_range] at hl
  refine ⟨hl, fun j hj => ?_⟩
  have := hb j (by simpa using hj)
  simp only [List.getElem_range, Std.ExtHashMap.get?_eq_getElem?] at this
  rw [this, List.getElem?_eq_getElem (by omega)]
  rfl

/-- A Kraken 8-byte load under `Effects.All`: it hits the data memory, and the continuation gets
Kraken's little-endian value. -/
theorem load64_all {d : MachineData} {addr : BitVec 64} {ret : BitVec 64 → MachineData → Effects}
    {P : MachineState → Prop} (h : (d.load addr .W64 ret).All P) :
    ∃ bs, Mem.loadBytes d.dmem addr 8 = some bs ∧
      (ret (BitVec.ofInt 64 (Int.ofBytes bs)) d).All P := by
  unfold MachineData.load at h
  rw [Effects.All_require_read_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 8 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

/-- A Kraken 8-byte store under `Effects.All`: all 8 bytes are in the data memory, and the
continuation gets `storeInt`. -/
theorem store64_all {d : MachineData} {addr : BitVec 64} {v : BitVec 64}
    {ret : MachineData → Effects} {P : MachineState → Prop}
    (h : (d.store addr (w := .W64) v ret).All P) :
    (∃ bs, Mem.loadBytes d.dmem addr 8 = some bs) ∧
      (ret { d with dmem := Mem.storeInt d.dmem addr 8 v.toInt }).All P := by
  unfold MachineData.store at h
  rw [Effects.All_require_write_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 8 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨⟨bs, rfl⟩, by simpa [hl] using h⟩

theorem getElem?_storeInt (m : DataMem) (a : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 64) (x : Int)
    (p : BitVec 64) :
    (Mem.storeInt m a n x)[p]? = (Int.toBytes n x)[(p - a).toNat]?.or m[p]? := by
  rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    get?_At _ _ _ (by rw [Int.toBytes_length]; exact hn)]

/-- The window of an 8-byte access, as `Nat` offsets. -/
theorem sub_toNat_lt_of_eq {a p : BitVec 64} {j : Nat} (hj : j < 8)
    (h : p = a + BitVec.ofNat 64 j) : (p - a).toNat = j := by
  subst h
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

theorem eq_add_of_sub_toNat {a p : BitVec 64} : p = a + BitVec.ofNat 64 (p - a).toNat := by
  have : BitVec.ofNat 64 (p - a).toNat = p - a :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
  rw [this, BitVec.add_comm, BitVec.sub_add_cancel]

/-! ## The model side of a load -/

theorem MemAgree.load {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)} {a : BitVec 64}
    {bs : List UInt8} (h : MemAgree m xm) (hl : Mem.loadBytes m a 8 = some bs) :
    (∀ k ≤ 7, Canonical (a + BitVec.ofNat 64 k)) ∧
      ∀ k < 8, xm[memKey (a + BitVec.ofNat 64 k)]? = some ((bs[k]?.getD 0).toBitVec) := by
  obtain ⟨-, hb⟩ := loadBytes_some hl
  exact ⟨fun k hk => (h _ _ (hb k (by omega))).1, fun k hk => (h _ _ (hb k hk)).2⟩

/-! ## After a store -/

theorem mem_of_loadBytes {m : DataMem} {a : BitVec 64} {bs : List UInt8}
    (hl : Mem.loadBytes m a 8 = some bs) : ∀ j < 8, a + BitVec.ofNat 64 j ∈ m := fun j hj => by
  have := (loadBytes_some hl).2 j hj
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [this])

/-- A store inside the data memory keeps its domain. -/
theorem mem_storeInt {m : DataMem} {a : BitVec 64} {x : Int}
    (hwin : ∀ j < 8, a + BitVec.ofNat 64 j ∈ m) (p : BitVec 64) :
    p ∈ Mem.storeInt m a 8 x ↔ p ∈ m := by
  rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
    mem_At_iff, Int.toBytes_length]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact h
    · exact hwin i hi
  · exact Or.inl

/-- `MemAgree` after Kraken's 8-byte store and the model's `wr64` of the same value. -/
theorem MemAgree.store {m : DataMem} {xm : Std.ExtHashMap Nat (BitVec 8)} {a v : BitVec 64}
    (h : MemAgree m xm) (hwin : ∀ j < 8, a + BitVec.ofNat 64 j ∈ m) :
    MemAgree (Mem.storeInt m a 8 v.toInt) (wr64 xm a v) := by
  have hcw : ∀ j < 8, Canonical (a + BitVec.ofNat 64 j) := fun j hj =>
    (h _ _ (Std.ExtHashMap.getElem?_eq_some_getElem (hwin j hj))).1
  intro p b hp
  rw [getElem?_storeInt m a 8 (by decide) _ p] at hp
  by_cases hin : (p - a).toNat < 8
  · have hpa : p = a + BitVec.ofNat 64 (p - a).toNat := eq_add_of_sub_toNat
    have hb : (Int.toBytes 8 v.toInt)[(p - a).toNat]? = some b := by
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hin)] at hp ⊢
      simpa using hp
    refine ⟨hpa ▸ hcw _ hin, ?_⟩
    rw [hpa, getElem?_wr64_self xm a v hin, ← toBytes8_toBitVec v hin, hb]
    rfl
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or] at hp
    obtain ⟨hc, hx⟩ := h p b hp
    refine ⟨hc, ?_⟩
    rw [getElem?_wr64_of_ne xm a v (fun k hk e => hin ?_), hx]
    have := memKey_inj (hcw k hk) hc e
    rw [sub_toNat_lt_of_eq hk this.symm]; exact hk

variable [SailChoice]

section Host
variable [Host] {E : Encoder} {hints : Nat → E.Hint}

omit [SailChoice] in
/-- A code byte is at a canonical address. -/
theorem canonical_byteAddr (he : Encodable E hints) {k j : Nat}
    (hj : j < (codeBytes E hints k).length) : Canonical (byteAddr k j) := by
  unfold codeBytes at hj
  split at hj
  · next i hk =>
    obtain ⟨bs, hbs, hlen⟩ := he.1 k i hk
    rw [hbs, Option.getD_some, hlen] at hj
    exact he.2 k i hk j (Nat.le_of_lt hj)
  · simp at hj

/-- Code bytes are never overwritten by a store inside the data memory. -/
theorem CodeAt.store {m : DataMem} {σ : XState} {a v : BitVec 64} (hc : CodeAt E hints σ)
    (he : Encodable E hints) (hdisj : CodeDisjoint E hints m) (hmem : MemAgree m σ.mem)
    (hwin : ∀ j < 8, a + BitVec.ofNat 64 j ∈ m) {σ' : XState} (hσ : σ'.mem = wr64 σ.mem a v) :
    CodeAt E hints σ' := by
  intro k j hj
  rw [hσ, getElem?_wr64_of_ne _ a v (fun i hi e => ?_)]
  · exact hc k j hj
  · obtain ⟨b, hb⟩ : ∃ b, m[a + BitVec.ofNat 64 i]? = some b :=
      ⟨_, Std.ExtHashMap.getElem?_eq_some_getElem (hwin i hi)⟩
    have := memKey_inj (hmem _ _ hb).1 (canonical_byteAddr he hj) e
    exact hdisj k j hj (this ▸ hwin i hi)

/-- `R` after Kraken's store and the model's `wr64` at the same address. -/
theorem R.of_store {s s' : MachineState} {σ σ' : XState} (hR : R E hints s σ)
    (he : Encodable E hints) {a v : BitVec 64} (hwin : ∀ j < 8, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 8 v.toInt) (hm : σ'.mem = wr64 σ.mem a v)
    (hregs : RegsAgree s'.data σ') (hflags : FlagsAgree s'.data σ') (hpc : PcAgree s' σ')
    (hmode : UserMode64 σ') : R E hints s' σ' where
  regs := hregs
  flags := hflags
  pc := hpc
  dmem := hd ▸ hm ▸ MemAgree.store hR.dmem hwin
  code := CodeAt.store hR.code he hR.disj hR.dmem hwin hm
  disj := fun k j hj hm' => hR.disj k j hj ((mem_storeInt hwin _).mp (hd ▸ hm'))
  mode := hmode

end Host

omit [SailChoice] in
theorem sameDom_store {s s' : MachineState} {a : BitVec 64} {x : Int}
    (hwin : ∀ j < 8, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a 8 x) : SameDom s s' := fun p => by
  rw [hd]; exact mem_storeInt hwin p

/-- The `Frame` of a step that writes 8 bytes inside the data memory and changes only tracked
registers and rflags status bits. -/
theorem frame_of_store {s : MachineState} {σ σ' : XState} {a v : BitVec 64}
    (hwin : ∀ j < 8, a + BitVec.ofNat 64 j ∈ s.data.dmem) (hm : σ'.mem = wr64 σ.mem a v)
    (hr : ∀ r, ¬ Tracked r → σ'.regs.get? r = σ.regs.get? r) {f f' : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (hf' : σ'.regs.get? .rflags = some f')
    (hfm : f &&& ~~~flagMask = f' &&& ~~~flagMask) : Frame s σ σ' :=
  ⟨fun k hk => by rw [hm, getElem?_wr64_of_ne _ a v (fun i hi e => hk _ (hwin i hi) e.symm)], hr,
    f, f', hf, hf', hfm⟩

end KrakenRefinement.Sim
