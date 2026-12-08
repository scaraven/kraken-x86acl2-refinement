import KrakenRefinement.Statement.Main
import KrakenRefinement.Statement.UserInit

/-!
# `RTotalStatement` holds, for every encoder (DESIGN §3.7)

`rTotal E : RTotalStatement E`. The model state is built as DESIGN §3.7 describes:
* registers: `userInitVal`, except the GPRs, the vector registers, rip and rflags, which take
  Kraken's values (`regVal`); rflags is `0x202` with Kraken's seven flag bits set (`flagWord`);
* memory: every code byte at `memKey (byteAddr k j)` and every data byte at `memKey a`
  (`modelMem`), built by a fold of `insert` over one list of key-value pairs.

The list has a single value per key (`modelList_functional`): `memKey` is injective on
canonical addresses (`memKey_inj`), data addresses are canonical by hypothesis, code addresses by
`Encodable` (`canonical_byteAddr`), code and data addresses differ by `CodeDisjoint`, and two
code bytes at one address agree by `CodeConsistent`.

A `Std.ExtHashMap` cannot be iterated, so the data bytes are listed through a representative of
the quotient (`exists_list_iff`); the theorem is a `Prop`, so this choice costs nothing.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement

/-! ## Addresses -/

/-- `memKey` is injective on canonical addresses: a canonical address is the sign extension of
its low 48 bits. -/
theorem memKey_inj {a b : BitVec 64} (ha : Canonical a) (hb : Canonical b)
    (h : memKey a = memKey b) : a = b := by
  have : a.setWidth 48 = b.setWidth 48 :=
    BitVec.eq_of_toNat_eq (by simpa [memKey, BitVec.toNat_setWidth] using h)
  rw [← ha, ← hb, this]

section Code
variable [Host] (E : Encoder) (hints : Nat → E.Hint)

/-- A directive with code bytes is in the program. -/
theorem lt_length_of_codeBytes {k j : Nat} (hj : j < (codeBytes E hints k).length) :
    k < Host.prog.length := by
  refine Nat.lt_of_not_le fun hk => ?_
  have : Host.prog[k]? = none := List.getElem?_eq_none hk
  simp [codeBytes, this] at hj

variable {E hints} in
/-- Every code byte is at a canonical address. -/
theorem canonical_byteAddr (hE : Encodable E hints) {k j : Nat}
    (hj : j < (codeBytes E hints k).length) : Canonical (byteAddr k j) := by
  unfold codeBytes at hj
  split at hj
  · rename_i i hk
    obtain ⟨bs, he, hl⟩ := hE.1 k i hk
    rw [he, Option.getD_some] at hj
    exact hE.2 k i hk j (by omega)
  · simp at hj

end Code

/-! ## Hash maps from lists -/

/-- Every extensional hash map with lawful keys is listed by some list. -/
theorem exists_list_iff {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.ExtHashMap α β) :
    ∃ l : List (α × β), ∀ a v, (a, v) ∈ l ↔ m[a]? = some v := by
  obtain ⟨d⟩ := m
  induction d with
  | mk d =>
    exact ⟨(⟨d⟩ : Std.HashMap α β).toList, fun a v =>
      (Std.HashMap.mem_toList_iff_getElem?_eq_some (m := ⟨d⟩)).trans Iff.rfl⟩

/-- The map holding the pairs of `l`, the first one winning. -/
def insertAll (l : List (Nat × BitVec 8)) : Std.ExtHashMap Nat (BitVec 8) :=
  l.foldr (fun p m => m.insert p.1 p.2) ∅

/-- If `l` has a single value `v` at key `n`, the map holds `v` there. -/
theorem getElem?_insertAll {n : Nat} {v : BitVec 8} :
    ∀ {l : List (Nat × BitVec 8)}, (n, v) ∈ l → (∀ w, (n, w) ∈ l → w = v) →
      (insertAll l)[n]? = some v
  | [], h, _ => by simp at h
  | (n', v') :: l, h, hu => by
    rw [insertAll, List.foldr_cons, Std.ExtHashMap.getElem?_insert]
    by_cases hn : n' = n
    · subst hn
      simp [hu v' List.mem_cons_self]
    · have hl : (n, v) ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd (Prod.mk.inj h).1.symm hn
        · exact h
      simpa [hn, insertAll] using
        getElem?_insertAll hl fun w hw => hu w (List.mem_cons_of_mem _ hw)

/-! ## The model state -/

/-- The rflags word: bits 1 and 9 (reserved, IF) as in `userInitVal`, and the seven flags. -/
def flagWord (cf pf af zf sf df of : Bool) : BitVec 32 :=
  .ofNat 32 (0x202 + cf.toNat + 4 * pf.toNat + 16 * af.toNat + 64 * zf.toNat + 128 * sf.toNat +
    1024 * df.toNat + 2048 * of.toNat)

theorem flagWord_bits : ∀ cf pf af zf sf df of : Bool,
    (flagWord cf pf af zf sf df of)[0] = cf ∧ (flagWord cf pf af zf sf df of)[2] = pf ∧
    (flagWord cf pf af zf sf df of)[4] = af ∧ (flagWord cf pf af zf sf df of)[6] = zf ∧
    (flagWord cf pf af zf sf df of)[7] = sf ∧ (flagWord cf pf af zf sf df of)[11] = of ∧
    (flagWord cf pf af zf sf df of)[10] = df ∧ (flagWord cf pf af zf sf df of)[1] = true ∧
    (flagWord cf pf af zf sf df of)[8] = false ∧ (flagWord cf pf af zf sf df of)[18] = false := by
  decide

/-- The rflags word of a Kraken state. -/
def flagsOf (d : MachineData) : BitVec 32 :=
  flagWord d.status.cf d.status.pf d.status.af d.status.zf d.status.sf d.df d.status.of

/-- The model register file of a Kraken state: Kraken's values in the tracked registers,
`userInitVal` elsewhere. -/
def regVal (s : MachineState) : (r : Register) → RegisterType r
  | .rax => s.data.regs.get64 .rax | .rbx => s.data.regs.get64 .rbx
  | .rcx => s.data.regs.get64 .rcx | .rdx => s.data.regs.get64 .rdx
  | .rsi => s.data.regs.get64 .rsi | .rdi => s.data.regs.get64 .rdi
  | .rsp => s.data.regs.get64 .rsp | .rbp => s.data.regs.get64 .rbp
  | .r8 => s.data.regs.get64 .r8 | .r9 => s.data.regs.get64 .r9
  | .r10 => s.data.regs.get64 .r10 | .r11 => s.data.regs.get64 .r11
  | .r12 => s.data.regs.get64 .r12 | .r13 => s.data.regs.get64 .r13
  | .r14 => s.data.regs.get64 .r14 | .r15 => s.data.regs.get64 .r15
  | .zmms => zmmVec s.data.zmms
  | .rip => s.pc.toBitVec
  | .rflags => flagsOf s.data
  | r => userInitVal r

theorem get?_regVal (s : MachineState) (r : Register) :
    (regsOf (regVal s) allRegisters).get? r = some (regVal s r) :=
  get?_regsOf _ _ r (mem_allRegisters r)

theorem regVal_untracked (s : MachineState) (r : Register) (h : ¬ Tracked r) :
    regVal s r = userInitVal r := by
  cases r <;> first | rfl | exact absurd rfl h

section Mem
variable [Host] (E : Encoder) (hints : Nat → E.Hint)

/-- Every code byte at its app-view key. -/
def codeList : List (Nat × BitVec 8) :=
  (List.range Host.prog.length).flatMap fun k =>
    (List.range (codeBytes E hints k).length).map fun j =>
      (memKey (byteAddr k j), ((codeBytes E hints k)[j]?.getD 0).toBitVec)

/-- The data bytes listed by `l`, at their app-view keys. -/
def dataList (l : List (BitVec 64 × UInt8)) : List (Nat × BitVec 8) :=
  l.map fun p => (memKey p.1, p.2.toBitVec)

/-- The model memory: data bytes and code bytes. -/
def modelMem (l : List (BitVec 64 × UInt8)) : Std.ExtHashMap Nat (BitVec 8) :=
  insertAll (dataList l ++ codeList E hints)

theorem mem_codeList {n : Nat} {w : BitVec 8} :
    (n, w) ∈ codeList E hints ↔ ∃ k j, ∃ h : j < (codeBytes E hints k).length,
      n = memKey (byteAddr k j) ∧ w = ((codeBytes E hints k)[j]).toBitVec := by
  simp only [codeList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k, -, j, hj, rfl, rfl⟩
    exact ⟨k, j, hj, rfl, by simp [List.getElem?_eq_getElem hj]⟩
  · rintro ⟨k, j, hj, rfl, rfl⟩
    exact ⟨k, lt_length_of_codeBytes E hints hj, j, hj, rfl,
      by simp [List.getElem?_eq_getElem hj]⟩

variable {E hints}

/-- The pair list has one value per key. -/
theorem modelList_functional {m : DataMem} {l : List (BitVec 64 × UInt8)}
    (hl : ∀ a v, (a, v) ∈ l ↔ m[a]? = some v) (hE : Encodable E hints)
    (hC : CodeConsistent E hints) (hcan : ∀ a ∈ m, Canonical a) (hD : CodeDisjoint E hints m)
    {n : Nat} {w w' : BitVec 8} (h : (n, w) ∈ dataList l ++ codeList E hints)
    (h' : (n, w') ∈ dataList l ++ codeList E hints) : w = w' := by
  have memOf {a v} (hv : m[a]? = some v) : a ∈ m := by
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hv]; rfl
  -- a data byte and a code byte never share a key
  have dc {a v k j} (hv : m[a]? = some v) (hj : j < (codeBytes E hints k).length)
      (he : memKey a = memKey (byteAddr k j)) : False := by
    have := memKey_inj (hcan a (memOf hv)) (canonical_byteAddr hE hj) he
    exact hD k j hj (this ▸ memOf hv)
  simp only [List.mem_append, dataList, List.mem_map, Prod.mk.injEq, mem_codeList E hints] at h h'
  rcases h with ⟨⟨a, v⟩, hav, rfl, rfl⟩ | ⟨k, j, hj, rfl, rfl⟩ <;>
    rcases h' with ⟨⟨a', v'⟩, hav', he, rfl⟩ | ⟨k', j', hj', he, rfl⟩
  · rw [hl] at hav hav'
    obtain rfl := memKey_inj (hcan a' (memOf hav')) (hcan a (memOf hav)) he
    rw [Option.some.inj (hav.symm.trans hav')]
  · exact (dc ((hl _ _).mp hav) hj' he).elim
  · exact (dc ((hl _ _).mp hav') hj he).elim
  · have hb := memKey_inj (canonical_byteAddr hE hj) (canonical_byteAddr hE hj') he
    have := hC k j k' j' hj hj' hb
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
    rw [Option.some.inj this]

end Mem

section State
variable [SailChoice]

/-- The model partner of a Kraken state, for a listing `l` of its data memory. -/
def modelState [Host] (E : Encoder) (hints : Nat → E.Hint) (s : MachineState)
    (l : List (BitVec 64 × UInt8)) (c : SailChoice.src.α) : XState :=
  { regs := regsOf (regVal s) allRegisters, choiceState := c, mem := modelMem E hints l,
    tags := (), cycleCount := 0, sailOutput := #[] }

theorem regsAgree_modelState [Host] (E : Encoder) (hints : Nat → E.Hint) (s : MachineState)
    (l : List (BitVec 64 × UInt8)) (c : SailChoice.src.α) :
    RegsAgree s.data (modelState E hints s l c) := by
  refine ⟨fun r => ?_, get?_regVal s .zmms⟩
  cases r <;> exact get?_regVal s _

theorem flagsAgree_modelState [Host] (E : Encoder) (hints : Nat → E.Hint) (s : MachineState)
    (l : List (BitVec 64 × UInt8)) (c : SailChoice.src.α) :
    FlagsAgree s.data (modelState E hints s l c) := by
  have := flagWord_bits s.data.status.cf s.data.status.pf s.data.status.af s.data.status.zf
    s.data.status.sf s.data.df s.data.status.of
  exact ⟨_, get?_regVal s .rflags, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1,
    this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩

theorem userMode64_modelState [Host] (E : Encoder) (hints : Nat → E.Hint) (s : MachineState)
    (l : List (BitVec 64 × UInt8)) (c : SailChoice.src.α) :
    UserMode64 (modelState E hints s l c) := by
  have := flagWord_bits s.data.status.cf s.data.status.pf s.data.status.af s.data.status.zf
    s.data.status.sf s.data.df s.data.status.of
  have hb : regVal s .seg_hidden_bases = userInitVal .seg_hidden_bases := rfl
  refine ⟨fun r hr => ?_,
    ⟨_, get?_regVal s .msrs, by rw [regVal_untracked s _ (by decide)]; decide⟩,
    ⟨_, get?_regVal s .seg_hidden_bases, by rw [hb]; decide, by rw [hb]; decide,
      by rw [hb]; decide, by rw [hb]; decide⟩,
    ⟨_, get?_regVal s .rflags, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1,
      this.2.2.2.2.2.2.2.2.2⟩⟩
  show (regsOf (regVal s) allRegisters).get? r = _
  rw [get?_regVal, regVal_untracked s r hr.1]

end State

/-- `RTotalStatement` holds for every encoder. -/
theorem rTotal (E : Encoder) : RTotalStatement E := by
  intro _ _ hints s ⟨c⟩ hE hC hcan hpc hD
  obtain ⟨l, hl⟩ := exists_list_iff s.data.dmem
  have get {n w} (h : (n, w) ∈ dataList l ++ codeList E hints) :
      (modelMem E hints l)[n]? = some w :=
    getElem?_insertAll h fun _ h' => modelList_functional hl hE hC hcan hD h' h
  refine ⟨modelState E hints s l c, regsAgree_modelState E hints s l c,
    flagsAgree_modelState E hints s l c, ⟨get?_regVal s .rip, hpc⟩, fun a v hv => ?_,
    fun k j hj => ?_, hD, userMode64_modelState E hints s l c⟩
  · refine ⟨hcan a ?_, get ?_⟩
    · rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hv]; rfl
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(a, v), (hl a v).mpr hv, rfl⟩)
  · exact get (List.mem_append_right _ ((mem_codeList E hints).mpr ⟨k, j, hj, rfl, rfl⟩))

end KrakenRefinement
