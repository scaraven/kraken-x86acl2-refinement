import KrakenRefinement.Statement.Defs

/-!
# Region-built memories (review r2-F F-1)

Witness states (guards G2, G3) must never make the kernel evaluate a hash map. A `MemSpec` is a
list of regions, each a byte list or a zero-filled range at a base address. It is turned into a
Kraken `DataMem` and a model memory by folds of `insert`, and the lemmas below give their lookups
in closed form, so a witness is proved by these lemmas plus small decidable facts about region
bounds, never by `decide` on a map. The first region containing an address wins.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement

/-- A memory region: explicit bytes, or `len` zero bytes (e.g. `.bss`, a stack). -/
inductive Region
  | bytes (base : BitVec 64) (bs : List UInt8)
  | zero (base : BitVec 64) (len : Nat)

namespace Region

/-- First address of the region. -/
def base : Region → BitVec 64
  | .bytes b _ => b
  | .zero b _ => b

/-- Number of bytes of the region. -/
def len : Region → Nat
  | .bytes _ bs => bs.length
  | .zero _ n => n

/-- Byte `i` of the region (for `i < len`). -/
def byte : Region → Nat → UInt8
  | .bytes _ bs, i => bs.getD i 0
  | .zero _ _, _ => 0

/-- The region's (address, byte) pairs, in order. -/
def pairs (r : Region) : List (BitVec 64 × UInt8) :=
  (List.range r.len).map fun i => (r.base + .ofNat 64 i, r.byte i)

/-- The byte of the region at address `a`, if `a` is in it. -/
def get? (r : Region) (a : BitVec 64) : Option UInt8 :=
  if (a - r.base).toNat < r.len then some (r.byte (a - r.base).toNat) else none

end Region

/-- A memory described by regions; earlier regions take precedence. -/
abbrev MemSpec := List Region

namespace MemSpec

/-- All (address, byte) pairs, region by region. -/
def pairs (m : MemSpec) : List (BitVec 64 × UInt8) := m.flatMap Region.pairs

/-- The byte at `a`: from the first region containing `a`. -/
def get? (m : MemSpec) (a : BitVec 64) : Option UInt8 := m.findSome? (·.get? a)

/-- The Kraken data memory of `m`. -/
def toDMem (m : MemSpec) : DataMem :=
  m.pairs.foldr (fun p acc => acc.insert p.1 p.2) ∅

/-- The model memory of `m`, at app-view keys. -/
def toXMem (m : MemSpec) : Std.ExtHashMap Nat (BitVec 8) :=
  m.pairs.foldr (fun p acc => acc.insert (memKey p.1) p.2.toBitVec) ∅

/-- No region wraps around the address space onto itself. -/
def WF (m : MemSpec) : Prop := ∀ r ∈ m, r.len ≤ 2 ^ 64

/-- Every address of every region is canonical. -/
def AllCanonical (m : MemSpec) : Prop :=
  ∀ r ∈ m, ∀ i < r.len, Canonical (r.base + .ofNat 64 i)

end MemSpec

/-! ## Load-bearing lemmas -/

/-- `memKey` is injective on canonical addresses. -/
theorem memKey_inj {a b : BitVec 64} (ha : Canonical a) (hb : Canonical b)
    (h : memKey a = memKey b) : a = b := by
  have : a.setWidth 48 = b.setWidth 48 := by
    apply BitVec.eq_of_toNat_eq
    simpa [memKey, BitVec.toNat_setWidth] using h
  rw [← ha, ← hb, this]

/-! ## Proof helpers -/

section Helpers

private theorem getElem?_foldr_insert_aux {α β γ : Type} [BEq γ] [Hashable γ] [LawfulBEq γ]
    (f : α → γ) (g : α → β) (l : List α) (k : γ) :
    (l.foldr (fun p acc => acc.insert (f p) (g p)) (∅ : Std.ExtHashMap γ β))[k]? =
      (l.find? (fun p => f p == k)).map g := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldr_cons, Std.ExtHashMap.getElem?_insert, List.find?_cons]
    by_cases h : f p = k
    · simp [h]
    · have hf : (f p == k) = false := by simpa using h
      simp [hf, ih]

private theorem find?_congr_mem {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x (by simp)]
    rw [find?_congr_mem l (fun y hy => h y (by simp [hy]))]

private theorem findSome?_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.findSome?_cons, h x (by simp)]
    rw [findSome?_congr_mem l (fun y hy => h y (by simp [hy]))]

private theorem mem_pairs {m : MemSpec} {p : BitVec 64 × UInt8} (hp : p ∈ m.pairs) :
    ∃ r ∈ m, ∃ i < r.len, p = (r.base + .ofNat 64 i, r.byte i) := by
  simp only [MemSpec.pairs, List.mem_flatMap, Region.pairs, List.mem_map, List.mem_range] at hp
  obtain ⟨r, hr, i, hi, rfl⟩ := hp
  exact ⟨r, hr, i, hi, rfl⟩

private theorem find?_map_findSome? {α β γ : Type} (f : α → List β) (p : β → Bool) (g : β → γ) :
    ∀ l : List α, ((l.flatMap f).find? p).map g = l.findSome? (fun a => ((f a).find? p).map g)
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.find?_append, List.findSome?_cons]
    cases h : (f a).find? p with
    | none => simpa using find?_map_findSome? f p g l
    | some b => simp

private theorem region_find? (r : Region) (hr : r.len ≤ 2 ^ 64) (a : BitVec 64) :
    (r.pairs.find? (fun p => p.1 == a)).map (·.2) = r.get? a := by
  have key : ∀ i ∈ List.range r.len,
      (r.base + BitVec.ofNat 64 i == a) = (i == (a - r.base).toNat) := by
    intro i hi
    have hi : i < 2 ^ 64 := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hr
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · rintro rfl
      rw [BitVec.add_comm r.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
    · rintro rfl
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [Region.pairs, List.find?_map]
  rw [find?_congr_mem (p := (fun p => p.fst == a) ∘ fun i => (r.base + BitVec.ofNat 64 i, r.byte i))
    (q := fun i => i == (a - r.base).toNat) _ (fun i hi => key i hi), Option.map_map]
  simp only [Region.get?]
  generalize (a - r.base).toNat = c at *
  split
  · rename_i h
    rw [List.find?_range_eq_some (i := c).mpr
      ⟨by simp, by simpa using h, fun j hj => by simp [Nat.ne_of_lt hj]⟩]
    simp
  · rename_i h
    rw [List.find?_range_eq_none.mpr (fun i hi => by simp [show i ≠ c by omega])]
    rfl

end Helpers

/-! ## Lookups in closed form -/

namespace MemSpec

/-- Lookup in the Kraken memory of `m`, in terms of `m.pairs`. -/
theorem getElem?_toDMem_pairs (m : MemSpec) (a : BitVec 64) :
    m.toDMem[a]? = (m.pairs.find? (fun p => p.1 == a)).map (·.2) :=
  getElem?_foldr_insert_aux (fun p : BitVec 64 × UInt8 => p.1) (·.2) m.pairs a

/-- Lookup in the Kraken memory of `m`: the first region containing `a` decides. -/
theorem getElem?_toDMem {m : MemSpec} (hm : m.WF) (a : BitVec 64) :
    m.toDMem[a]? = m.get? a := by
  rw [getElem?_toDMem_pairs, pairs, find?_map_findSome?, get?]
  exact findSome?_congr_mem m (fun r hr => region_find? r (hm r hr) a)

/-- Lookup in the model memory of `m` at the key of a canonical address. -/
theorem getElem?_toXMem {m : MemSpec} (hc : m.AllCanonical) {a : BitVec 64}
    (ha : Canonical a) :
    m.toXMem[memKey a]? = (m.toDMem[a]?).map UInt8.toBitVec := by
  rw [toXMem, getElem?_foldr_insert_aux (fun p : BitVec 64 × UInt8 => memKey p.1)
    (fun p => p.2.toBitVec), getElem?_toDMem_pairs, Option.map_map]
  congr 1
  apply find?_congr_mem
  intro p hp
  obtain ⟨r, hr, i, hi, rfl⟩ := mem_pairs hp
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨memKey_inj (hc r hr i hi) ha, fun h => h ▸ rfl⟩

/-- A region-built pair of memories satisfies `MemAgree`. -/
theorem memAgree {m : MemSpec} (hc : m.AllCanonical) : MemAgree m.toDMem m.toXMem := by
  intro a v h
  have h' := h
  rw [getElem?_toDMem_pairs] at h'
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp h'
  have hpa := List.find?_some hp
  have hmem := List.mem_of_find?_eq_some hp
  obtain ⟨r, hr, i, hi, rfl⟩ := mem_pairs hmem
  simp only [beq_iff_eq] at hpa
  have ha : Canonical a := hpa ▸ hc r hr i hi
  exact ⟨ha, by rw [getElem?_toXMem hc ha, h]; rfl⟩

end MemSpec

end KrakenRefinement
