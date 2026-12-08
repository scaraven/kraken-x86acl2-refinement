import KrakenRefinement.Glue.Unfold
import KrakenRefinement.Sim.Bridge.Mem

/-!
# What every successful Kraken step guarantees about its outcomes

`Safe P e`: every outcome that `e` can reach with `done` satisfies `P`; a failing branch
(`unimplemented`, a misaligned or non-memory access) counts as satisfied. Unlike `Effects.All`,
`Safe` says nothing about success, so per-instruction facts can be proved once for every state
and combined with a step proof `Effects.All Q e` by `all_of_safe`.

This file proves the compositional `Safe` lemmas for Kraken's operand readers and writers, relative
to a base state `d₀`: `Keep d₀ d` (same `rsp` and same data-memory domain as `d₀`) survives every
load, every store and every register write whose register is not based on `rsp`. The
per-instruction facts built on them are in `Lift/Kinds.lean`.
-/

namespace KrakenRefinement.Lift

open Sim

/-! ## `Safe` -/

/-- Every `done` outcome of `e` satisfies `P`; failing branches are vacuous. -/
def Safe (P : MachineState → Prop) : Effects → Prop
  | .done a => P a
  | .unimplemented _ => True
  | .gp_unaligned .. => True
  | .nonmem_load .. => True
  | .nonmem_store .. => True
  | @Effects.undefined _ _ k => ∀ v, Safe P (k v)
  | .require_read_access _ k => Safe P (k ())
  | .require_write_access _ k => Safe P (k ())
  | .require_exec_access _ k => Safe P (k ())

/-- A step proof and a `Safe` fact combine. -/
theorem all_of_safe {Q P : MachineState → Prop} :
    ∀ e : Effects, e.All Q → Safe P e → e.All (fun x => Q x ∧ P x)
  | .done _, h, h' => ⟨h, h'⟩
  | .unimplemented _, h, _ => h
  | .gp_unaligned .., h, _ => h
  | .nonmem_load .., h, _ => h
  | .nonmem_store .., h, _ => h
  | @Effects.undefined _ _ k, h, h' => fun v => all_of_safe (k v) (h v) (h' v)
  | .require_read_access _ k, h, h' => all_of_safe (k ()) h h'
  | .require_write_access _ k, h, h' => all_of_safe (k ()) h h'
  | .require_exec_access _ k, h, h' => all_of_safe (k ()) h h'

/-- A successful effect has an outcome (every nondeterministic type is inhabited). -/
theorem exists_of_all {Q : MachineState → Prop} : ∀ e : Effects, e.All Q → ∃ x, Q x
  | .done a, h => ⟨a, h⟩
  | .unimplemented _, h => h.elim
  | .gp_unaligned .., h => h.elim
  | .nonmem_load .., h => h.elim
  | .nonmem_store .., h => h.elim
  | @Effects.undefined _ _ k, h => exists_of_all (k (NondetSupportingType.from_hash 0)) (h _)
  | .require_read_access _ k, h => exists_of_all (k ()) h
  | .require_write_access _ k, h => exists_of_all (k ()) h
  | .require_exec_access _ k, h => exists_of_all (k ()) h

theorem safe_undef {α : Type} [NondetSupportingType α] {P : MachineState → Prop}
    {k : α → Effects} (h : ∀ v, Safe P (k v)) : Safe P (Effects.undefined k) := h

theorem safe_access {P : MachineState → Prop}
    (acc : Std.Rco AddressBound → (Unit → Effects) → Effects)
    (hacc : ∀ sp k, Safe P (acc sp k) = Safe P (k ()))
    {addr : BitVec 64} {n : UInt64} {ok : Unit → Effects} (h : Safe P (ok ())) :
    Safe P (require_access acc addr n ok) := by
  dsimp only [require_access]
  split
  · rw [hacc]; exact h
  · rw [hacc, hacc]; exact h

/-! ## The relation kept by non-`rsp` writes -/

/-- Same stack pointer and same data-memory domain as `d₀`. -/
def Keep (d₀ d : MachineData) : Prop :=
  d.regs.get64 .rsp = d₀.regs.get64 .rsp ∧ ∀ a, a ∈ d.dmem ↔ a ∈ d₀.dmem

theorem Keep.refl (d : MachineData) : Keep d d := ⟨rfl, fun _ => Iff.rfl⟩

theorem get64_set64_ne' (m : Reg64s) {r q : Reg64} (v : BitVec 64) (h : r ≠ q) :
    (m.set64 r v).get64 q = m.get64 q := by
  cases r <;> cases q <;> first | exact absurd rfl h | rfl

/-- A register write whose register is not based on `rsp` keeps `rsp`. -/
theorem get64_rsp_set (m : Reg64s) {w : Width} (r : Reg w) (v : w.type) (h : r.base ≠ .rsp) :
    (m.set r v).get64 .rsp = m.get64 .rsp := by
  cases r with
  | low q w =>
    have hq : q ≠ .rsp := h
    cases w <;> exact get64_set64_ne' _ _ hq
  | ah | bh | ch | dh => exact get64_set64_ne' _ _ h

theorem Keep.setReg {d₀ d : MachineData} (h : Keep d₀ d) {w : Width} (r : Reg w) (v : w.type)
    (hr : r.base ≠ .rsp) : Keep d₀ (d.setReg r v) :=
  ⟨(get64_rsp_set _ r v hr).trans h.1, h.2⟩

theorem Keep.regs {d₀ d d' : MachineData} (h : Keep d₀ d) (hr : d'.regs = d.regs)
    (hm : d'.dmem = d.dmem) : Keep d₀ d' :=
  ⟨hr ▸ h.1, fun a => hm ▸ h.2 a⟩

/-- The bytes of a successful load are in the data memory. -/
theorem mem_of_loadInt {m : DataMem} {a : BitVec 64} {n : Nat} {v : Int}
    (h : Mem.loadInt m a n = some v) : ∀ j < n, a + BitVec.ofNat 64 j ∈ m := by
  intro j hj
  unfold Mem.loadInt at h
  cases hb : Mem.loadBytes m a n with
  | none => simp [hb] at h
  | some bs =>
    have := (loadBytes_some hb).2 j hj
    exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [this])

/-- A store inside the data memory keeps its domain. -/
theorem mem_storeInt_iff {m : DataMem} {a : BitVec 64} {n : Nat} {x : Int}
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ m) (p : BitVec 64) :
    p ∈ Mem.storeInt m a n x ↔ p ∈ m := by
  rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
    mem_At_iff, Int.toBytes_length]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact h
    · exact hwin i hi
  · exact Or.inl

/-! ## Loads, stores and register writes under `Safe` -/

section Ops
variable {P : MachineState → Prop} {d₀ : MachineData}

theorem safe_rd {acc : Std.Rco AddressBound} {k : Unit → Effects} :
    Safe P (Effects.require_read_access acc k) = Safe P (k ()) := rfl
theorem safe_wr {acc : Std.Rco AddressBound} {k : Unit → Effects} :
    Safe P (Effects.require_write_access acc k) = Safe P (k ()) := rfl

/-- A load: on success the continuation sees the same state, and the bytes are mapped. -/
theorem safe_load {d : MachineData} {a : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects}
    (h : ∀ v, (∀ j < w.bytes, a + BitVec.ofNat 64 j ∈ d.dmem) → Safe P (ret v d)) :
    Safe P (d.load a w ret) := by
  unfold MachineData.load
  refine safe_access _ (fun _ _ => safe_rd) ?_
  cases hl : Mem.loadInt d.dmem a w.bytes with
  | none => trivial
  | some i => exact h _ (mem_of_loadInt hl)

/-- A store: on success the continuation sees the same registers and domain, and the bytes are
mapped. -/
theorem safe_store {d : MachineData} {a : BitVec 64} {w : Width} {v : w.type}
    {ret : MachineData → Effects}
    (h : ∀ d', d'.regs = d.regs → (∀ x, x ∈ d'.dmem ↔ x ∈ d.dmem) →
      (∀ j < w.bytes, a + BitVec.ofNat 64 j ∈ d.dmem) → Safe P (ret d')) :
    Safe P (d.store a v ret) := by
  unfold MachineData.store
  refine safe_access _ (fun _ _ => safe_wr) ?_
  cases hl : Mem.loadInt d.dmem a w.bytes with
  | none => trivial
  | some i =>
    have hw := mem_of_loadInt hl
    exact h _ rfl (mem_storeInt_iff hw) hw

theorem safe_load_keep {d : MachineData} (hk : Keep d₀ d) {a : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects}
    (h : ∀ v d', Keep d₀ d' → Safe P (ret v d')) : Safe P (d.load a w ret) :=
  safe_load fun v _ => h v d hk

theorem safe_store_keep {d : MachineData} (hk : Keep d₀ d) {a : BitVec 64} {w : Width}
    {v : w.type} {ret : MachineData → Effects}
    (h : ∀ d', Keep d₀ d' → Safe P (ret d')) : Safe P (d.store a v ret) :=
  safe_store fun d' hr hm _ => h d' ⟨hr ▸ hk.1, fun x => (hm x).trans (hk.2 x)⟩

variable [Labels] [AddressSize]

theorem safe_rm {w : Width} (o : RegOrMem w) {d : MachineData} (hk : Keep d₀ d)
    {p : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (h : ∀ v d', Keep d₀ d' → Safe P (ret v d')) : Safe P (o.interp d p ret) := by
  cases o with
  | reg r => exact h _ d hk
  | mem a => exact safe_load_keep hk h

theorem safe_operand {w : Width} (o : Operand w) {d : MachineData} (hk : Keep d₀ d)
    {p : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (h : ∀ v d', Keep d₀ d' → Safe P (ret v d')) : Safe P (o.interp d p ret) := by
  cases o with
  | regOrMem rm => exact safe_rm rm hk h
  | imm v => exact h _ d hk

theorem safe_relrm (o : RelRegOrMem) {d : MachineData} (hk : Keep d₀ d)
    {p : Std.Rco Int64} {ret : BitVec 64 → MachineData → Effects}
    (h : ∀ v d', Keep d₀ d' → Safe P (ret v d')) : Safe P (o.interp d p ret) := by
  cases o with
  | rel c => exact h _ d hk
  | reg r => exact h _ d hk
  | mem a => exact safe_load_keep hk h

/-- A destination is not `rsp`-based (memory destinations are fine). -/
def NoRsp {w : Width} : RegOrMem w → Bool
  | .reg r => r.base != .rsp
  | .mem _ => true

theorem safe_set {w : Width} (dst : RegOrMem w) (hd : NoRsp dst = true) {d : MachineData}
    (hk : Keep d₀ d) {v : w.type} {p : Std.Rco Int64} {ret : MachineData → Effects}
    (h : ∀ d', Keep d₀ d' → Safe P (ret d')) : Safe P (d.set dst v p ret) := by
  cases dst with
  | reg r => exact h _ (hk.setReg r v fun he => by rw [NoRsp, he] at hd; exact absurd hd (by decide))
  | mem a => exact safe_store_keep hk h

end Ops

end KrakenRefinement.Lift
