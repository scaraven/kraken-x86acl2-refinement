import KrakenRefinement.Sim.Forms.Rep.Enc

/-!
# String instructions, Kraken side

* `aOf aw`: the address size in bytes (4 at `W32`, 8 otherwise);
* `stringPtr_eq`, `stepString_eq`, `count_eq`: Kraken's pointer read, pointer step and `rep`
  count, as the model-side `ptrOf`/`ptrStep`;
* `loadW_all`, `storeW_all`: a load and a store under `Effects.All`, at any width, and their
  converses `load_intro`, `store_intro`;
* `movsStep`, `stosStep`: one iteration; `movs_instrEffect`, `stos_instrEffect`: the instruction
  as `repString` of the iteration under `rep`, else the iteration.
-/

open KrakenRefinement.Model KrakenRefinement.Model.Rep

namespace KrakenRefinement.Sim.Rep

/-- The address size in bytes. -/
def aOf (aw : Width) : Nat := if aw = .W32 then 4 else 8

theorem aOf_cases {aw : Width} (haw : aw = .W64 ∨ aw = .W32) : aOf aw = 4 ∨ aOf aw = 8 := by
  rcases haw with rfl | rfl <;> simp [aOf]

theorem stringPtr_eq {aw : Width} (haw : aw = .W64 ∨ aw = .W32) (d : MachineData) (r : Reg64) :
    @MachineData.stringPtr ⟨aw⟩ d r = ptrOf (aOf aw) (d.regs.get64 r) := by
  rcases haw with rfl | rfl
  · simp [MachineData.stringPtr, aOf, ptrOf, get_low64]
  · simp only [MachineData.stringPtr, aOf, ptrOf, get_low32, ↓reduceIte]

theorem stepString_eq {aw : Width} (haw : aw = .W64 ∨ aw = .W32) (d : MachineData) (r : Reg64)
    (δ : Int) : @MachineData.stepString ⟨aw⟩ d r δ =
      { d with regs := d.regs.set64 r (ptrStep (aOf aw) (d.regs.get64 r) δ) } := by
  rcases haw with rfl | rfl
  · simp [MachineData.stepString, aOf, ptrStep, get_low64, Reg64s.set]
  · simp only [MachineData.stepString, aOf, ptrStep, get_low32, ↓reduceIte, Reg64s.set]

theorem count_eq {aw : Width} (haw : aw = .W64 ∨ aw = .W32) (d : MachineData) :
    (d.regs.get (.low .rcx aw)).toNat = (ptrOf (aOf aw) (d.regs.get64 .rcx)).toNat := by
  rcases haw with rfl | rfl
  · simp [aOf, ptrOf, get_low64]
  · simp [aOf, ptrOf, get_low32]; omega

theorem loadW_all {d : MachineData} {addr : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} {P : MachineState → Prop}
    (h : (d.load addr w ret).All P) :
    ∃ bs, Mem.loadBytes d.dmem addr w.bytes = some bs ∧
      (ret (BitVec.ofInt w.bits (Int.ofBytes bs)) d).All P := by
  unfold MachineData.load at h
  rw [Effects.All_require_read_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr w.bytes with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

theorem storeW_all {d : MachineData} {addr : BitVec 64} {w : Width} {v : w.type}
    {ret : MachineData → Effects} {P : MachineState → Prop}
    (h : (d.store addr (w := w) v ret).All P) :
    (∃ bs, Mem.loadBytes d.dmem addr w.bytes = some bs) ∧
      (ret { d with dmem := Mem.storeInt d.dmem addr w.bytes v.toInt }).All P := by
  unfold MachineData.store at h
  rw [Effects.All_require_write_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr w.bytes with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨⟨bs, rfl⟩, by simpa [hl] using h⟩

/-- The converse of `loadW_all`: a load that succeeds with bytes `bs` continues with them. -/
theorem load_intro {d : MachineData} {addr : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (hl : Mem.loadBytes d.dmem addr w.bytes = some bs)
    (h : (ret (BitVec.ofInt w.bits (Int.ofBytes bs)) d).All P) : (d.load addr w ret).All P := by
  unfold MachineData.load
  rw [Effects.All_require_read_access]
  simp only [Mem.loadInt, hl]
  exact h

/-- The converse of `storeW_all`. -/
theorem store_intro {d : MachineData} {addr : BitVec 64} {w : Width} {v : w.type}
    {ret : MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (hl : Mem.loadBytes d.dmem addr w.bytes = some bs)
    (h : (ret { d with dmem := Mem.storeInt d.dmem addr w.bytes v.toInt }).All P) :
    (d.store addr (w := w) v ret).All P := by
  unfold MachineData.store
  rw [Effects.All_require_write_access]
  simp only [Mem.loadInt, hl]
  exact h

/-- One `movs` iteration. -/
def movsStep (aw w : Width) (δ : Int) (s : MachineData) (next : MachineData → Effects) :
    Effects :=
  s.load (@MachineData.stringPtr ⟨aw⟩ s .rsi) w (fun v s =>
  s.store (@MachineData.stringPtr ⟨aw⟩ s .rdi) v (fun s =>
  next (@MachineData.stepString ⟨aw⟩ (@MachineData.stepString ⟨aw⟩ s .rsi δ) .rdi δ)))

/-- One `stos` iteration. -/
def stosStep (aw w : Width) (δ : Int) (s : MachineData) (next : MachineData → Effects) :
    Effects :=
  s.store (@MachineData.stringPtr ⟨aw⟩ s .rdi) (s.regs.get (.low .rax w)) (fun s =>
  next (@MachineData.stepString ⟨aw⟩ s .rdi δ))

section
variable [Host] (k : Nat) (aw w : Width) (rep : Bool) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's successor continuation at directive `k`. -/
def nextK (d' : MachineData) : Effects :=
  .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

theorem movs_instrEffect :
    (instrEffect k (.regular aw w (.movs rep)) dat).All P ↔
    (if rep then @MachineData.repString ⟨aw⟩ (movsStep aw w (strDelta w.bytes dat.df))
        [.rsi, .rdi] dat (nextK k)
      else movsStep aw w (strDelta w.bytes dat.df) dat (nextK k)).All P := by
  cases rep <;> exact Iff.rfl

theorem stos_instrEffect :
    (instrEffect k (.regular aw w (.stos rep)) dat).All P ↔
    (if rep then @MachineData.repString ⟨aw⟩ (stosStep aw w (strDelta w.bytes dat.df))
        [.rdi] dat (nextK k)
      else stosStep aw w (strDelta w.bytes dat.df) dat (nextK k)).All P := by
  cases rep <;> exact Iff.rfl

end

end KrakenRefinement.Sim.Rep
