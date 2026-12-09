import KrakenRefinement.Sim.Forms.Rmw.Regs
import KrakenRefinement.Sim.Forms.NarrowMem.OperandIx
import KrakenRefinement.Sim.Forms.NarrowMem.MemN

/-!
# Stage S4 (read-modify-write): Kraken's side of the memory forms

* `loadW_all`, `storeW_all`: a Kraken load or store of width `w` whose outcomes all satisfy `P`
  succeeded inside the data memory (the twins of `load8_all`/`store8_all` at every width);
* `memNext k o A x y af d`: Kraken's continuation of a read-modify-write `op [A], src` after the
  load: the status of `o` on the loaded value `x` and the source `y`, then (unless `o` is `cmp`
  or `test`) the store of `o.res x y` at the same address `A`, then the next directive;
* `bop_mr_all` (`op [m], r`), `bop_mi_all` (`op [m], imm`): from Kraken's step, the bytes it
  loaded at `A` and, for every value of the undefined AF, the outcome `memNext`;
* `bop_rm_all` (`op r, [m]`): the loaded bytes and, for every AF, `bopNext` with the loaded
  value as source (the register-register successor of stage E8).
The address `A` is `krAddrIx` (base, optional index, displacement) at address size 64. The load
and the store use the same `A`: Kraken computes it from the registers, which the operation does
not change before the store.
-/

open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

theorem loadW_all {d : MachineData} {addr : BitVec 64} {w : Width}
    {ret : BitVec w.bits → MachineData → Effects} {P : MachineState → Prop}
    (h : (d.load addr w ret).All P) :
    ∃ bs, Mem.loadBytes d.dmem addr w.bytes = some bs ∧
      (ret (BitVec.ofInt w.bits (Int.ofBytes bs)) d).All P := by
  unfold MachineData.load at h
  rw [Effects.All_require_read_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr w.bytes with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

theorem storeW_all {d : MachineData} {addr : BitVec 64} {w : Width} {v : BitVec w.bits}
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

theorem loadW_intro {d : MachineData} {addr : BitVec 64} {w : Width}
    {ret : BitVec w.bits → MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (hl : Mem.loadBytes d.dmem addr w.bytes = some bs)
    (h : (ret (BitVec.ofInt w.bits (Int.ofBytes bs)) d).All P) : (d.load addr w ret).All P := by
  unfold MachineData.load
  rw [Effects.All_require_read_access]
  simpa [Mem.loadInt, hl] using h

theorem storeW_intro {d : MachineData} {addr : BitVec 64} {w : Width} {v : BitVec w.bits}
    {ret : MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (hl : Mem.loadBytes d.dmem addr w.bytes = some bs)
    (h : (ret { d with dmem := Mem.storeInt d.dmem addr w.bytes v.toInt }).All P) :
    (d.store addr (w := w) v ret).All P := by
  unfold MachineData.store
  rw [Effects.All_require_write_access]
  simpa [Mem.loadInt, hl] using h

section Kraken
variable [Host]

/-- The next pc of directive `k`. -/
def nxt (k : Nat) : Int64 := Host.addrOf k + .ofNat (Host.layout.instrSize k)

/-- Kraken's address of `[b + ix + e]` at directive `k`. -/
def kA (k : Nat) (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    BitVec 64 :=
  krAddrIx regs b ix e ⟨Host.addrOf k, nxt k⟩

theorem instrEffect_op {k : Nat} {aw w : Width} {op : Operation w} {dat : MachineData}
    {P : MachineState → Prop} (h : (instrEffect k (.regular aw w op) dat).All P) :
    (@Operation.interp _ ⟨aw⟩ w op ⟨Host.addrOf k, nxt k⟩ dat (fun d' => .done ⟨d', nxt k⟩)
      (fun pc d' => .done ⟨d', pc⟩)).All P := h

theorem instrEffect_op_intro {k : Nat} {aw w : Width} {op : Operation w} {dat : MachineData}
    {P : MachineState → Prop}
    (h : (@Operation.interp _ ⟨aw⟩ w op ⟨Host.addrOf k, nxt k⟩ dat (fun d' => .done ⟨d', nxt k⟩)
      (fun pc d' => .done ⟨d', pc⟩)).All P) : (instrEffect k (.regular aw w op) dat).All P := h

/-- Kraken's continuation of `op [A], src` after loading `x`: status, store (unless `cmp`/`test`),
next directive. -/
def memNext {w : Width} (k : Nat) (o : BOp) (A : BitVec 64) (x y : BitVec w.bits) (af : Bool)
    (d : MachineData) : Effects :=
  if o.writes then
    ({ d with status := o.kst x y af }.store A (w := w) (o.res x y) fun d' => .done ⟨d', nxt k⟩)
  else .done ⟨{ d with status := o.kst x y af }, nxt k⟩

theorem bop_mr_all (k : Nat) {w : Width} (o : BOp) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (r : Reg w) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩)
      (.regOrMem (.reg r)))) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      ∀ af, (memNext k o (kA k dat.regs b ix e) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (dat.regs.get r) af dat).All P := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, BOp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun af => ?_⟩
  · exact h
  · exact h af
  · exact h af
  · exact h
  · exact h af
  · exact h
  · exact h af

/-- The converse of `bop_mr_all`: Kraken's step of `op [m], r` from the loaded bytes. -/
theorem bop_mr_intro (k : Nat) {w : Width} (o : BOp) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (r : Reg w) (dat : MachineData) (P : MachineState → Prop) {bs : List UInt8}
    (hl : Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs)
    (h : ∀ af, (memNext k o (kA k dat.regs b ix e) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (dat.regs.get r) af dat).All P) :
    (instrEffect k (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩)
      (.regOrMem (.reg r)))) dat).All P := by
  cases o
  all_goals
    apply instrEffect_op_intro
    simp only [Operation.interp, BOp.mk, Operand.interp, RegOrMem.interp]
    refine loadW_intro hl ?_
  · exact h false
  · exact h
  · exact h
  · exact h false
  · exact h
  · exact h false
  · exact h

/-- Kraken's value of the immediate `c` at width `w` in directive `k`. -/
def immW (k : Nat) (w : Width) (c : ConstExpr) : BitVec w.bits :=
  (c.interp! ⟨Host.addrOf k, nxt k⟩).toBitVec.truncate w.bits

theorem bop_mi_all (k : Nat) {w : Width} (o : BOp) (b : Reg64) (ix : Option AddrIndex)
    (e c : ConstExpr) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) dat).All
      P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      ∀ af, (memNext k o (kA k dat.regs b ix e) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (immW k w c) af dat).All P := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, BOp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun af => ?_⟩
  · exact h
  · exact h af
  · exact h af
  · exact h
  · exact h af
  · exact h
  · exact h af

theorem bop_rm_all (k : Nat) {w : Width} (o : BOp) (d : Reg w) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.reg d) (.regOrMem (.mem ⟨some (.reg b), ix, e⟩))))
      dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      ∀ af, P (bopNext k o d (BitVec.ofInt w.bits (Int.ofBytes bs)) af dat) := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, BOp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    refine ⟨bs, hl, fun af => ?_⟩
  · exact h
  · exact h af
  · exact h af
  · exact h
  · exact h af
  · exact h
  · exact h af

end Kraken

end KrakenRefinement.Sim.Rmw
