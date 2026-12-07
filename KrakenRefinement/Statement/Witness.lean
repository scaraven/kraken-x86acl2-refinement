import KrakenRefinement.Statement.Main

/-!
# Non-vacuity of the `step1C` hypothesis on a real leaf, and the `pop %rsp` exhibit

* `leaf_eventually_step1C`: for the leaf `push %rbx; pop %rbx; ret` (bytes 53 5b c3, one byte
  each, placed at 0x401000 under a concrete `Host`), from a state with a canonical stack and a
  canonical return address, `Eventually step1C post s` holds with `post` = "returned to the
  caller with rbx and rsp restored" (review r2-E E-2).
* `popRsp_step1C`: `step1C` holds for `pop %rsp` at rsp = 0x0000_7FFF_FFFF_FFF8, where the model
  raises :NON-CANONICAL-STACK-ADDRESS (review r2-E A-1). Hence `PopToRsp` is excluded in
  `ProgIn`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Witness

/-- `push %rbx; pop %rbx; ret`. -/
def leafProg : Program :=
  [.instr (.regular .W64 .W64 (.push (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W64 .ret)]

/-- Every instruction is one byte (53, 5b, c3); the leaf starts at 0x401000. -/
@[instance_reducible] def leafLayout : Layout where
  start := 0x401000
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos

/-- The laid-out leaf, as a literal. -/
def leafExe : Executable where
  startAddr := 0x401000
  program :=
    [{ directive := .instr (.regular .W64 .W64 (.push (.reg (.low .rbx .W64)))), size := 1 },
     { directive := .instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64)))), size := 1 },
     { directive := .instr (.regular .W64 .W64 .ret), size := 1 }]

theorem leaf_apply : leafLayout.apply leafProg = leafExe := rfl

theorem leaf_sizeBefore (j : Nat) : (leafLayout.apply leafProg).sizeBefore j = min j 3 := by
  rw [leaf_apply]
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => simp [Kraken.Executable.sizeBefore, leafExe, List.take_of_length_le]

/-- The leaf's `Host`. -/
@[instance_reducible] def leafHost : Host where
  prog := leafProg
  layout := leafLayout
  gotSlot _ := 0
  addr_determines_offset j k h := by
    simp only [Kraken.Executable.addrOf, leaf_sizeBefore] at h ⊢
    have : (leafLayout.apply leafProg).startAddr = 0x401000 := rfl
    rw [this] at h
    obtain h1 | h1 | h1 | h1 : min j 3 = 0 ∨ min j 3 = 1 ∨ min j 3 = 2 ∨ min j 3 = 3 := by omega
    all_goals obtain h2 | h2 | h2 | h2 : min k 3 = 0 ∨ min k 3 = 1 ∨ min k 3 = 2 ∨ min k 3 = 3 := by omega
    all_goals rw [h1, h2] at h ⊢
    all_goals first | rfl | (revert h; decide)

section Leaf
attribute [local instance] leafHost

theorem exe_eq : Host.exe = leafExe := rfl

/-- Unfold one Kraken step of the leaf down to the fetched instruction. -/
local macro "leaf_unfold" : tactic => `(tactic| (
  simp only [step1, Executable.step, exe_eq, leafExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  simp (config := {decide := true}) only [List.dropWhile_cons, List.takeWhile_cons,
    List.map_cons, List.map_nil, Directives.interp, ↓reduceIte]))

theorem push_step_eq (s : MachineData) (post : MachineState → Prop) :
    step1 Host.exe ⟨s, 0x401000⟩ post =
    (({ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8) } : MachineData).store
      (s.regs.get64 .rsp - 8) (w := .W64) (s.regs.get (.low .rbx .W64))
      (fun s => .done ⟨s, 0x401001⟩)).All post := by
  leaf_unfold
  rfl

theorem pop_step_eq (s : MachineData) (post : MachineState → Prop) :
    step1 Host.exe ⟨s, 0x401001⟩ post =
    (s.load (s.regs.get64 .rsp) .W64 (fun v s' =>
      .done ⟨{ s' with regs := (s'.regs.set64 .rsp (s.regs.get64 .rsp + 8)).set64 .rbx v },
        0x401002⟩)).All post := by
  leaf_unfold
  rfl

theorem ret_step_eq (s : MachineData) (post : MachineState → Prop) :
    step1 Host.exe ⟨s, 0x401002⟩ post =
    (s.load (s.regs.get64 .rsp) .W64 (fun ra s' =>
      .done ⟨{ s' with regs := s'.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, .ofBitVec ra⟩)).All
      post := by
  leaf_unfold
  rfl

/-! ## The run: a canonical stack, a canonical return address -/

/-- Entry state: rbx = 0x1234, rsp = 0x7FFF_0000_1000 (canonical); the stack slot below rsp and
the return address 0x401100 at rsp are mapped. -/
def d0 : MachineData :=
  { regs := { rbx := 0x1234, rsp := 0x7FFF00001000 },
    dmem := ([0, 0, 0, 0, 0, 0, 0, 0, 0x00, 0x11, 0x40, 0, 0, 0, 0, 0] : List UInt8).At
      (0x7FFF00000FF8 : BitVec 64) }

/-- After `push %rbx`. -/
def d1 : MachineData :=
  { d0 with
    regs := d0.regs.set64 .rsp (d0.regs.get64 .rsp - 8)
    dmem := Mem.storeInt d0.dmem (d0.regs.get64 .rsp - 8) 8 (d0.regs.get (.low .rbx .W64)).toInt }

/-- After `pop %rbx`. -/
def d2 : MachineData :=
  { d1 with regs := (d1.regs.set64 .rsp (d1.regs.get64 .rsp + 8)).set64 .rbx 0x1234 }

theorem load0 : Mem.loadInt d0.dmem (d0.regs.get64 .rsp - 8) Width.W64.bytes = some 0 := by
  simp only [d0, Width.bytes, Reg64s.get64, Mem.loadInt, Mem.loadBytes]
  simp (disch := decide) only [Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ,
    List.range_zero]
  decide

theorem load1 : Mem.loadInt d1.dmem (d1.regs.get64 .rsp) Width.W64.bytes = some 0x1234 := by
  simp only [d1, d0, Width.bytes, Reg64s.get64, Reg64s.set64, Mem.loadInt, Mem.loadBytes, Mem.storeInt,
    Mem.storeBytes, Std.ExtHashMap.union_eq]
  simp (disch := decide) only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union,
    get?_At, List.range_succ, List.range_zero]
  decide

theorem load2 : Mem.loadInt d2.dmem (d2.regs.get64 .rsp) Width.W64.bytes = some 0x401100 := by
  simp only [d2, d1, d0, Width.bytes, Reg64s.get64, Reg64s.set64, Mem.loadInt, Mem.loadBytes, Mem.storeInt,
    Mem.storeBytes, Std.ExtHashMap.union_eq]
  simp (disch := decide) only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union,
    get?_At, List.range_succ, List.range_zero]
  decide

/-- The postcondition: returned to 0x401100 with rbx restored and the return address popped. -/
def leafPost (s : MachineState) : Prop :=
  s.pc = 0x401100 ∧ s.data.regs.get64 .rbx = 0x1234 ∧ s.data.regs.get64 .rsp = 0x7FFF00001008

theorem step_push : step1C ⟨d0, 0x401000⟩ (· = ⟨d1, 0x401001⟩) := by
  unfold step1C
  rw [push_step_eq]
  simp only [MachineData.store, Effects.All_require_write_access]
  rw [load0]
  exact And.intro rfl (by decide)

theorem step_pop : step1C ⟨d1, 0x401001⟩ (· = ⟨d2, 0x401002⟩) := by
  unfold step1C
  rw [pop_step_eq]
  simp only [MachineData.load, Effects.All_require_read_access]
  rw [load1]
  exact And.intro rfl (by decide)

theorem step_ret : step1C ⟨d2, 0x401002⟩ leafPost := by
  unfold step1C
  rw [ret_step_eq]
  simp only [MachineData.load, Effects.All_require_read_access]
  rw [load2]
  exact And.intro (by unfold leafPost; decide) (by decide)

/-- Non-vacuity of the `step1C` hypothesis (review r2-E E-2) on a real leaf with stack traffic
and a `ret`. -/
theorem leaf_eventually_step1C : Eventually step1C leafPost ⟨d0, 0x401000⟩ :=
  .step _ _ step_push fun _ e => e ▸ .step _ _ step_pop fun _ e => e ▸
    .step _ _ step_ret fun _ h => .done _ h

end Leaf

/-! ## `pop %rsp`: `step1C` holds where the model faults (review r2-E A-1) -/

/-- `pop %rsp` (byte 5c) alone at 0x401000. -/
def popExe : Executable where
  startAddr := 0x401000
  program := [{ directive := .instr (.regular .W64 .W64 (.pop (.reg (.low .rsp .W64)))), size := 1 }]

/-- One-byte layout at 0x401000. -/
@[instance_reducible] def popLayout : Layout where
  start := 0x401000
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos

/-- The `Host` of the one-instruction program `pop %rsp`. -/
@[instance_reducible] def popHost : Host where
  prog := [.instr (.regular .W64 .W64 (.pop (.reg (.low .rsp .W64))))]
  layout := popLayout
  gotSlot _ := 0
  addr_determines_offset j k h := by
    have hs : ∀ j, (popLayout.apply
        [.instr (.regular .W64 .W64 (.pop (.reg (.low .rsp .W64))))]).sizeBefore j = min j 1 := by
      intro j
      match j with
      | 0 => rfl
      | n + 1 => simp [Kraken.Executable.sizeBefore, Kraken.Layout.apply, List.take_of_length_le,
          Kraken.Layout.size]; rfl
    simp only [Kraken.Executable.addrOf, hs] at h ⊢
    obtain h1 | h1 : min j 1 = 0 ∨ min j 1 = 1 := by omega
    all_goals obtain h2 | h2 : min k 1 = 0 ∨ min k 1 = 1 := by omega
    all_goals rw [h1, h2] at h ⊢
    all_goals first | rfl | (revert h; decide)

section PopRsp
attribute [local instance] popHost

/-- rsp = 0x0000_7FFF_FFFF_FFF8 (canonical); the 8 bytes there hold 0x1000. -/
def dP : MachineData :=
  { regs := { rsp := 0x7FFFFFFFFFF8 }, dmem := (0x1000 : UInt64).At (0x7FFFFFFFFFF8 : BitVec 64) }

theorem loadP : Mem.loadInt dP.dmem (dP.regs.get64 .rsp) Width.W64.bytes = some 0x1000 := by
  simp only [dP, Width.bytes, Reg64s.get64, Mem.loadInt, Mem.loadBytes]
  simp (disch := decide) only [UInt64.At, Std.ExtHashMap.get?_eq_getElem?, get?_At,
    List.range_succ, List.range_zero]
  decide

/-- Kraken proves `step1C` for `pop %rsp` here: the successor has pc 0x401001 and rsp 0x1000, both
canonical. The model checks the intermediate rsp + 8 = 0x0000_8000_0000_0000 and raises
:NON-CANONICAL-STACK-ADDRESS (executed: `stmt-work/XPopRsp.out` in the design run directory). -/
theorem popRsp_step1C :
    step1C ⟨dP, 0x401000⟩ (fun s' => s'.pc = 0x401001 ∧ rspOf s'.data = 0x1000) := by
  unfold step1C
  have : Host.exe = popExe := rfl
  simp only [step1, Executable.step, this, popExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  simp (config := {decide := true}) only [List.dropWhile_cons, List.takeWhile_cons,
    List.map_cons, List.map_nil, Directives.interp, ↓reduceIte,
    List.takeWhile_nil]
  show (dP.load (dP.regs.get64 .rsp) .W64 (fun v s' =>
      .done ⟨{ s' with regs := (s'.regs.set64 .rsp (dP.regs.get64 .rsp + 8)).set64 .rsp v },
        0x401000 + Int64.ofNat 1⟩)).All _
  simp only [MachineData.load, Effects.All_require_read_access]
  rw [loadP]
  exact And.intro (by decide) (by decide)

/-- The intermediate stack pointer the model checks is not canonical. -/
theorem popRsp_intermediate_not_canonical : ¬ Canonical (dP.regs.get64 .rsp + 8) := by decide

end PopRsp

end KrakenRefinement.Witness
