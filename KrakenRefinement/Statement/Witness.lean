import KrakenRefinement.Statement.Main
import KrakenRefinement.Statement.RedZone

/-!
# Non-vacuity witnesses: a real leaf, the `pop %rsp` exhibit, and the red zone

* `leaf_eventually_step1C`: for the leaf `push %rbx; pop %rbx; ret` (bytes 53 5b c3, one byte
  each, placed at 0x401000 under a concrete `Host`), from a state with a canonical stack and a
  canonical return address, `Eventually step1C post s` holds with `post` = "returned to the
  caller with rbx and rsp restored" (review r2-E E-2).
* `popRsp_step1C`: `step1C` holds for `pop %rsp` at rsp = 0x0000_7FFF_FFFF_FFF8, where the model
  raises :NON-CANONICAL-STACK-ADDRESS (review r2-E A-1). Hence `PopToRsp` is excluded in
  `ProgIn`.
* Red zone (DESIGN §3.9), on `movq %rax, D(%rsp); movq D(%rsp), %rbx` at 0x401000:
  `redzone_safe` (D = -8: `Eventually (step1H W)` for every `W < 2^64 - 127`, which is tight:
  at `W = 2^64 - 127` the window wraps onto `rsp - 1`);
  `redzone_unsafe_step1C` (D = -200: Kraken proves the round trip without signals),
  `redzone_unsafe_small` (it survives `W < 65`), and `redzone_unsafe_not_step1H` /
  `redzone_unsafe_not_postH` (refuted under signals for every `W ≥ 65` by an explicit clobber).
  `reach_store` and `not_reach_stuck` pin `Reach` on the real successor and on a stuck state.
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
:NON-CANONICAL-STACK-ADDRESS (executed: `doc/evidence/stmt-work/XPopRsp.out`). -/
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

/-! ## Red zone (DESIGN §3.9): a program that respects it, and one that does not -/

/-- The stack slot `D(%rsp)`. -/
def rzSlot (D : Int64) : AddrExpr := ⟨some (.reg .rsp), none, .int64 D⟩

/-- `movq %rax, D(%rsp); movq D(%rsp), %rbx`: a store to the stack and a load back. -/
def rzProg (D : Int64) : Program :=
  [.instr (.regular .W64 .W64 (.mov (.mem (rzSlot D)) (.reg (.low .rax .W64)))),
   .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.mem (rzSlot D))))]

/-- The laid-out program, as a literal. -/
def rzExe (D : Int64) : Executable where
  startAddr := 0x401000
  program :=
    [{ directive := .instr (.regular .W64 .W64 (.mov (.mem (rzSlot D)) (.reg (.low .rax .W64)))),
       size := 1 },
     { directive := .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.mem (rzSlot D)))),
       size := 1 }]

theorem rz_apply (D : Int64) : leafLayout.apply (rzProg D) = rzExe D := rfl

theorem rz_sizeBefore (D : Int64) (j : Nat) :
    (leafLayout.apply (rzProg D)).sizeBefore j = min j 2 := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => rw [rz_apply]; simp [Kraken.Executable.sizeBefore, rzExe, List.take_of_length_le]

/-- The two-instruction program at 0x401000, one byte per instruction (as for the leaf, sizes
do not matter to Kraken's semantics). -/
@[instance_reducible] def rzHost (D : Int64) : Host where
  prog := rzProg D
  layout := leafLayout
  gotSlot _ := 0
  addr_determines_offset j k h := by
    simp only [Kraken.Executable.addrOf, rz_sizeBefore] at h ⊢
    have : (leafLayout.apply (rzProg D)).startAddr = 0x401000 := rfl
    rw [this] at h
    obtain h1 | h1 | h1 : min j 2 = 0 ∨ min j 2 = 1 ∨ min j 2 = 2 := by omega
    all_goals obtain h2 | h2 | h2 : min k 2 = 0 ∨ min k 2 = 1 ∨ min k 2 = 2 := by omega
    all_goals rw [h1, h2] at h ⊢
    all_goals first | rfl | (revert h; decide)

/-- Entry state: rax = 0x1122334455667788, rsp = 0x7FFF_0000_1000; the 256 bytes below rsp are
mapped (zero). -/
def rzD0 : MachineData :=
  { regs := { rax := 0x1122334455667788, rsp := 0x7FFF00001000 },
    dmem := (List.replicate 256 0).At (0x7FFF00000F00 : BitVec 64) }

/-- Returned past the load with rbx = the stored rax. -/
def rzPost (s : MachineState) : Prop :=
  s.pc = 0x401002 ∧ s.data.regs.get64 .rbx = 0x1122334455667788

/-- The address Kraken computes for `D(%rsp)` (64-bit addressing). -/
def rzAddr [Labels] (r : Reg64s) (D : Int64) (p : Std.Rco Int64) : BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W64⟩ (rzSlot D) r p).zeroExtend 64

theorem rzAddr_8 [Labels] (p : Std.Rco Int64) : rzAddr rzD0.regs (-8) p = 0x7FFF00000FF8 := by
  simp only [rzAddr, AddrExpr.interp, rzSlot, ConstExpr.interp]
  decide

theorem rzAddr_200 [Labels] (p : Std.Rco Int64) : rzAddr rzD0.regs (-200) p = 0x7FFF00000F38 := by
  simp only [rzAddr, AddrExpr.interp, rzSlot, ConstExpr.interp]
  decide

/-! ### Memory helpers -/

section MemHelpers

private theorem mapM_some_aux {α : Type} : ∀ l : List α, List.mapM some l = some l
  | [] => rfl
  | x :: l => by simp [List.mapM_cons, mapM_some_aux l]

private theorem map_getElem?_range_aux {α : Type} (bs : List α) :
    (List.range bs.length).map (fun i => bs[i]?) = bs.map some := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  by_cases h : i < bs.length <;> simp [h]

/-- A load sees only the bytes it reads. -/
theorem loadInt_congr {m m' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, m[a + .ofNat 64 i]? = m'[a + .ofNat 64 i]?) :
    Mem.loadInt m a n = Mem.loadInt m' a n := by
  simp only [Mem.loadInt, Mem.loadBytes]
  rw [List.map_congr_left (l := List.range n) (g := fun i => m'.get? (a + .ofNat 64 i))
    fun i hi => by simpa [Std.ExtHashMap.get?_eq_getElem?] using h i (List.mem_range.mp hi)]

/-- A load of what was just stored at the same address reads it back. -/
theorem loadInt_storeInt_self (m : DataMem) (a : BitVec 64) (n : Nat) (v : Int)
    (hn : n ≤ 2 ^ 64) :
    Mem.loadInt (Mem.storeInt m a n v) a n = some (Int.ofBytes (Int.toBytes n v)) := by
  have hl := Int.toBytes_length n v
  simp only [Mem.loadInt, Mem.storeInt, Mem.storeBytes, Mem.loadBytes]
  have key : ∀ i ∈ List.range n,
      (m.union ((Int.toBytes n v).At a)).get? (a + .ofNat 64 i) = (Int.toBytes n v)[i]? := by
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      get?_At _ _ _ (by omega), BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  have h2 := map_getElem?_range_aux (Int.toBytes n v)
  rw [hl] at h2
  rw [List.map_congr_left key]
  simp only [h2]
  simp [mapM_some_aux]

/-- Lookup in a zero-filled region. -/
theorem zeroAt_getElem? (n : Nat) (hn : n ≤ 2 ^ 64) (base a : BitVec 64) :
    ((List.replicate n (0 : UInt8)).At base)[a]? =
      if (a - base).toNat < n then some 0 else none := by
  rw [get?_At _ _ _ (by simpa using hn), List.getElem?_replicate]

end MemHelpers

section RZ
variable [Host] (D : Int64) (hexe : Host.exe = leafLayout.apply (rzProg D))
include hexe

/-- Kraken's step at the store, unfolded. -/
theorem rz_store_eq (d : MachineData) (post : MachineState → Prop) :
    step1 Host.exe ⟨d, 0x401000⟩ post =
    (d.store (rzAddr d.regs D (0x401000...0x401000 + Int64.ofNat 1)) (d.regs.get (.low .rax .W64))
      (fun s => .done ⟨s, 0x401001⟩)).All post := by
  simp only [step1, Executable.step, hexe, rz_apply, rzExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  simp (config := {decide := true}) only [List.dropWhile_cons, List.takeWhile_cons,
    List.map_cons, List.map_nil, Directives.interp, ↓reduceIte]
  rfl

/-- Kraken's step at the load, unfolded. -/
theorem rz_load_eq (d : MachineData) (post : MachineState → Prop) :
    step1 Host.exe ⟨d, 0x401001⟩ post =
    (d.load (rzAddr d.regs D (0x401001...0x401001 + Int64.ofNat 1)) .W64
      (fun v s => .done ⟨s.setReg (.low .rbx .W64) v, 0x401002⟩)).All post := by
  simp only [step1, Executable.step, hexe, rz_apply, rzExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  simp (config := {decide := true}) only [List.dropWhile_cons, List.takeWhile_cons,
    List.map_cons, Directives.interp, ↓reduceIte]
  rfl

/-- Past the program Kraken's step is the identity. -/
theorem rz_end_eq (d : MachineData) (post : MachineState → Prop) :
    step1 Host.exe ⟨d, 0x401002⟩ post = post ⟨d, 0x401002⟩ := by
  simp only [step1, Executable.step, hexe, rz_apply, rzExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  simp (config := {decide := true}) only [List.dropWhile_cons, List.map_nil, Directives.interp,
    ↓reduceIte, List.dropWhile_nil, List.takeWhile_nil]
  rfl

/-- Generic run: if the 8 bytes at `D(%rsp)` are mapped and outside the signal window, the
store and the load survive every clobber, and the round trip holds under signals. -/
theorem rz_eventually_step1H (W : Nat) (A : BitVec 64) (hA : ∀ p, rzAddr rzD0.regs D p = A)
    (hdm : ∃ x, Mem.loadInt rzD0.dmem A 8 = some x)
    (hwin : ∀ i < 8, ¬ InSigWindow W (rspOf rzD0) (A + .ofNat 64 i)) :
    Eventually (step1H W) (PostH W rzPost) ⟨rzD0, 0x401000⟩ := by
  have hrt : Int.ofBytes (Int.toBytes 8 (rzD0.regs.get (.low .rax .W64)).toInt) =
      0x1122334455667788 := by decide
  have hc1 : CanonSucc ⟨rzD0, 0x401001⟩ := by decide
  have hc2 : CanonSucc ⟨rzD0, 0x401002⟩ := by decide
  have hrbx : (rzD0.regs.set (.low .rbx .W64) (BitVec.ofInt 64 0x1122334455667788)).get64 .rbx =
      0x1122334455667788 := by decide
  -- clobbered memories agree with the clobbered state at the slot
  have slot : ∀ (d : MachineData) (m : DataMem), d.regs = rzD0.regs →
      (∀ a, ¬ InSigWindow W (rspOf d) a → m[a]? = d.dmem[a]?) →
      Mem.loadInt m A 8 = Mem.loadInt d.dmem A 8 := fun d m hr hm =>
    loadInt_congr fun i hi => hm _ (by rw [rspOf, hr]; exact hwin i hi)
  refine .step _ (fun s => s.pc = 0x401001 ∧ s.data.regs = rzD0.regs ∧
      Mem.loadInt s.data.dmem A 8 = some 0x1122334455667788) ?_ fun s1 ⟨hpc, hregs, hld⟩ => ?_
  · rintro _ ⟨m, ⟨-, hm⟩, rfl⟩
    obtain ⟨x, hx⟩ := hdm
    unfold step1C withMem
    rw [rz_store_eq D hexe]
    simp only [hA, MachineData.store, Effects.All_require_write_access]
    rw [slot rzD0 m rfl hm, hx]
    exact ⟨⟨rfl, rfl, by rw [loadInt_storeInt_self _ _ _ _ (by decide), hrt]⟩, hc1⟩
  · obtain ⟨⟨r, z, st, df, dm⟩, pc⟩ := s1
    simp only at hpc hregs hld
    subst hpc hregs
    refine .step _ rzPost ?_ fun s2 h2 => .done _ fun _ ⟨_, _, e⟩ => e ▸ h2
    rintro _ ⟨m, ⟨-, hm⟩, rfl⟩
    unfold step1C withMem
    rw [rz_load_eq D hexe]
    simp only [hA, MachineData.load, Effects.All_require_read_access]
    rw [slot ⟨rzD0.regs, z, st, df, dm⟩ m rfl hm, hld]
    exact ⟨⟨rfl, hrbx⟩, hc2⟩

/-- Past the program Kraken loops in place, so `post` must already hold there. -/
theorem rz_end_stuck (W : Nat) {post : MachineState → Prop} (hpost : ∀ s, post s → rzPost s)
    {s : MachineState} (hev : Eventually (step1H W) post s) (hpc : s.pc = 0x401002)
    (hne : s.data.regs.get64 .rbx ≠ 0x1122334455667788) : False := by
  induction hev with
  | done s h => exact hne (hpost s h).2
  | step s mid hs _ ih =>
    obtain ⟨d, pc⟩ := s
    simp only at hpc
    subst hpc
    have h := step1C_of_step1H hs
    unfold step1C at h
    rw [rz_end_eq D hexe] at h
    exact ih _ h.1 rfl hne

end RZ

/-- The address of `-8(%rsp)` and of `-200(%rsp)` in `rzD0`. -/
abbrev rzA8 : BitVec 64 := 0x7FFF00000FF8
abbrev rzA200 : BitVec 64 := 0x7FFF00000F38

theorem rz_load8 : Mem.loadInt rzD0.dmem rzA8 8 = some 0 := by
  simp only [rzD0, Mem.loadInt, Mem.loadBytes]
  simp only [Std.ExtHashMap.get?_eq_getElem?, zeroAt_getElem? 256 (by decide), List.range_succ,
    List.range_zero]
  decide

theorem rz_load200 : Mem.loadInt rzD0.dmem rzA200 8 = some 0 := by
  simp only [rzD0, Mem.loadInt, Mem.loadBytes]
  simp only [Std.ExtHashMap.get?_eq_getElem?, zeroAt_getElem? 256 (by decide), List.range_succ,
    List.range_zero]
  decide

/-- `-8(%rsp)` is in the red zone: for every `W` that does not wrap onto it, it is outside the
signal window. -/
theorem rz_notWin8 (W : Nat) (hW : W < 2 ^ 64 - 127) :
    ∀ i < 8, ¬ InSigWindow W (rspOf rzD0) (rzA8 + .ofNat 64 i) := by
  have h : ∀ i < 8, 2 ^ 64 - 127 ≤ (rspOf rzD0 - 128 - (rzA8 + .ofNat 64 i)).toNat := by decide
  intro i hi hw
  have := h i hi
  have := hw.2
  omega

/-- The bytes of `-200(%rsp)` are 65 to 72 bytes below `rsp - 128`. -/
theorem rz_dist200 : ∀ i < 8, (rspOf rzD0 - 128 - (rzA200 + .ofNat 64 i)).toNat = 72 - i := by
  decide

/-- `movq %rax, -8(%rsp); movq -8(%rsp), %rbx`, at 0x401000. -/
@[instance_reducible] def rzSafeHost : Host := rzHost (-8)

/-- `movq %rax, -200(%rsp); movq -200(%rsp), %rbx`, at 0x401000. -/
@[instance_reducible] def rzUnsafeHost : Host := rzHost (-200)

section Safe
attribute [local instance] rzSafeHost

/-- Non-vacuity of `step1H`: a program that keeps its data in the red zone satisfies the
round trip under signals, for every window size that does not wrap onto the red zone. -/
theorem redzone_safe (W : Nat) (hW : W < 2 ^ 64 - 127) :
    Eventually (step1H W) (PostH W rzPost) ⟨rzD0, 0x401000⟩ :=
  rz_eventually_step1H (-8) rfl W rzA8 rzAddr_8 ⟨0, rz_load8⟩ (rz_notWin8 W hW)

end Safe

section Unsafe
attribute [local instance] rzUnsafeHost

/-- Kraken proves the round trip through `-200(%rsp)` (without signals). -/
theorem redzone_unsafe_step1C : Eventually step1C rzPost ⟨rzD0, 0x401000⟩ :=
  eventually_step1C_of_step1H
    (rz_eventually_step1H (-200) rfl 0 rzA200 rzAddr_200 ⟨0, rz_load200⟩ fun _ _ h => by
      have := h.1; have := h.2; omega)

/-- It also survives signal frames of fewer than 65 bytes, which do not reach the slot. -/
theorem redzone_unsafe_small (W : Nat) (hW : W < 65) :
    Eventually (step1H W) (PostH W rzPost) ⟨rzD0, 0x401000⟩ :=
  rz_eventually_step1H (-200) rfl W rzA200 rzAddr_200 ⟨0, rz_load200⟩ fun i hi h => by
    have := rz_dist200 i hi
    have := h.2
    omega

/-- The data memory after the store of rax at `-200(%rsp)`. -/
def rzM1 : DataMem :=
  Mem.storeInt rzD0.dmem rzA200 Width.W64.bytes (rzD0.regs.get (.low .rax .W64)).toInt

/-- `Reach` holds for the real successor of the store. -/
theorem reach_store : Reach ⟨rzD0, 0x401000⟩ ⟨{ rzD0 with dmem := rzM1 }, 0x401001⟩ := by
  refine ⟨?_, ?_⟩ <;> rw [rz_store_eq (-200) rfl] <;>
    simp only [rzAddr_200, MachineData.store, Effects.All_require_write_access, rz_load200]
  · trivial
  · exact fun h => h rfl

/-- With no memory mapped, the store fails (`nonmem_store`): Kraken's step is stuck. -/
theorem rz_stuck : ¬ step1 Host.exe ⟨{ rzD0 with dmem := {} }, 0x401000⟩ (fun _ => True) := by
  rw [rz_store_eq (-200) rfl]
  have h : ∀ a, Mem.loadInt ({} : DataMem) a 8 = none := by
    intro a; simp [Mem.loadInt, Mem.loadBytes, List.range_succ]
  simp only [MachineData.store, Effects.All_require_write_access, h]
  exact id

/-- `Reach` is false from the stuck state, for every candidate successor. -/
theorem not_reach_stuck (s' : MachineState) :
    ¬ Reach ⟨{ rzD0 with dmem := {} }, 0x401000⟩ s' :=
  not_reach_of_stuck rz_stuck s'

theorem rzM1_mem : rzA200 + 7 ∈ rzM1 := by
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?]
  simp only [rzM1, rzD0, Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq]
  simp (disch := decide) only [Std.ExtHashMap.getElem?_union, get?_At,
    zeroAt_getElem? 256 (by decide)]
  decide

/-- After a signal frame overwrites the top byte of the slot with 0xFF, the load reads a
different value. -/
theorem rz_load_clobbered :
    Mem.loadInt (rzM1.insert (rzA200 + 7) 0xFF) rzA200 8 = some 0xFF22334455667788 := by
  simp only [rzM1, rzD0, Mem.loadInt, Mem.loadBytes, Mem.storeInt, Mem.storeBytes,
    Std.ExtHashMap.union_eq]
  simp (disch := decide) only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    Std.ExtHashMap.getElem?_union, zeroAt_getElem? 256 (by decide), get?_At, List.range_succ,
    List.range_zero]
  decide

/-- The extension catches the bug class: for every signal frame of at least 65 bytes, the round
trip through `-200(%rsp)` is not provable under signals, for any postcondition implying it. The
clobber writes 0xFF to `rsp - 193` between the store and the load. -/
theorem redzone_unsafe_not_step1H (W : Nat) (hW : 65 ≤ W) {post : MachineState → Prop}
    (hpost : ∀ s, post s → rzPost s) : ¬ Eventually (step1H W) post ⟨rzD0, 0x401000⟩ := by
  intro hev
  cases hev with
  | done _ h => exact absurd (hpost _ h).1 (by decide)
  | step _ mid h0 hrest =>
    have h0' := h0 _ (clobber_refl W _)
    unfold step1C at h0'
    rw [rz_store_eq (-200) rfl] at h0'
    simp only [rzAddr_200, MachineData.store, Effects.All_require_write_access] at h0'
    rw [rz_load200] at h0'
    cases hrest _ h0'.1 with
    | done _ h => exact absurd (hpost _ h).1 (by decide)
    | step _ mid' h1 hrest' =>
      have hwin : InSigWindow W (rzD0.regs.get64 .rsp) (rzA200 + 7) := by
        have h := rz_dist200 7 (by decide)
        exact ⟨by rw [show (7 : BitVec 64) = .ofNat 64 7 from rfl]; exact h ▸ by decide,
          by rw [show (7 : BitVec 64) = .ofNat 64 7 from rfl]; exact h ▸ hW⟩
      have h1' := h1 _ (clobber_insert W _ (rzA200 + 7) 0xFF rzM1_mem hwin)
      unfold step1C withMem at h1'
      rw [rz_load_eq (-200) rfl] at h1'
      simp only [rzAddr_200, MachineData.load, Effects.All_require_read_access] at h1'
      have hl := rz_load_clobbered
      unfold rzM1 at hl
      rw [show Width.W64.bytes = 8 from rfl] at h1' hl
      rw [hl] at h1'
      exact rz_end_stuck (-200) rfl W hpost (hrest' _ h1'.1) rfl (by decide)

/-- The same, for the clobber-closed postcondition of `RefinementSigFor`. -/
theorem redzone_unsafe_not_postH (W : Nat) (hW : 65 ≤ W) :
    ¬ Eventually (step1H W) (PostH W rzPost) ⟨rzD0, 0x401000⟩ :=
  redzone_unsafe_not_step1H W hW fun _ h => post_of_postH h

end Unsafe

end KrakenRefinement.Witness
