import KrakenRefinement.Sim.Pilot

/-!
# Non-vacuity of `refinement_pilot`

A concrete program with one instance of each pilot form, at 0x401000, under the default hint `{}`:

```
0x401000  48 8b 44 24 08   mov rax, [rsp + 8]
0x401005  48 01 d8         add rax, rbx
0x401008  48 89 44 24 08   mov [rsp + 8], rax
0x40100d  74 06            jz l
0x40100f  e8 00 00 00 00   call (next)
0x401014  c3               ret
0x401015                   l:
```

Proved: `pilot_progIn` (every instruction is in `S_pilot`), `pilot_encodable` (`Encodable`, with
the bytes above: `pilot_encode`), `pilot_R` (`R` between the Kraken start state `krStart`, rsp =
0x7FFF_0000_1000 with 24 mapped stack bytes, and the model state `xStart c`), and
`krStart_step1C` (Kraken's hypothesis holds from `krStart` for one step). So
`refinement_pilot_witness` instantiates `refinement_pilot` with every hypothesis discharged, and
`pilot_witness_run` is the resulting model run.

Labels go through `pilot_labels` because Kraken's `withAddresses` is well-founded recursion, which
the kernel does not unfold; memory lookups go through `getElem?_pilotMem` because `ExtHashMap`
lookups do not reduce. Everything else is `decide +kernel` on closed terms.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.Witness

/-- The pilot program. -/
def pilotProg : Program :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64))
      (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩)))),
   .instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))),
   .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .int64 8⟩)
      (.regOrMem (.reg (.low .rax .W64))))),
   .instr (.regular .W64 .W64 (.jcc .z "l")),
   .instr (.regular .W64 .W64 (.call (.rel (.int64 0)))),
   .instr (.regular .W64 .W64 .ret),
   .label "l"]

/-- The encoded length of each directive (the label gets the unused value 1). -/
def pilotSize : Nat → Nat
  | 0 => 5 | 1 => 3 | 2 => 5 | 3 => 2 | 4 => 5 | _ => 1

/-- The pilot layout, at 0x401000. -/
@[instance_reducible] def pilotLayout : Layout where
  start := 0x401000
  instrSize := pilotSize
  instrSize_pos i := by unfold pilotSize; split <;> decide

/-- Offsets of the directives from 0x401000. -/
def sb : Nat → Nat
  | 0 => 0 | 1 => 5 | 2 => 8 | 3 => 13 | 4 => 15 | 5 => 20 | _ => 21

theorem pilot_sizeBefore (j : Nat) :
    (pilotLayout.apply pilotProg).sizeBefore j = sb (min j 6) := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | n + 7 =>
    rw [show min (n + 7) 6 = 6 by omega]
    simp [Kraken.Executable.sizeBefore, Kraken.Layout.apply, pilotProg, List.take_of_length_le]
    rfl

/-- The pilot `Host`. -/
@[instance_reducible] def pilotHost : Host where
  prog := pilotProg
  layout := pilotLayout
  gotSlot _ := 0
  addr_determines_offset j k h := by
    simp only [Kraken.Executable.addrOf, pilot_sizeBefore] at h ⊢
    have : (pilotLayout.apply pilotProg).startAddr = 0x401000 := rfl
    rw [this] at h
    have c6 : ∀ x, min x 6 = 0 ∨ min x 6 = 1 ∨ min x 6 = 2 ∨ min x 6 = 3 ∨ min x 6 = 4 ∨
        min x 6 = 5 ∨ min x 6 = 6 := by omega
    obtain h1 | h1 | h1 | h1 | h1 | h1 | h1 := c6 j
    all_goals obtain h2 | h2 | h2 | h2 | h2 | h2 | h2 := c6 k
    all_goals rw [h1, h2] at h ⊢
    all_goals first | rfl | (revert h; decide)

section
attribute [local instance] pilotHost

theorem pilot_progIn : ProgIn S_pilot Host.prog := by
  intro k i hk
  match k with
  | 0 => cases hk; exact ⟨Or.inr (Or.inl ⟨_, _, _, rfl⟩), id⟩
  | 1 => cases hk; exact ⟨Or.inl ⟨_, _, _, rfl⟩, id⟩
  | 2 => cases hk; exact ⟨Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)), id⟩
  | 3 => cases hk; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))), id⟩
  | 4 => cases hk; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))), id⟩
  | 5 => cases hk; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))), id⟩
  | 6 => cases hk
  | n + 7 => cases hk

/-- The labels of the pilot program: `l` is at 0x401015 (after the 21 code bytes). -/
@[instance_reducible] def pilotLabels : Labels :=
  ⟨fun l => if l = "l" then 0x401015 else -1, fun _ => 0⟩

theorem pilot_labels : (inferInstance : Labels) = pilotLabels := by
  show Executable.labels (pilotLayout.apply pilotProg) (fun _ => 0) = _
  simp only [Executable.labels, pilotLabels, Kraken.Layout.apply, pilotProg, List.mapIdx_cons,
    List.mapIdx_nil, Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  congr 1
  funext l
  by_cases h : l = "l"
  · subst h; decide +kernel
  · simp [List.findSome?, Kraken.Directive.label.injEq, Ne.symm h, h]

/-- The bytes of each directive under the default hint `{}`. -/
def pilotBytes : Nat → List UInt8
  | 0 => [0x48, 0x8B, 0x44, 0x24, 0x08]
  | 1 => [0x48, 0x01, 0xD8]
  | 2 => [0x48, 0x89, 0x44, 0x24, 0x08]
  | 3 => [0x74, 0x06]
  | 4 => [0xE8, 0, 0, 0, 0]
  | 5 => [0xC3]
  | _ => []

theorem pilot_encode (k : Nat) (i : Instr) (hk : Host.prog[k]? = some (.instr i : Directive)) :
    Enc.enc.encode inferInstance (ctxAt Enc.enc (fun _ => {}) k) i = some (pilotBytes k) := by
  rw [pilot_labels]
  match k with
  | 0 => cases hk; decide +kernel
  | 1 => cases hk; decide +kernel
  | 2 => cases hk; decide +kernel
  | 3 => cases hk; decide +kernel
  | 4 => cases hk; decide +kernel
  | 5 => cases hk; decide +kernel
  | 6 => cases hk
  | n + 7 => cases hk

theorem pilot_codeBytes (k : Nat) : codeBytes Enc.enc (fun _ => {}) k = pilotBytes k := by
  unfold codeBytes
  split
  · next i h => rw [pilot_encode k i h]; rfl
  · next h =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact absurd rfl (h _)
    | 6 => rfl
    | n + 7 => rfl

theorem pilot_addrOf (k : Nat) : Host.addrOf k = 0x401000 + Int64.ofNat (sb (min k 6)) := by
  show (pilotLayout.apply pilotProg).startAddr +
    Int64.ofNat ((pilotLayout.apply pilotProg).sizeBefore k) = _
  rw [pilot_sizeBefore]
  rfl

theorem pilot_encodable : Encodable Enc.enc (fun _ => {}) := by
  refine ⟨fun k i hk => ⟨_, pilot_encode k i hk, ?_⟩, fun k i hk j hj => ?_⟩
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | 6 => cases hk
    | n + 7 => cases hk
  · have hk6 : k < 6 := by
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => omega
      | 6, h => cases h
      | n + 7, h => cases h
    have hj5 : j < 6 := by
      have : Host.layout.instrSize k ≤ 5 := by
        show pilotSize k ≤ 5; unfold pilotSize; split <;> omega
      omega
    have hc : ∀ a < 7, ∀ b < 6,
        Canonical ((0x401000 + Int64.ofNat (sb a) + Int64.ofNat b : Int64).toBitVec) := by
      decide +kernel
    rw [byteAddr, pilot_addrOf]
    exact hc _ (by omega) j hj5

/-! ## The start state -/

/-- Kraken's stack pointer at entry. -/
def rsp0 : BitVec 64 := 0x7FFF00001000

/-- 24 mapped zero bytes from `rsp - 8` to `rsp + 16`: the slot `call` pushes to and the slot
the two `mov`s access at `rsp + 8`. -/
def stack : List UInt8 := List.replicate 24 0

/-- Kraken's start data: rsp = 0x7FFF_0000_1000, every other register 0, the stack bytes. -/
def krData : MachineData := { regs := { rsp := 0x7FFF00001000 }, dmem := stack.At (rsp0 - 8) }

/-- Kraken's start state. -/
def krStart : MachineState := ⟨krData, 0x401000⟩

/-- The (key, byte) pairs of the model memory: the code bytes, then the stack bytes. -/
def memList : List (Nat × BitVec 8) :=
  (List.range 6).flatMap (fun k => (pilotBytes k).mapIdx (fun j (b : UInt8) =>
      (memKey (0x401000 + BitVec.ofNat 64 (sb k + j)), b.toBitVec))) ++
    (List.range 24).map (fun i => (memKey (rsp0 - 8 + BitVec.ofNat 64 i), 0))

/-- The model memory. -/
def pilotMem : Std.ExtHashMap Nat (BitVec 8) :=
  (∅ : Std.ExtHashMap Nat (BitVec 8)).insertMany memList

theorem getElem?_pilotMem (a : Nat) :
    pilotMem[a]? = memList.findSomeRev? (fun p => if p.1 == a then some p.2 else none) := by
  rw [pilotMem, Std.ExtHashMap.getElem?_insertMany_list, Std.ExtHashMap.getElem?_empty,
    Option.or_none]

theorem pilotMem_code : ∀ k < 6, ∀ j < (pilotBytes k).length,
    pilotMem[memKey (0x401000 + BitVec.ofNat 64 (sb k + j))]? =
      some ((pilotBytes k)[j]?.getD 0).toBitVec := by
  simp only [getElem?_pilotMem]
  decide +kernel

theorem pilotMem_stack : ∀ i < 24, pilotMem[memKey (rsp0 - 8 + BitVec.ofNat 64 i)]? = some 0 := by
  simp only [getElem?_pilotMem]
  decide +kernel

theorem pilot_byteAddr : ∀ k < 6, ∀ j < 6,
    (0x401000 + Int64.ofNat (sb k) + Int64.ofNat j : Int64).toBitVec =
      0x401000 + BitVec.ofNat 64 (sb k + j) := by
  decide +kernel

theorem pilot_stack_canonical : ∀ i < 24, Canonical (rsp0 - 8 + BitVec.ofNat 64 i) := by
  decide +kernel

theorem pilot_code_far : ∀ k < 6, ∀ j < 6,
    24 ≤ ((0x401000 + Int64.ofNat (sb k) + Int64.ofNat j : Int64).toBitVec - (rsp0 - 8)).toNat := by
  decide +kernel

theorem getElem?_krStart (a : BitVec 64) :
    krStart.data.dmem[a]? = stack[(a - (rsp0 - 8)).toNat]? :=
  get?_At stack (rsp0 - 8) a (by decide)

theorem pilotBytes_length (k : Nat) (hk : 0 < (pilotBytes k).length) :
    k < 6 ∧ (pilotBytes k).length < 6 := by
  unfold pilotBytes at hk ⊢; split at hk <;> simp_all

theorem load_stack8 :
    Mem.loadInt krStart.data.dmem (krStart.data.regs.get64 .rsp + (8 : Int64).toBitVec)
      Width.W64.bytes = some 0 := by
  simp only [krStart, krData, Width.bytes, Reg64s.get64, Mem.loadInt, Mem.loadBytes]
  simp (disch := decide) only [Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ,
    List.range_zero]
  decide

/-- The Kraken hypothesis is satisfiable from `krStart`: one step (the load) to 0x401005. -/
theorem krStart_step1C : Eventually step1C (fun s => s.pc = 0x401005) krStart := by
  refine .step _ (fun s : MachineState => s.pc = 0x401005) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 0) rfl rfl, movLoad_instrEffect, krAddr_eq]
  simp only [MachineData.load, Effects.All_require_read_access]
  rw [show ((8 : Int64) : ConstExpr).interp ⟨Host.addrOf 0, Host.addrOf 0 +
    Int64.ofNat (Host.layout.instrSize 0)⟩ = 8 from rfl, load_stack8]
  exact ⟨by decide, by decide, by decide⟩

variable [SailChoice]

/-- The model's start state: the user register file with rsp and rip set, the code and stack
bytes in memory. -/
def xStart (c : SailChoice.src.α) : XState :=
  { userState c with regs := (gprSet userInitRegs .rsp rsp0).insert .rip 0x401000, mem := pilotMem }

theorem pilot_R (c : SailChoice.src.α) : R Enc.enc (fun _ => {}) krStart (xStart c) where
  regs := by
    refine ⟨fun r => ?_, ?_⟩
    · show gprGet? ((gprSet userInitRegs .rsp rsp0).insert .rip 0x401000) r = _
      rw [gprGet?_insert_rip]
      by_cases hq : Reg64.rsp = r
      · subst hq; rw [gprGet?_gprSet_self]; rfl
      · rw [gprGet?_gprSet_ne _ _ hq]
        cases r <;> first | exact absurd rfl hq | exact (get?_userInitRegs _).trans rfl
    · show ((gprSet userInitRegs .rsp rsp0).insert .rip 0x401000).get? .zmms = _
      rw [get?_insert_ne (by decide), get?_zmms_gprSet, get?_userInitRegs]
      rfl
  flags := ⟨0x202, by
    show ((gprSet userInitRegs .rsp rsp0).insert .rip 0x401000).get? .rflags = _
    rw [get?_insert_ne (by decide), rflags_gprSet, get?_userInitRegs]; rfl,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  pc := ⟨Std.ExtDHashMap.get?_insert_self, by decide⟩
  dmem a v h := by
    rw [getElem?_krStart] at h
    have hi : (a - (rsp0 - 8)).toNat < 24 := by
      have := (List.getElem?_eq_some_iff.mp h).1; simpa [stack] using this
    have hv : v = 0 := by
      simp only [stack, List.getElem?_replicate] at h; split at h <;> simp_all
    have ha : a = rsp0 - 8 + BitVec.ofNat 64 (a - (rsp0 - 8)).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    subst hv
    rw [ha]
    exact ⟨pilot_stack_canonical _ hi, pilotMem_stack _ hi⟩
  code k j h := by
    have h' : j < (pilotBytes k).length := pilot_codeBytes k ▸ h
    obtain ⟨hk, hl⟩ := pilotBytes_length k (by omega)
    rw [show (codeBytes Enc.enc (fun _ => {}) k)[j] = ((pilotBytes k)[j]?.getD 0) by
      simp [pilot_codeBytes, List.getElem?_eq_getElem h']]
    rw [byteAddr, pilot_addrOf, Nat.min_eq_left (by omega), pilot_byteAddr k hk j (by omega)]
    exact pilotMem_code k hk j h'
  disj k j h := by
    have h' : j < (pilotBytes k).length := pilot_codeBytes k ▸ h
    obtain ⟨hk, hl⟩ := pilotBytes_length k (by omega)
    rw [byteAddr, pilot_addrOf, Nat.min_eq_left (by omega), Std.ExtHashMap.mem_iff_isSome_getElem?,
      getElem?_krStart,
      List.getElem?_eq_none (by simpa [stack] using pilot_code_far k hk j (by omega))]
    simp
  mode := userMode64_gpr_rip (userMode64_userState c) .rsp rsp0 0x401000 rfl

/-- Non-vacuity of `refinement_pilot`: on the pilot program, under the default hint, from
`krStart` and `xStart c`, every hypothesis but the Kraken proof holds. -/
theorem refinement_pilot_witness (c : SailChoice.src.α) (post : MachineState → Prop)
    (h : Eventually step1C post krStart) :
    ∃ n σ' s', runN n (xStart c) = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
      Frame krStart (xStart c) σ' ∧ SameDom krStart s' :=
  refinement_pilot (fun _ => {}) krStart (xStart c) post pilot_progIn pilot_encodable (pilot_R c) h


/-- The model run that `refinement_pilot` gives for the one-step Kraken proof. -/
theorem pilot_witness_run (c : SailChoice.src.α) :
    ∃ n σ' s', runN n (xStart c) = some σ' ∧ s'.pc = 0x401005 ∧ R Enc.enc (fun _ => {}) s' σ' ∧
      Frame krStart (xStart c) σ' ∧ SameDom krStart s' :=
  refinement_pilot_witness c _ krStart_step1C

end
end KrakenRefinement.Sim.Witness
