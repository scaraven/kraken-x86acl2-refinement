import KrakenRefinement.Statement

/-!
# Issue I-4 (Kraken #303): `.align 16, 0` is a no-op in Kraken, `add %al,(%rax)` on x86

Fork 6930e39c. The program is the single directive `.align 16, 0`
(`Operation.nopalign 16 (some 0)`) at 0x40100E, so its padding is 2 bytes. GNU `as` fills them
with the byte 0 (`alignPad (some 0) 2 = [0, 0]`, `gas-padding.out`), which decodes as
`00 00` = `add %al,(%rax)`.

* Kraken side (proved): `kraken_step` — from every state at 0x40100E, Kraken's step goes to the
  same data with pc 0x401010, for every pad byte; `kraken_step1C` — `step1C` holds with that
  successor (so `step_sim` must match it); `kraken_successor_unique`.
* Model side: `σ0 a` is a model state with rax = `a`, the code bytes `00 00` at 0x40100E and the
  data byte 0 at 0x600010; `R_holds` proves `R` between Kraken's state and `σ0 a`, for the
  concrete encoder `alignEnc` that follows `alignPad`. `not_R_zero_steps` proves that zero model
  steps cannot match Kraken's successor. The model is then *executed* (`#eval`, see `repro.out`):
  one step from `σ0 0x600010` writes 0x10 to 0x600010, where Kraken's successor keeps 0, and one
  step from `σ0 0x700010` (rax unmapped) fails.
* `not_stepSim_of_run`: from the two executed facts about `σ0 0x600010` (one step succeeds with
  the byte changed; a second step fails), `¬ StepSimFor alignEnc S` for every `S` containing
  `.align 16, 0`. The facts are evaluated by `#eval`, not proved (a kernel `decide` on a model
  step does not finish, DESIGN §6.3).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement

namespace AlignIssue

/-- `.align 16, 0`. -/
def alignInstr : Instr := .regular .W64 .W64 (.nopalign 16 (some 0))

/-- The one-directive program. -/
def alignProg : Program := [.instr alignInstr]

/-- One instruction of 2 bytes at 0x40100E (the padding to 0x401010). -/
@[instance_reducible] def alignLayout : Layout where
  start := 0x40100E
  instrSize _ := 2
  instrSize_pos _ := Nat.two_pos

/-- The laid-out program, as a literal. -/
def alignExe : Executable where
  startAddr := 0x40100E
  program := [{ directive := .instr alignInstr, size := 2 }]

theorem align_apply : alignLayout.apply alignProg = alignExe := rfl

theorem align_sizeBefore (j : Nat) : (alignLayout.apply alignProg).sizeBefore j = 2 * min j 1 := by
  rw [align_apply]
  match j with
  | 0 => rfl
  | n + 1 => simp [Kraken.Executable.sizeBefore, alignExe, List.take_of_length_le]

/-- The program's `Host`. -/
@[instance_reducible] def alignHost : Host where
  prog := alignProg
  layout := alignLayout
  gotSlot _ := 0
  addr_determines_offset j k h := by
    simp only [Kraken.Executable.addrOf, align_sizeBefore] at h ⊢
    have : (alignLayout.apply alignProg).startAddr = 0x40100E := rfl
    rw [this] at h
    obtain h1 | h1 : min j 1 = 0 ∨ min j 1 = 1 := by omega
    all_goals obtain h2 | h2 : min k 1 = 0 ∨ min k 1 = 1 := by omega
    all_goals rw [h1, h2] at h ⊢
    all_goals first | rfl | (revert h; decide)

attribute [local instance] alignHost

/-! ## Kraken side -/

/-- Kraken's step over `.align 16, 0`: the data is unchanged and pc moves past the padding. -/
theorem kraken_step (d : MachineData) (Q : MachineState → Prop) :
    step1 Host.exe ⟨d, 0x40100E⟩ Q ↔ Q ⟨d, 0x401010⟩ := by
  have : Host.exe = alignExe := rfl
  simp only [step1, Executable.step, this, alignExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  simp (config := {decide := true}) only [List.dropWhile_cons, List.takeWhile_cons,
    List.map_cons, List.map_nil, Directives.interp, ↓reduceIte, List.takeWhile_nil]
  exact Iff.rfl

/-- `step1C` holds (for a canonical rsp), with the unique successor `⟨d, 0x401010⟩`. -/
theorem kraken_step1C (d : MachineData) (hd : Canonical (rspOf d)) :
    step1C ⟨d, 0x40100E⟩ (· = ⟨d, 0x401010⟩) :=
  (kraken_step d _).mpr ⟨rfl, (by decide : Canonical (0x401010 : Int64).toBitVec), hd⟩

/-- Every state Kraken can step to satisfies every postcondition Kraken proves: it is
`⟨d, 0x401010⟩`. -/
theorem kraken_successor_unique (d : MachineData) (Q : MachineState → Prop)
    (h : step1C ⟨d, 0x40100E⟩ Q) : Q ⟨d, 0x401010⟩ :=
  ((kraken_step d _).mp h).1

/-! ## A concrete encoder following `alignPad` -/

/-- Encodes only `.nopalign`, as `alignPad` of the gap to the next multiple of the alignment. -/
def alignEnc : Encoder where
  Hint := Unit
  encode _ ctx
    | .regular .W64 .W64 (.nopalign a pad) => some (alignPad pad (alignGap a ctx.addr))
    | _ => none

/-- The (only) hint function. -/
def hints : Nat → alignEnc.Hint := fun _ => ()

theorem alignPad_zero_two : alignPad (some 0) 2 = [0, 0] := rfl

theorem codeBytes_zero : codeBytes alignEnc hints 0 = [0, 0] := rfl

theorem codeBytes_succ (k : Nat) : codeBytes alignEnc hints (k + 1) = [] := by
  simp [codeBytes, Host.prog, alignProg]

theorem prog_instr {k : Nat} {i : Instr} (h : Host.prog[k]? = some (.instr i : Directive)) :
    k = 0 ∧ i = alignInstr := by
  match k with
  | 0 =>
    simp only [Host.prog, alignProg, List.getElem?_cons_zero, Option.some.injEq,
      Kraken.Directive.instr.injEq] at h
    exact ⟨rfl, h.symm⟩
  | k + 1 => simp [Host.prog, alignProg] at h

theorem byteAddr_zero (j : Nat) : byteAddr 0 j = (0x40100E + Int64.ofNat j : Int64).toBitVec := rfl

theorem encodable : Encodable alignEnc hints := by
  refine ⟨fun k i h => ?_, fun k i h j hj => ?_⟩ <;> obtain ⟨rfl, rfl⟩ := prog_instr h
  · exact ⟨[0, 0], rfl, rfl⟩
  · have : j ≤ 2 := hj
    rw [byteAddr_zero]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals decide

/-! ## The model state and `R` -/

/-- The data address that rax points to in the mapped run. -/
abbrev dataAddr : BitVec 64 := 0x600010

/-- The model register file: `userInitVal`, with rax = `a` and rip = 0x40100E. -/
def xVal (a : BitVec 64) : (r : Register) → RegisterType r
  | .rax => a
  | .rip => 0x40100E
  | r => userInitVal r

/-- Kraken's data memory: one zero byte at 0x600010. -/
def dataSpec : MemSpec := [.bytes dataAddr [0]]

/-- Model memory: the data byte and the two code bytes `00 00` at 0x40100E. -/
def memSpec : MemSpec := [.bytes dataAddr [0], .bytes 0x40100E [0, 0]]

instance : SailChoice := ⟨trivialChoiceSource⟩

/-- The model state. -/
def σ0 (a : BitVec 64) : XState :=
  { regs := regsOf (xVal a) allRegisters, choiceState := (), mem := memSpec.toXMem, tags := (),
    cycleCount := 0, sailOutput := #[] }

/-- Kraken's state: rax = `a`, everything else default, the data byte mapped. -/
def kd (a : BitVec 64) : MachineData := { regs := { rax := .ofBitVec a }, dmem := dataSpec.toDMem }

theorem get?_σ0 (a : BitVec 64) (r : Register) : (σ0 a).regs.get? r = some (xVal a r) :=
  get?_regsOf _ allRegisters r (mem_allRegisters r)

theorem memSpec_wf : memSpec.WF := by
  intro r hr; simp only [memSpec, List.mem_cons, List.not_mem_nil] at hr
  rcases hr with rfl | rfl | h <;> first | decide | exact h.elim

theorem memSpec_canon : memSpec.AllCanonical := by
  intro r hr; simp only [memSpec, List.mem_cons, List.not_mem_nil] at hr
  rcases hr with rfl | rfl | h
  · intro i hi; simp only [Region.len, List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    decide
  · intro i hi; simp only [Region.len, List.length_cons, List.length_nil] at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide
  · exact h.elim

theorem dataSpec_wf : dataSpec.WF := by
  intro r hr; simp only [dataSpec, List.mem_cons, List.not_mem_nil] at hr
  rcases hr with rfl | h <;> first | decide | exact h.elim

/-- Model memory at the key of a canonical address. -/
theorem xmem_get {b : BitVec 64} (hb : Canonical b) :
    memSpec.toXMem[memKey b]? = (memSpec.get? b).map UInt8.toBitVec := by
  rw [MemSpec.getElem?_toXMem memSpec_canon hb, MemSpec.getElem?_toDMem memSpec_wf]

theorem zmms_eq : userInitVal .zmms = zmmVec ({} : RegZmms) := by
  decide +kernel

theorem code_get (j : Nat) (hj : j < 2) :
    memSpec.toXMem[memKey (byteAddr 0 j)]? = some (0 : UInt8).toBitVec := by
  have hc : Canonical (byteAddr 0 j) := by
    rw [byteAddr_zero]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals decide
  rw [xmem_get hc, byteAddr_zero]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals decide

/-- `R` holds between Kraken's state at 0x40100E and the model state, for every rax. -/
theorem R_holds (a : BitVec 64) : R alignEnc hints ⟨kd a, 0x40100E⟩ (σ0 a) := by
  refine ⟨⟨fun r => ?_, ?_⟩, ?_, ⟨get?_σ0 a .rip, ?_⟩, fun b v h => ?_, fun k j h => ?_,
    fun k j h hm => ?_, ⟨fun r hr => ?_, ?_, ?_, ?_⟩⟩
  · cases r <;> simp only [gprGet?, get?_σ0] <;> first | rfl | simp [kd, Reg64s.get64]
  · rw [get?_σ0]
    exact congrArg some zmms_eq
  · refine ⟨0x202, get?_σ0 a .rflags, ?_⟩
    exact (by decide : (0x202 : BitVec 32)[0] = false ∧ (0x202 : BitVec 32)[2] = false ∧
      (0x202 : BitVec 32)[4] = false ∧ (0x202 : BitVec 32)[6] = false ∧
      (0x202 : BitVec 32)[7] = false ∧ (0x202 : BitVec 32)[11] = false ∧
      (0x202 : BitVec 32)[10] = false)
  · exact (by decide : Canonical (0x40100E : Int64).toBitVec)
  · -- data: the only region decides
    change dataSpec.toDMem[b]? = some v at h
    rw [MemSpec.getElem?_toDMem dataSpec_wf] at h
    simp only [dataSpec, MemSpec.get?, List.findSome?_cons, List.findSome?_nil, Region.get?,
      Region.base, Region.len, List.length_cons, List.length_nil] at h
    by_cases hlt : (b - dataAddr).toNat < 0 + 1
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      have hb : b = dataAddr := by
        have h0 : b - dataAddr = 0 := BitVec.eq_of_toNat_eq (by have : (0 : BitVec 64).toNat = 0 := rfl; omega)
        have := BitVec.sub_add_cancel b dataAddr
        rw [h0] at this
        simpa using this.symm
      subst hb
      have hc : Canonical dataAddr := by decide
      refine ⟨hc, ?_⟩
      show memSpec.toXMem[_]? = _
      rw [xmem_get hc, ← h]
      decide
    · simp only [hlt, ↓reduceIte] at h
      cases h
  · cases k with
    | zero =>
      have hj : j < 2 := by simpa [codeBytes_zero] using h
      simp only [codeBytes_zero]
      show memSpec.toXMem[_]? = _
      rw [code_get j hj]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals rfl
    | succ k => simp [codeBytes_succ] at h
  · cases k with
    | zero =>
      have hj : j < 2 := by simpa [codeBytes_zero] using h
      change byteAddr 0 j ∈ dataSpec.toDMem at hm
      rw [Std.ExtHashMap.mem_iff_isSome_getElem?, MemSpec.getElem?_toDMem dataSpec_wf,
        byteAddr_zero] at hm
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals revert hm; decide
    | succ k => simp [codeBytes_succ] at h
  · rw [get?_σ0]
    cases r <;> first | rfl | exact (hr.1 rfl).elim
  · exact ⟨_, get?_σ0 a .msrs, (by decide : (userInitVal .msrs)[0] = 0xD01)⟩
  · exact ⟨_, get?_σ0 a .seg_hidden_bases, (by decide : (userInitVal .seg_hidden_bases)[0] = 0),
      (by decide : (userInitVal .seg_hidden_bases)[1] = 0),
      (by decide : (userInitVal .seg_hidden_bases)[2] = 0),
      (by decide : (userInitVal .seg_hidden_bases)[3] = 0)⟩
  · exact ⟨_, get?_σ0 a .rflags, (by decide : (userInitVal .rflags)[1] = true),
      (by decide : (userInitVal .rflags)[8] = false),
      (by decide : (userInitVal .rflags)[18] = false)⟩

/-- Zero model steps do not match: the model's rip is still 0x40100E. -/
theorem not_R_zero_steps (a : BitVec 64) : ¬ R alignEnc hints ⟨kd a, 0x401010⟩ (σ0 a) :=
  fun h => by
    have := Option.some.inj ((get?_σ0 a .rip).symm.trans h.pc.1)
    exact absurd this (by decide : ¬ (0x40100E : BitVec 64) = (0x401010 : Int64).toBitVec)

/-- What `R` demands of a model state matching Kraken's successor: rip = 0x401010 and the data
byte at 0x600010 still 0. -/
theorem R_successor_needs (a : BitVec 64) (σ' : XState)
    (h : R alignEnc hints ⟨kd a, 0x401010⟩ σ') :
    σ'.regs.get? .rip = some 0x401010 ∧ σ'.mem[memKey dataAddr]? = some 0 := by
  refine ⟨h.pc.1, (h.dmem dataAddr 0 ?_).2⟩
  change dataSpec.toDMem[dataAddr]? = some 0
  rw [MemSpec.getElem?_toDMem dataSpec_wf]
  decide

/-- `step_sim` is refuted for every instruction set containing `.align 16, 0`, given two facts
about the model run from `σ0 0x600010` that are executed below, not proved: one step succeeds
with the data byte changed, and a second step fails. -/
theorem not_stepSim_of_run (S : Instr → Prop) (hS : S alignInstr) (σ1 : XState)
    (h1 : xstep (σ0 0x600010) = some σ1) (h1m : σ1.mem[memKey dataAddr]? ≠ some 0)
    (h2 : xstep σ1 = none) : ¬ StepSimFor alignEnc S := by
  intro h
  have hp : ProgIn S Host.prog := fun k i hk => by
    obtain ⟨-, rfl⟩ := prog_instr hk
    exact ⟨hS, id⟩
  obtain ⟨n, σ', s', hrun, rfl, hR, -, -⟩ :=
    h hints ⟨kd 0x600010, 0x40100E⟩ (σ0 0x600010) _ hp encodable (R_holds _)
      (kraken_step1C (kd 0x600010) (by decide))
  match n, hrun with
  | 0, hrun =>
    cases hrun
    exact not_R_zero_steps _ hR
  | 1, hrun =>
    simp only [runN, h1, Option.bind_some, Option.some.injEq] at hrun
    subst hrun
    exact h1m (R_successor_needs _ _ hR).2
  | n + 2, hrun =>
    rw [runN, h1, Option.bind_some, runN, h2, Option.bind_none] at hrun
    cases hrun

/-! ## Executing the model (evaluated, not proved: the compiled evaluator is trusted here) -/

/-- The control: `.align 16` (no fill byte), whose 2 padding bytes are `66 90` (`xchg %ax,%ax`). -/
def σNop : XState :=
  { σ0 0x600010 with mem := MemSpec.toXMem [.bytes dataAddr [0], .bytes 0x40100E [0x66, 0x90]] }

def showErr : Sail.Error exception → String
  | .User (.Emsg m) => s!"model exception: {m}"
  | e => e.print

def showState (σ : XState) : String :=
  let rip := match σ.regs.get? .rip with | some v => v.toHex | none => "?"
  let m := match σ.mem[memKey dataAddr]? with | some v => "0x" ++ v.toHex | none => "unmapped"
  s!"rip=0x{rip} mem[0x600010]={m}"

def report (name : String) (σ : XState) : IO Unit := do
  IO.println s!"{name}"
  IO.println s!"  start:  {showState σ}"
  match (Out.Functions.x86_fetch_decode_execute ()).run σ with
  | .error e _ => IO.println s!"  step 1: ERROR {showErr e}"
  | .ok _ σ1 =>
    IO.println s!"  step 1: OK {showState σ1}"
    match (Out.Functions.x86_fetch_decode_execute ()).run σ1 with
    | .error e _ => IO.println s!"  step 2: ERROR {showErr e}"
    | .ok _ σ2 => IO.println s!"  step 2: OK {showState σ2}"

end AlignIssue

open AlignIssue in
#eval do
  IO.println "Kraken successor (kraken_successor_unique, R_successor_needs): rip=0x401010 mem[0x600010]=0x00"
  report "control: .align 16 (bytes 66 90), rax=0x600010" σNop
  report ".align 16, 0 (bytes 00 00), rax=0x600010 (mapped, al=0x10)" (σ0 0x600010)
  report ".align 16, 0 (bytes 00 00), rax=0x700010 (unmapped)" (σ0 0x700010)
  -- the two hypotheses of `not_stepSim_of_run`, evaluated
  IO.println s!"h1/h1m: (xstep (σ0 0x600010)).map (mem[0x600010]) = {repr ((xstep (σ0 0x600010)).map (fun σ : XState => σ.mem[memKey dataAddr]?))}"
  IO.println s!"h2: ((xstep (σ0 0x600010)).bind xstep).isNone = {((xstep (σ0 0x600010)).bind xstep).isNone}"

#print axioms AlignIssue.kraken_step
#print axioms AlignIssue.kraken_step1C
#print axioms AlignIssue.kraken_successor_unique
#print axioms AlignIssue.encodable
#print axioms AlignIssue.R_holds
#print axioms AlignIssue.not_R_zero_steps
#print axioms AlignIssue.R_successor_needs
#print axioms AlignIssue.not_stepSim_of_run
