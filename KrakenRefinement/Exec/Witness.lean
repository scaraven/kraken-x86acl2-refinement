import KrakenRefinement.Exec.Determinism
import KrakenRefinement.Exec.FakeLayout

/-!
# Non-vacuity of the `eval` ↔ `step1` link

A program of three instructions and two labels under a concrete `Host` (start 0x401000, every
instruction 4 bytes):

```
main: leaq 41, %rax        # 0x401000
      jne end              # 0x401004, taken: ZF is clear
      incq %rax            # 0x401008, skipped
end:                       # 0x40100c
```

`w_eval`: the mirror `evalT` with `until_ := (pc = 0x40100c)` returns `.ok s1` (rax = 41 at
`end`), computed by `rfl` (no `native_decide`). `w_steps` instantiates `evalT_ok_host`: `s1`
is reached from `s0` by `step1` outcomes. The run crosses a label, takes the jump and leaves
`incq` unexecuted.

`d_error` / `d_fails`: a program whose first directive is a data byte; `evalT` returns the
`unimplemented` error, and `evalT_error_host` gives a reachable state where `step1` is `False`.

`u_step`: the fuzz runner's step on `leaq 41, %rax` (index 1 of `wProg`) meets no `undefined`, so
`fuzzStep_unique` gives `step1 Host.exe Host.gotSlot s0 Q ↔ Q ⟨rax = 41, 0x401004⟩`.

**Programs laid out by the runner** (`Program.fakeLayout`, opaque hash, so the start address and
the instruction sizes stay symbolic), under `fakeHost`:

* `f_eval`, `f_steps`: `main: leaq 41, %rax` run by `evalT` with `eval`'s default labels;
  `evalT_ok_host` gives the `step1` chain. `f_none_steps`: the same run through
  `evalT_none_ok_host`.
* `f_step`: `fuzzStep_unique` on the runner's step of `leaq`.
* `t_leaf`: the runner's step on `testq %rax, %rax`, whose AF is `undefined`: `evalEffectsT`
  reports the `undefined` (`test_effects`, flag `true`), and `fuzzStep_leaf` makes the state it
  computed a `step1` outcome, for every hash.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Exec.Witness

/-- `main: leaq 41, %rax; jne end; incq %rax; end:` -/
def wProg : Program :=
  [.label "main",
   .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))),
   .instr (.regular .W64 .W64 (.jcc .nz "end")),
   .instr (.regular .W64 .W64 (.inc (.reg (.low .rax .W64)))),
   .label "end"]

/-- Every instruction is 4 bytes; the program starts at 0x401000. -/
@[instance_reducible] def wLayout : Kraken.Layout wProg where
  start := 0x401000
  instrSize _ := 4
  instrSize_pos _ := by decide

/-- The laid-out program, as a literal. -/
def wExe : Executable where
  startAddr := 0x401000
  program :=
    [{ directive := .label "main", size := 0 },
     { directive :=
         .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))),
       size := 4 },
     { directive := .instr (.regular .W64 .W64 (.jcc .nz "end")), size := 4 },
     { directive := .instr (.regular .W64 .W64 (.inc (.reg (.low .rax .W64)))), size := 4 },
     { directive := .label "end", size := 0 }]

theorem w_apply : wLayout.apply wProg = wExe := rfl

/-- The program's `Host`, without GOT slots (as `Executable.eval` runs it by default). -/
@[instance_reducible] def wHost : Host where
  prog := wProg
  layout := { wLayout with no_overflow := by decide, unique_labels := by decide }
  gotSlot _ := none

/-- The labels `eval` and `step1` use for this program. -/
@[instance_reducible] def wLabels : Labels := wExe.labels

/-- Start: all-zero state at `main`. -/
def s0 : MachineState := ⟨{}, 0x401000⟩

/-- Result: rax = 41, at `end`. -/
def s1 : MachineState := ⟨({} : MachineData).setReg (.low .rax .W64) 41, 0x40100c⟩

theorem w_end : wLabels.label? "end" = some 0x40100c := by
  unfold wLabels Kraken.Executable.labels
  simp (config := {decide := true}) only [wExe, Kraken.Executable.withAddresses.eq_1,
    Kraken.Executable.withAddresses.eq_2, List.findSome?_cons, Kraken.Directive.isLabel]

/-- The state after `leaq`: rax = 41, at the `jne`. -/
def sm : MachineState := ⟨({} : MachineData).setReg (.low .rax .W64) 41, 0x401004⟩

theorem w_at0 : wExe.directivesAtAddress 0x401000 =
    [{ directive := .label "main", size := 0 },
     { directive :=
         .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))),
       size := 4 }] := by
  simp (config := {decide := true}) only [wExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2,
    List.dropWhile_cons, List.takeWhile_cons, List.map_cons, List.map_nil, ↓reduceIte]

theorem w_at4 : wExe.directivesAtAddress 0x401004 =
    [{ directive := .instr (.regular .W64 .W64 (.jcc .nz "end")), size := 4 }] := by
  simp (config := {decide := true}) only [wExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2,
    List.dropWhile_cons, List.takeWhile_cons, List.map_cons, List.map_nil, ↓reduceIte]

theorem w_step0 :
    wExe.step s0 .done wLabels = .require_exec_access ⟨0x401000, 0x401004⟩ (fun _ => .done sm) := by
  simp only [Executable.step, s0, w_at0, Directives.interp, Directive.interp, Instr.interp,
    Operation.interp]
  rfl

theorem w_step1 :
    wExe.step sm .done wLabels = .require_exec_access ⟨0x401004, 0x401008⟩ (fun _ => .done s1) := by
  simp only [Executable.step, sm, w_at4, Directives.interp, Directive.interp, Instr.interp,
    Operation.interp]
  simp (config := {decide := true}) only [MachineData.setReg, ↓reduceIte,
    Kraken.Labels.label!_of_label? w_end]
  rfl

theorem w_eval : evalT 3 wExe s0 (fun s => s.pc == 0x40100c) wLabels = .ok s1 := by
  rw [evalT, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), w_step0, handleEffectsT,
    handleEffectsT, evalT, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), w_step1, handleEffectsT,
    handleEffectsT, evalT, ite_eq_left_of_eq_true _ _ (eq_true (by decide))]

section
attribute [local instance] wHost

/-- `evalT_ok_host`, instantiated: the result is reached by `step1` outcomes and is at `end`. -/
theorem w_steps : Steps (Step1Leaf Host.exe inferInstance) s0 s1 ∧ s1.pc = 0x40100c :=
  ⟨(evalT_ok_host (until_ := fun s => s.pc == 0x40100c) (fuel := 3) w_eval).1, rfl⟩

end

/-! ## The error path -/

/-- A program whose first directive is the data byte `0x90`. -/
def dExe : Executable where
  startAddr := 0x401000
  program := [{ directive := .byteArray ⟨#[0x90]⟩, size := 1 }]

/-- The program of `dExe`. -/
def dProg : Program := [.byteArray ⟨#[0x90]⟩]

@[instance_reducible] def dLayout : Kraken.Layout dProg where
  start := 0x401000
  instrSize _ := 1
  instrSize_pos _ := by decide

@[instance_reducible] def dHost : Host where
  prog := dProg
  layout := { dLayout with no_overflow := by decide, unique_labels := by decide }

theorem d_apply : dLayout.apply dProg = dExe := rfl

theorem d_at : dExe.directivesAtAddress 0x401000 = dExe.program := by
  simp (config := {decide := true}) only [dExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2,
    List.dropWhile_cons, List.takeWhile_cons, List.takeWhile_nil, List.map_cons, List.map_nil,
    ↓reduceIte]

theorem d_step : dExe.step s0 .done dExe.labels =
    .unimplemented "Unimplemented: execution reached data block at 4198400" := by
  simp only [Executable.step, s0]
  rw [d_at]
  simp only [dExe, Directives.interp, Directive.interp]
  rfl

/-- `eval` stops with Kraken's `unimplemented` message on the data byte. -/
theorem d_error :
    ∃ msg, evalT 1 dExe s0 (fun _ => false) dExe.labels = .error msg ∧ msg ≠ outOfFuel := by
  refine ⟨"Unimplemented: execution reached data block at 4198400", ?_, ?_⟩
  · rw [evalT, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), d_step]
    rfl
  · decide

section
attribute [local instance] dHost

/-- `evalT_error_host`, instantiated: a reachable state where `step1` is `False`. -/
theorem d_fails :
    ∃ t, Steps (Step1Leaf Host.exe inferInstance) s0 t ∧ ∀ Q, ¬ step1 Host.exe Host.gotSlot t Q := by
  obtain ⟨msg, h, hne⟩ := d_error
  exact evalT_error_host (fuel := 1) (until_ := fun _ => false) h hne

end

/-! ## A fuzz step without `undefined` -/

section
attribute [local instance] wHost

/-- The runner's step on `leaq 41, %rax` returns rax = 41 and reports no `undefined`. -/
theorem u_eval (h : UInt64) : evalEffectsT h false
    (Directive.interp
      (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))))
      ({} : MachineData) ⟨0x401000, 0x401000 + .ofNat 4⟩
      (fun s =>
        .done ⟨s, (⟨(0x401000 : Int64), 0x401000 + .ofNat 4⟩ : Std.Rco Int64).upper⟩)
      (fun _ _ => .unimplemented "jump")) =
    some (({} : MachineData).setReg (.low .rax .W64) 41, false) := by
  simp only [Directive.interp, Instr.interp, Operation.interp]
  simp only [evalEffectsT, Option.some.injEq, Prod.mk.injEq, and_true]
  congr 1

/-- `fuzzStep_unique`, instantiated: `step1` from `s0` holds for `Q` exactly when `Q` holds at the
state the runner computed. -/
theorem u_step (Q : MachineState → Prop) :
    step1 Host.exe Host.gotSlot s0 Q ↔
      Q ⟨({} : MachineData).setReg (.low .rax .W64) 41, 0x401000 + .ofNat 4⟩ := by
  have hc : Host.exe.program[1]? = some { directive := .instr (.regular .W64 .W64
      (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))), size := 4 } := by
    show (wLayout.apply wProg).program[1]? = _
    rw [w_apply]; rfl
  have ha : Host.addrOf 1 = 0x401000 := by decide
  have := fuzzStep_unique hc (by decide) {} 0 (d' := ({} : MachineData).setReg (.low .rax .W64) 41)
    (by rw [ha]; exact u_eval 0) Q
  rw [ha] at this
  exact this

end

/-! ## Programs laid out by the runner (`Program.fakeLayout`) -/

/-- `leaq 41, %rax` -/
def leaInstr : Instr := .regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))

/-- `main: leaq 41, %rax` -/
def fProg : Program := [.label "main", .instr leaInstr]

/-- The program is short enough for `fakeHost`. -/
theorem f_size : (fProg.map fakeSizeBound).sum < 2 ^ 16 := by decide

/-- The runner's executable for `fProg`. -/
abbrev fExe : Executable := fProg.fakeLayout

/-- `fProg` has one label. -/
theorem f_labels : (Kraken.Program.labels fProg).Nodup := by decide

/-- The (hash-dependent) size `fakeLayout` gives `leaq`. -/
def fSz : Nat := @Kraken.Layout.size _ _ fProg (fakeLayoutOf fProg) 1

theorem f_program : fExe.program =
    [{ directive := .label "main", size := 0 }, { directive := .instr leaInstr, size := fSz }] :=
  rfl

/-- A label followed by one directive: both start at the start address. -/
private theorem at_start (a : Int64) (l : Label) (c : Kraken.Sized Directive) :
    (⟨a, [{ directive := .label l, size := 0 }, c]⟩ : Executable).directivesAtAddress a =
      [{ directive := .label l, size := 0 }, c] := by
  simp [Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses.eq_1,
    Kraken.Executable.withAddresses.eq_2]

theorem f_at : fExe.directivesAtAddress fExe.startAddr = fExe.program := by
  show (⟨fExe.startAddr, fExe.program⟩ : Executable).directivesAtAddress _ = _
  rw [f_program]
  exact at_start _ _ _

/-- Start: all-zero state at the start address. -/
def f0 : MachineState := ⟨{}, fExe.startAddr⟩
/-- Result: rax = 41, after `leaq`. -/
def f1 : MachineState :=
  ⟨({} : MachineData).setReg (.low .rax .W64) 41, fExe.startAddr + .ofNat 0 + .ofNat fSz⟩

/-- The mirror of `eval` runs `fProg` to rax = 41. -/
theorem f_eval :
    evalT 2 fExe f0 (fun s => s.data.regs.rax == 41) fExe.labels = .ok f1 := by
  rw [evalT]
  simp only [Executable.step, f0, f_at, f_program]
  simp only [Directives.interp, Directive.interp, leaInstr, Instr.interp, Operation.interp]
  simp (config := {decide := true}) only [MachineData.setReg, ↓reduceIte, handleEffectsT]
  rw [evalT]
  simp (config := {decide := true}) only [↓reduceIte, f1]
  rfl

/-- The runner's step on `leaq 41, %rax`, at any address. -/
theorem lea_effects [Labels] (h : UInt64) (p : Std.Rco Int64) :
    evalEffectsT h false (Directive.interp (.instr leaInstr) ({} : MachineData) p
      (fun s => .done ⟨s, p.upper⟩) (fun _ _ => .unimplemented "jump")) =
    some (({} : MachineData).setReg (.low .rax .W64) 41, false) := by
  simp only [leaInstr, Directive.interp, Instr.interp, Operation.interp]
  rfl

/-- The runner's program as a `Host`. -/
@[instance_reducible] def fHost : Host := fakeHost fProg f_size f_labels

section
attribute [local instance] fHost

/-- `evalT_ok_host`, instantiated on a `fakeLayout` program. -/
theorem f_steps : Steps (Step1Leaf Host.exe inferInstance) f0 f1 ∧ f1.data.regs.rax = 41 :=
  ⟨(evalT_ok_host (until_ := fun s => s.data.regs.rax == 41) (fuel := 2) f_eval).1, rfl⟩

/-- `evalT_none_ok_host`, instantiated. -/
theorem f_none_steps : Steps (Step1Leaf Host.exe inferInstance) f0 f1 :=
  (evalT_none_ok_host (until_ := fun s => s.data.regs.rax == 41) rfl f_eval).1

/-- `fuzzStep_unique`, instantiated on a `fakeLayout` program. -/
theorem f_step (Q : MachineState → Prop) :
    step1 Host.exe Host.gotSlot ⟨{}, Host.addrOf 1⟩ Q ↔
      Q ⟨({} : MachineData).setReg (.low .rax .W64) 41, Host.addrOf 1 + .ofNat fSz⟩ :=
  fuzzStep_unique (c := { directive := .instr leaInstr, size := fSz }) rfl
    ((fakeLayoutOf fProg).instrSize_pos 1) {} 0 (lea_effects 0 _) Q
end

/-- `testq %rax, %rax` (AF `undefined`) -/
def testInstr : Instr := .regular .W64 .W64 (.test (.reg (.low .rax .W64)) (.reg (.low .rax .W64)))
/-- A one-instruction program. -/
def tProg : Program := [.instr testInstr]
/-- The program is short enough for `fakeHost`. -/
theorem t_size : (tProg.map fakeSizeBound).sum < 2 ^ 16 := by decide
/-- `tProg` has no labels. -/
theorem t_labels : (Kraken.Program.labels tProg).Nodup := by decide
/-- The size `fakeLayout` gives `testq`. -/
def tSz : Nat := @Kraken.Layout.size _ _ tProg (fakeLayoutOf tProg) 0

/-- What `testq %rax, %rax` leaves from the all-zero state when AF is resolved to `af`. -/
def tData (af : Bool) : MachineData :=
  { ({} : MachineData) with
    status := .from_result (0 : BitVec 64) { cf := false, af, of := false } }

/-- The runner's step on `testq` resolves AF from the hash and reports an `undefined`. -/
theorem test_effects [Labels] (h : UInt64) (p : Std.Rco Int64) :
    evalEffectsT h false (Directive.interp (.instr testInstr) ({} : MachineData) p
      (fun s => .done ⟨s, p.upper⟩) (fun _ _ => .unimplemented "jump")) =
    some (tData (NondetSupportingType.from_hash h), true) := by
  simp only [testInstr, Directive.interp, Instr.interp, Operation.interp]
  rfl

/-- `tProg` as a `Host`. -/
@[instance_reducible] def tHost : Host := fakeHost tProg t_size t_labels

section
attribute [local instance] tHost
/-- `fuzzStep_leaf` through an `undefined` node, instantiated. -/
theorem t_leaf (h : UInt64) :
    Step1Leaf Host.exe inferInstance ⟨{}, Host.addrOf 0⟩
      ⟨tData (NondetSupportingType.from_hash h), Host.addrOf 0 + .ofNat tSz⟩ :=
  fuzzStep_leaf (c := { directive := .instr testInstr, size := tSz }) rfl
    ((fakeLayoutOf tProg).instrSize_pos 0) {} h false (test_effects h _)
end

end KrakenRefinement.Exec.Witness
