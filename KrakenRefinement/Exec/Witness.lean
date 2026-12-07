import KrakenRefinement.Exec.Determinism

/-!
# Non-vacuity of the `eval` ↔ `step1` link

A four-instruction program under a concrete `Host` (start 0x401000, every instruction 4 bytes):

```
main: leaq 41, %rax        # 0x401000
      jne end              # 0x401004, taken: ZF is clear
      incq %rax            # 0x401008, skipped
end:                       # 0x40100c
```

`w_eval`: the mirror `evalT` with `until_ := (pc = 0x40100c)` returns `.ok s1` (rax = 41 at
`end`), computed by `simp`/`rfl` (no `native_decide`). `w_steps` instantiates `evalT_ok_host`: `s1`
is reached from `s0` by `step1` outcomes. The run crosses a label, a taken jump (a block boundary,
where `until_` is tested) and leaves `incq` unexecuted.

`d_error` / `d_fails`: a program whose first directive is a data byte; `evalT` returns the
`unimplemented` error, and `evalT_error_host` gives a reachable state where `step1` is `False`.

`u_step`: the fuzz runner's step on `leaq 41, %rax` (index 1 of `wProg`) meets no `undefined`, so
`fuzzStep_unique` gives `step1 Host.exe s0 Q ↔ Q ⟨rax = 41, 0x401004⟩`.
-/

namespace KrakenRefinement.Exec.Witness

/-- `main: leaq 41, %rax; jne end; incq %rax; end:` -/
def wProg : Program :=
  [.label "main",
   .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))),
   .instr (.regular .W64 .W64 (.jcc .nz "end")),
   .instr (.regular .W64 .W64 (.inc (.reg (.low .rax .W64)))),
   .label "end"]

/-- Every instruction is 4 bytes; the program starts at 0x401000. -/
@[instance_reducible] def wLayout : Layout where
  start := 0x401000
  instrSize _ := 4
  instrSize_pos _ := by decide

/-- The laid-out program, as a literal. -/
def wExe : Executable where
  startAddr := 0x401000
  program :=
    [{ directive := .label "main", size := 0 },
     { directive := .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))),
       size := 4 },
     { directive := .instr (.regular .W64 .W64 (.jcc .nz "end")), size := 4 },
     { directive := .instr (.regular .W64 .W64 (.inc (.reg (.low .rax .W64)))), size := 4 },
     { directive := .label "end", size := 0 }]

theorem w_apply : wLayout.apply wProg = wExe := rfl

/-- The program's `Host`, with the GOT-slot function `Executable.eval` installs. -/
@[instance_reducible] def wHost : Host where
  prog := wProg
  layout := wLayout
  gotSlot := panicSlots
  addr_determines_offset := addrDeterminesOffset_of_lt _ (by rw [w_apply]; decide)

/-- The labels `eval` and `step1` use for this program. -/
@[instance_reducible] def wLabels : Labels := wExe.labels panicSlots

/-- Start: all-zero state at `main`. -/
def s0 : MachineState := ⟨{}, 0x401000⟩

/-- Result: rax = 41, at `end`. -/
def s1 : MachineState := ⟨({} : MachineData).setReg (.low .rax .W64) 41, 0x40100c⟩

theorem w_from : wExe.directivesFromAddress 0x401000 = wExe.program := by
  simp only [wExe, Kraken.Executable.directivesFromAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  simp (config := {decide := true}) only [List.dropWhile_cons, List.map_cons, List.map_nil,
    ↓reduceIte]

theorem w_end : wLabels.label "end" = 0x40100c := by
  unfold wLabels Executable.labels
  simp (config := {decide := true}) only [wExe, Kraken.Executable.withAddresses.eq_1,
    Kraken.Executable.withAddresses.eq_2]

/-- The mirror of `eval` runs the program to `end` with rax = 41. -/
theorem w_eval : evalT 2 wExe s0 (fun s => s.pc == 0x40100c) (some wLabels) = .ok s1 := by
  rw [evalT]
  simp only [Executable.straightline, s0, w_from]
  simp only [wExe, Directives.interp, Directive.interp, Instr.interp, Operation.interp]
  simp (config := {decide := true}) only [MachineData.setReg, ↓reduceIte, handleEffectsT, w_end]
  rw [evalT]
  simp (config := {decide := true}) only [↓reduceIte, s1]
  rfl

section
attribute [local instance] wHost

/-- `evalT_ok_host`, instantiated: the result is reached by `step1` outcomes and is at `end`. -/
theorem w_steps : Steps (Step1Leaf Host.exe inferInstance) s0 s1 ∧ s1.pc = 0x40100c :=
  ⟨(evalT_ok_host (until_ := fun s => s.pc == 0x40100c) (fuel := 2) w_eval).1, rfl⟩

end

/-! ## The error path -/

/-- A program whose first directive is the data byte `0x90`. -/
def dExe : Executable where
  startAddr := 0x401000
  program := [{ directive := .byteArray ⟨#[0x90]⟩, size := 1 }]

@[instance_reducible] def dLayout : Layout where
  start := 0x401000
  instrSize _ := 1
  instrSize_pos _ := by decide

@[instance_reducible] def dHost : Host where
  prog := [.byteArray ⟨#[0x90]⟩]
  layout := dLayout
  gotSlot := panicSlots
  addr_determines_offset := addrDeterminesOffset_of_lt _ (by decide)

theorem d_apply : dLayout.apply [.byteArray ⟨#[0x90]⟩] = dExe := rfl

/-- `eval` stops with Kraken's `unimplemented` message on the data byte. -/
theorem d_error : ∃ msg, evalT 1 dExe s0 (fun _ => false) (some (dExe.labels panicSlots)) = .error msg ∧
    msg ≠ outOfFuel := by
  refine ⟨"Unimplemented: execution reached data block at 4198400", ?_, ?_⟩
  · rw [evalT]
    simp only [Executable.straightline, s0, dExe, Kraken.Executable.directivesFromAddress,
      Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
    simp (config := {decide := true}) only [List.dropWhile_cons, List.map_cons, List.map_nil,
      ↓reduceIte, Directives.interp, Directive.interp, handleEffectsT]
    rfl
  · decide

section
attribute [local instance] dHost

/-- `evalT_error_host`, instantiated: a reachable state where `step1` is `False`. -/
theorem d_fails : ∃ t, Steps (Step1Leaf Host.exe inferInstance) s0 t ∧ ∀ Q, ¬ step1 Host.exe t Q := by
  obtain ⟨msg, h, hne⟩ := d_error
  exact evalT_error_host (fuel := 1) (until_ := fun _ => false) h hne

end

/-! ## A fuzz step without `undefined` -/

section
attribute [local instance] wHost

/-- The runner's step on `leaq 41, %rax` returns rax = 41 and reports no `undefined`. -/
theorem u_eval (h : UInt64) : evalEffectsT h false
    (Directive.interp (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))))
      ({} : MachineData) ⟨0x401000, 0x401000 + .ofNat 4⟩
      (fun s => .done ⟨s, (⟨(0x401000 : Int64), 0x401000 + .ofNat 4⟩ : Std.Rco Int64).upper⟩)
      (fun _ _ => .unimplemented "jump")) =
    some (({} : MachineData).setReg (.low .rax .W64) 41, false) := by
  simp only [Directive.interp, Instr.interp, Operation.interp]
  simp only [evalEffectsT, Option.some.injEq, Prod.mk.injEq, and_true]
  congr 1

/-- `fuzzStep_unique`, instantiated: `step1` from `s0` holds for `Q` exactly when `Q` holds at the
state the runner computed. -/
theorem u_step (Q : MachineState → Prop) :
    step1 Host.exe s0 Q ↔ Q ⟨({} : MachineData).setReg (.low .rax .W64) 41, 0x401000 + .ofNat 4⟩ := by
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

end KrakenRefinement.Exec.Witness
