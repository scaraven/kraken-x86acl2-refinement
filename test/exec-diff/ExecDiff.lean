module

/-
Differential test: Kraken's partial interpreters against the total mirrors of
`KrakenRefinement.Exec.Mirror`.

* `Executable.eval` vs `evalT FUEL` (same arguments), and the runner's own `runKraken` vs `evalT`;
* `evalEffects` vs `evalEffectsT`, through the fuzz runner's real `fuzzConfig.parseSteps` closures
  and through per-instruction effect trees.

Results must be equal: same final `MachineData` and pc, or the same error string. Runs whose
`evalT` result is `outOfFuel` are counted and skipped, split into those shown to diverge (the
block-start states repeat, so the partial `eval` cannot return) and the rest (possibly long runs).
The case name is written to `progress.log` before `eval` is called, so a crash names its case.
Coverage counters record what the agreeing runs exercised. The file throws if any case disagrees.

Run: see `test/exec-diff/README.md`.
-/

meta import all KrakenRunnerX64
meta import KrakenRefinement.Exec.Mirror
meta import KrakenRefinement.Exec.SizeBound
meta import Kraken.X64.Parser
meta import Kraken.Parser

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement.Exec Kraken.Fuzzer

meta section

/-- Progress log (the `#eval` output only appears at the end). -/
def progressPath : System.FilePath := "test/exec-diff/progress.log"

def logp (msg : String) : IO Unit :=
  IO.FS.withFile progressPath .append fun h => h.putStrLn msg

structure Stats where
  cases : Nat := 0
  agree : Nat := 0
  mismatches : Array String := #[]
  skippedFuel : Nat := 0
  skippedCycle : Nat := 0
  ok : Nat := 0
  errUnimpl : Nat := 0
  errGP : Nat := 0
  errLoad : Nat := 0
  errStore : Nat := 0
  errGot : Nat := 0
  withUndef : Nat := 0
  multiBlock : Nat := 0
  untilAtStart : Nat := 0
  untilAfterBoundary : Nat := 0
  labelsNone : Nat := 0
  blocks : Nat := 0
  -- largest `(prog.map fakeSizeBound).sum` over the programs of the `eval` cases
  maxBound : Nat := 0
  -- divergence walks: block transitions where Kraken's handler and the mirror's disagree
  cycleDisagree : Nat := 0
  cycleBlocks : Nat := 0
  -- `evalEffects` comparisons
  effCases : Nat := 0
  effAgree : Nat := 0
  effSome : Nat := 0
  effNone : Nat := 0
  effUndef : Nat := 0
  deriving Inhabited

def Stats.mis (st : Stats) (m : String) : Stats := { st with mismatches := st.mismatches.push m }

def sameRes : Except String MachineState → Except String MachineState → Bool
  | .ok a, .ok b => a.data == b.data && a.pc == b.pc
  | .error m, .error n => m == n
  | _, _ => false

def showRes : Except String MachineState → String
  | .ok a => s!"ok pc={a.pc} rax={a.data.regs.rax}"
  | .error m => s!"error {m}"

def hasSlot (e : Executable) : Bool :=
  e.program.any (fun d => match d.directive with
    | .instr i => i.hasSlot
    | .word _ e => e.hasSlot
    | _ => false)

/-- Coverage only (not compared): follows the blocks `evalT` visits, with `eval`'s resolver, and
reports (blocks entered, an `undefined` was resolved, `until_` stopped the run after >= 1 block). -/
def walk (e : Executable) (until_ : MachineState → Bool) (labels : Labels) :
    Nat → MachineState → Nat → Bool → Nat × Bool × Bool
  | 0, _, n, u => (n, u, false)
  | fuel + 1, s, n, u =>
    if until_ s then (n, u, n > 0) else
    let t := e.straightline s .done labels
    let u := u || ((evalEffectsT (hash s.1.regs) false t).map (·.2) == some true)
    match handleEffectsT (hashResolver s) .ok t with
    | .ok s' => walk e until_ labels fuel s' (n + 1) u
    | .error _ => (n + 1, u, false)

def classify (st : Stats) : Except String MachineState → Stats
  | .ok _ => { st with ok := st.ok + 1 }
  | .error m =>
    if m.startsWith "#GP" then { st with errGP := st.errGP + 1 }
    else if m.startsWith "Load at unmapped" then { st with errLoad := st.errLoad + 1 }
    else if m.startsWith "Store at unmapped" then { st with errStore := st.errStore + 1 }
    else if m.startsWith "No GOT slot" then { st with errGot := st.errGot + 1 }
    else { st with errUnimpl := st.errUnimpl + 1 }

/-- One block of `Executable.eval` computed by Kraken's own handler: `Executable.eval.handleEffects`
(the partial `where` function of `eval`, with `eval`'s resolver for block start `s`) on the block's
effect tree, with stop condition `fun _ => true`, so that at a `.done t` leaf the call
`eval e t (fun _ => true) _` returns `.ok t` at once. Uses no mirror code. -/
def krakenBlock (e : Executable) (labels : Labels) (s : MachineState) :
    Except String MachineState :=
  Executable.eval.handleEffects e s (fun _ => true) (some labels) (e.straightline s .done labels)

/-- Divergence evidence for a run `evalT` did not finish: follows the blocks with Kraken's own block
transition (`krakenBlock`) and reports whether a block-start state repeats (within a window of 16)
before `until_` holds or an error occurs. `eval` is a function of the block-start state, so a
repeat means it never returns. Each transition is also computed with the mirror's handler; a
disagreement is returned as an error (counted as a mismatch). Also returns the number of block
transitions computed. -/
def cycleWalk (e : Executable) (until_ : MachineState → Bool) (labels : Labels) :
    Nat → MachineState → List MachineState → Nat → Except String (Bool × Nat)
  | 0, _, _, n => .ok (false, n)
  | fuel + 1, s, win, n =>
    if until_ s then .ok (false, n) else
    if win.any (fun t => t.pc == s.pc && t.data == s.data) then .ok (true, n) else
    let rK := krakenBlock e labels s
    if !sameRes rK (handleEffectsT (hashResolver s) .ok (e.straightline s .done labels)) then
      .error s!"block at pc={s.pc}: Kraken's handler and handleEffectsT disagree"
    else match rK with
    | .ok s' => cycleWalk e until_ labels fuel s' ((s :: win).take 16) (n + 1)
    | .error _ => .ok (false, n + 1)

/-- A copy of `evalT` whose resolver is chosen by `ρ` from the run-start state `s0` and the block
start; used only for the mutation check (`EXECDIFF_MUTANT`). -/
def evalMut (ρ : MachineState → MachineState → Resolver) (s0 : MachineState) :
    Nat → (e : Executable) → (s : MachineState) → (until_ : MachineState → Bool) →
    (labels : Option Labels) → Except String MachineState
  | 0, _, _, _, _ => .error outOfFuel
  | fuel + 1, e, s, until_, labels =>
  match labels with
  | some labels' =>
    if until_ s then .ok s else
    handleEffectsT (ρ s0 s) (fun s => evalMut ρ s0 fuel e s until_ labels)
      (Executable.straightline e s .done labels')
  | none =>
    if hasSlot e then .error "No GOT slot address mapping supplied" else
    evalMut ρ s0 fuel e s until_ (some (e.labels panicSlots))

/-- `$EXECDIFF_MUTANT`: unset compares `eval` with `evalT` itself; `runstart` with a mutant that
resolves `undefined` from the run-start state; `const` with one that resolves it from hash 0.
A mutant run is expected to report mismatches (and to fail). -/
def mutantMode : IO (Option Bool) := do
  match (← IO.getEnv "EXECDIFF_MUTANT") with
  | some "runstart" => return some true
  | some "const" => return some false
  | some m => throw (.userError s!"unknown EXECDIFF_MUTANT {m}")
  | none => return none

/-- The mutant resolvers: `true` = run start, `false` = hash 0. -/
def mutantResolver (runStart : Bool) : MachineState → MachineState → Resolver :=
  if runStart then fun s0 _ => hashResolver s0
  else fun _ _ => fun _ [t : NondetSupportingType _] => t.from_hash 0

/-- One `eval` vs `evalT` case. -/
def compareEval (FUEL : Nat) (name : String) (e : Executable) (s : MachineState)
    (until_ : MachineState → Bool) (labels : Option Labels) (st : Stats) : IO Stats := do
  let bound := (e.program.map (fakeSizeBound ·.directive)).sum
  let st := { st with maxBound := max st.maxBound bound }
  let rT := match ← mutantMode with
    | none => evalT FUEL e s until_ labels
    | some m => evalMut (mutantResolver m) s FUEL e s until_ labels
  match rT with
  | .error m =>
    if m == outOfFuel then
      let lab := labels.getD (e.labels panicSlots)
      let st := { st with cases := st.cases + 1, skippedFuel := st.skippedFuel + 1 }
      return match cycleWalk e until_ lab FUEL s [] 0 with
        | .ok (b, n) =>
          let st := { st with cycleBlocks := st.cycleBlocks + n }
          if b then { st with skippedCycle := st.skippedCycle + 1 } else st
        | .error m => { st.mis s!"{name}: {m}" with cycleDisagree := st.cycleDisagree + 1 }
    else finish st rT
  | _ => finish st rT
where
  finish (st : Stats) (rT : Except String MachineState) : IO Stats := do
    logp s!"eval {name}"
    let rE := e.eval s until_ labels
    let st := { st with cases := st.cases + 1 }
    if !sameRes rE rT then
      return st.mis s!"{name}: eval {showRes rE} / evalT {showRes rT}"
    else
      let st := classify { st with agree := st.agree + 1 } rT
      let st := if labels.isNone then { st with labelsNone := st.labelsNone + 1 } else st
      let lab? : Option Labels := match labels with
        | some l => some l
        | none => if hasSlot e then none else some (e.labels panicSlots)
      match lab? with
      | none => return st
      | some l =>
        let (n, u, untilLate) := walk e until_ l FUEL s 0 false
        let st := { st with blocks := st.blocks + n }
        let st := if u then { st with withUndef := st.withUndef + 1 } else st
        let st := if n ≥ 2 then { st with multiBlock := st.multiBlock + 1 } else st
        let st := if untilLate then { st with untilAfterBoundary := st.untilAfterBoundary + 1 }
          else st
        return if until_ s then { st with untilAtStart := st.untilAtStart + 1 } else st

/-- One `evalEffects` vs `evalEffectsT` comparison. -/
def compareEff (name : String) (h : UInt64) (es : Effects) (st : Stats) : Stats :=
  let a := evalEffects h false es
  let b := evalEffectsT h false es
  let st := { st with effCases := st.effCases + 1 }
  if a != b then
    st.mis s!"{name}: evalEffects differs (h={h})"
  else
    let st := { st with effAgree := st.effAgree + 1 }
    match b with
    | some (_, u) =>
      let st := { st with effSome := st.effSome + 1 }
      if u then { st with effUndef := st.effUndef + 1 } else st
    | none => { st with effNone := st.effNone + 1 }

/-- `fuzzConfig.parseSteps` with `evalEffectsT` in place of `evalEffects` (copied from
`KrakenRunnerX64.lean`; only that name differs). -/
def parseStepsT (asmCode : String) : OptionT IO (List (Kraken.Addressable
    (MachineData → Std.Rco Int64 → UInt64 → Option (MachineData × Bool)))) := do
  let .ok prog ← (Kraken.X64.Parser.parse asmCode).toBaseIO | failure
  let exe := prog.fakeLayout
  if exe.program.any (fun d => match d.directive with
    | .instr i => i.hasSlot
    | .word _ e => e.hasSlot
    | _ => false) then failure
  let := exe.labels (fun name => panic! s!"unresolved GOT slot: {name}")
  return exe.withAddresses.map fun d : Kraken.Addressable Directive =>
    { d with directive := fun s p h => evalEffectsT h false (d.directive.interp s p
      (fun s => .done ⟨s, p.upper⟩) (fun _ _ => .unimplemented "jump")) }

/-- The runner's step closures (original and mirrored) on the same states: the original drives the
state, both are called with hashes 0, -1 and `hash d`. -/
def compareSteps (name : String) (asm : String) (st : Stats) : IO Stats := do
  let some orig ← (fuzzConfig.parseSteps asm).run | return st
  let some mirr ← (parseStepsT asm).run
    | return st.mis s!"{name}: parseSteps succeeded but parseStepsT failed"
  if orig.length != mirr.length then
    return st.mis s!"{name}: step counts differ"
  let mut st := st
  let mut d := initData
  for (o, m) in orig.zip mirr do
    let p : Std.Rco Int64 := ⟨o.addr, o.addr + .ofNat o.size⟩
    for h in [0, (-1 : UInt64), hash d.regs] do
      st := { st with effCases := st.effCases + 1 }
      let a := o.directive d p h
      let b := m.directive d p h
      if a != b then
        st := st.mis s!"{name}: step at {o.addr} differs"
      else
        st := { st with effAgree := st.effAgree + 1 }
        match b with
        | some (_, u) =>
          st := { st with effSome := st.effSome + 1 }
          if u then st := { st with effUndef := st.effUndef + 1 }
        | none => st := { st with effNone := st.effNone + 1 }
    match o.directive d p 0 with
    | some (d', _) => d := d'
    | none => pure ()
  return st

/-! ## Corpus 1: Kraken's hardware-test assembly files (`Kraken/X64/Test/asm`) -/

def asmFiles : IO (Array System.FilePath) := do
  let root : System.FilePath := ".lake/packages/Kraken/Kraken/X64/Test/asm"
  let fs ← root.walkDir
  return (fs.filter (·.extension == some "S")).qsort (·.toString < ·.toString)

def corpusAsm (st : Stats) : IO (Stats × Nat) := do
  let mut st := st
  let mut n := 0
  for f in ← asmFiles do
    let asm ← IO.FS.readFile f
    n := n + 1
    let name := f.fileName.getD f.toString
    logp s!"asm {name}"
    -- the runner's own entry point vs the mirror
    let src := _start ++ ":" ++ asm ++ "\n" ++ _end ++ ":"
    let some prog ← (try pure (some (← Kraken.X64.Parser.parse src)) catch _ => pure none)
      | st := st.mis s!"{name}: does not parse"
    let exe := prog.fakeLayout
    if hasSlot exe then continue
    let labels := exe.labels panicSlots
    let s0 : MachineState := ⟨initData, labels.label _start⟩
    let rRun ← runKraken asm
    let rT := evalT 20000 exe s0 (finishCriterion labels) (some labels)
    st := { st with cases := st.cases + 1 }
    if sameRes rRun rT then st := { st with agree := st.agree + 1 }
    else st := st.mis s!"{name}: runKraken {showRes rRun} / evalT {showRes rT}"
    st ← compareEval 20000 (name ++ " (some labels)") exe s0 (finishCriterion labels) (some labels) st
    st ← compareEval 20000 (name ++ " (no labels)") exe s0 (finishCriterion labels) none st
    -- a stop condition that can fire at an intermediate block boundary
    st ← compareEval 20000 (name ++ " (rax%3)") exe s0
      (fun s => finishCriterion labels s || s.data.regs.rax % 3 == 1) (some labels) st
    st ← compareSteps name asm st
  return (st, n)

def parseLine (line : String) : IO (Option Program) :=
  try pure (some (← Kraken.X64.Parser.parse (line ++ "\n"))) catch _ => pure none

/-! ## Corpus 2: hand-written cases (GOT slots, faults, `until_` inside a block) -/

@[instance_reducible] def gotLabels : Labels :=
  { label := fun _ => 0x7000
    gotSlot := fun name => if name == "f" then 0x1000 else 0x1018 }

def gotAddress (name : Label := "f") : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.gotSlot name) .after_current_instruction }

def gotState : MachineData :=
  { dmem := Mem.storeInt (Mem.storeInt (Mem.storeInt ((List.replicate 64 0).At 0x1000) 0x1000 8 0x5000)
      0x1018 8 0x6000) 0x1020 8 0x9000
    regs := { rax := 0x8000, rsp := 0x1020 } }

def corpusHand (st : Stats) : IO Stats := do
  let mut st := st
  let one (op : Operation .W64) : Executable := Program.fakeLayout [.instr (.regular .W64 .W64 op)]
  -- the GOT tests of `Kraken/X64/SemanticsTests.lean` (eval with explicit labels)
  for op in [Operation.mov (.reg .rax) (.mem (gotAddress)), .mov (.reg .rax) (.mem (gotAddress "g")),
      .lea .rax (gotAddress), .jmp (.mem (gotAddress)), .jmp (.reg .rax),
      .jmp (.mem { base := some (.reg .rsp), idx := none }), .call (.mem (gotAddress)),
      .call (.reg .rax), .call (.reg .rsp)] do
    let e := one op
    st ← compareEval 20000 "got" e ⟨gotState, e.addrOf 0⟩ (fun s => s.pc != e.addrOf 0) (some gotLabels) st
    -- without labels: `eval` must refuse GOT references
    st ← compareEval 20000 "got/none" e ⟨gotState, e.addrOf 0⟩ (fun s => s.pc != e.addrOf 0) none st
  -- data directives reached (unimplemented), a misaligned SSE store (#GP), unmapped load/store
  let mut progs : List Program := [[.byteArray ⟨#[0x90]⟩], [.word 8 (.label "x")]]
  for txt in ["movaps %xmm0, 1(%rsp)", "movq 0x10, %rax", "movq %rax, 0x10",
      -- `until_` (rax = 5) holds after the 1st instruction, inside the block: eval runs past it
      "movq $5, %rax\nmovq $7, %rax\njmp L\nL:\nmovq $5, %rax\nmovq $9, %rbx"] do
    match ← parseLine txt with
    | some p => progs := progs ++ [p]
    | none => st := st.mis s!"hand: does not parse: {txt}"
  for p in progs do
    let e := p.fakeLayout
    st ← compareEval 20000 "hand" e ⟨initData, e.addrOf 0⟩ (fun s => s.data.regs.rax == 5) (some (e.labels panicSlots)) st
    st ← compareEval 20000 "hand/none" e ⟨initData, e.addrOf 0⟩ (fun s => s.data.regs.rax == 5) none st
  -- `eval` resolves `undefined` from the registers at the START of the current block. These cases
  -- make that observable: AF of `andq`/`testq` is `undefined` and the final flags are compared.
  -- (a) a second block (entered by a jump) after a register change; (b) a register change before
  -- the `undefined` inside one block. Several constants, since each resolver bit is a coin flip.
  for k in List.range 12 do
    let c := 1000 + 7919 * k
    for txt in [s!"movq ${c}, %rbx\njmp L\nL:\nandq %rbx, %rcx\njmp E\nE:",
        s!"movq ${c}, %rbx\ntestq %rax, %rax\njmp E\nE:"] do
      match ← parseLine txt with
      | none => st := st.mis s!"hand: does not parse: {txt}"
      | some p =>
        let e := p.fakeLayout
        let labels := e.labels panicSlots
        let fin : MachineState → Bool := fun s => s.pc == labels.label "E"
        st ← compareEval 20000 s!"hand/undef {k}" e ⟨initData, e.addrOf 0⟩ fin (some labels) st
  return st

/-! ## Corpus 3: random programs with labels, branches, data and random instructions -/

def runGen {α : Type} (g : GenM α) : StateT StdGen IO (Option α) := do
  let (r, gen') := g.run.run (← get)
  set gen'
  return r

def ccs : Array CondCode := #[.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

def genProg (len : Nat) : StateT StdGen IO Program := do
  let nl := 4
  let mut prog : Program := [.label _start]
  for _ in [0:len] do
    let k ← runGen (nextNat 100)
    let l ← runGen (nextNat nl)
    match k, l with
    | some k, some l =>
      let lab := s!"L{l}"
      if k < 40 then
        if let some txt ← runGen fuzzConfig.genInstr then
          if let some p ← parseLine txt then prog := prog ++ p
      else if k < 65 then prog := prog ++ [.label lab]
      else if k < 78 then
        let c ← runGen (pick ccs)
        prog := prog ++ [.instr (.regular .W64 .W64 (.jcc (c.getD .z) lab))]
      else if k < 83 then
        if let some p ← parseLine s!"jmp {lab}" then prog := prog ++ p
      else if k < 86 then
        if let some p ← parseLine s!"call {lab}" then prog := prog ++ p
      else if k < 88 then
        if let some p ← parseLine "ret" then prog := prog ++ p
      else if k < 90 then prog := prog ++ [.byteArray ⟨#[0x90]⟩]
      else if k < 91 then prog := prog ++ [.word 4 (.label lab)]
      else if k < 93 then prog := prog ++ [.byteArray ⟨#[]⟩]
      else if k < 97 then
        -- `undefined`-producing forms (flags of mul/imul/shifts/bt)
        let some i ← runGen (pick #["mulq %rbx", "imulq %rcx", "shlq $3, %rax", "btq $5, %rdx",
          "shrdq $65, %rbx, %rax", "andq %rbx, %rcx"]) | pure ()
        if let some p ← parseLine i then prog := prog ++ p
      else if let some p ← parseLine "decq %rcx" then prog := prog ++ p
    | _, _ => pure ()
  return prog ++ [.label _end]

def genData : StateT StdGen IO MachineData := do
  let r (n : Nat) : StateT StdGen IO UInt64 := do
    let v ← runGen (nextNat n)
    return .ofNat (v.getD 0)
  let vs ← [2^64, 2^64, 16, 2^64, 2^64, 256, 2^64, 2^64, 2^64, 2^64, 2^64, 2^64, 2^64].mapM r
  let regs : Reg64s := { rsi := stackLocation - 400, rdi := stackLocation - 200, rsp := stackLocation }
  let regs := { regs with rax := vs[0]!, rbx := vs[1]!, rcx := vs[2]!, rdx := vs[3]!, rbp := vs[4]! }
  let regs := { regs with r8 := vs[5]!, r9 := vs[6]!, r10 := vs[7]!, r11 := vs[8]!, r12 := vs[9]! }
  let regs := { regs with r13 := vs[10]!, r14 := vs[11]!, r15 := vs[12]! }
  let st ← runGen (nextNat 64)
  let status : StatusFlags := NondetSupportingType.from_hash (UInt64.ofNat (st.getD 0))
  return { initData with regs, status }

def corpusRandom (n : Nat) (st : Stats) : StateT StdGen IO Stats := do
  let mut st := st
  for i in [0:n] do
    logp s!"random {i}"
    let len := 3 + (← runGen (nextNat 14)).getD 0
    let prog ← genProg len
    let e := prog.fakeLayout
    let d ← genData
    let labels := e.labels panicSlots
    let s0 : MachineState := ⟨d, labels.label _start⟩
    let fin : MachineState → Bool := fun s => s.pc == labels.label _end
    let un : MachineState → Bool := if i % 3 == 0 then fun s => fin s || s.data.regs.rax % 4 == 1
      else fin
    st ← compareEval 2000 s!"random {i}" e s0 un (if i % 2 == 0 then some labels else none) st
    -- the effect trees of each instruction, with `evalEffects` as the runner calls it
    for c in e.withAddresses do
      if let .instr _ := c.directive then
        let p : Std.Rco Int64 := ⟨c.addr, c.addr + .ofNat c.size⟩
        let es := Directive.interp c.directive d p (fun s => .done ⟨s, p.upper⟩) (fun _ _ => .unimplemented "jump")
        for h in [0, (-1 : UInt64), hash d.regs] do
          st := compareEff s!"random {i} eff" h es st
  return st

/-! ## Corpus 4: leanXMSS x86-64 functions (leanVM PR #990, `signatures-x86_64.s`) -/

/-- The leanXMSS assembly: `$XMSS_ASM` (it is not in the repository; unset, corpus 4 is skipped). -/
def xmssPath : IO (Option System.FilePath) := do
  return (← IO.getEnv "XMSS_ASM").map System.FilePath.mk

/-- Splits the file into functions (a global label up to its `.Lfunc_end`) and parses the ones
Kraken's parser accepts, concatenated into one program. -/
def xmssProgram : IO (Program × Array String × Array String) := do
  let some path ← xmssPath | throw (.userError "XMSS_ASM not set")
  let src ← IO.FS.readFile path
  let mut fns : Array (String × Array String) := #[]
  let mut cur : Option (String × Array String) := none
  for l in src.splitOn "\n" do
    if !l.startsWith "." && !l.startsWith "\t" && !l.startsWith " " && l.endsWith ":" then
      cur := some ((l.dropEnd 1).toString, #[l])
    else if l.startsWith ".Lfunc_end" then
      if let some c := cur then fns := fns.push c
      cur := none
    else if let some (n, ls) := cur then cur := some (n, ls.push l)
  let mut prog : Program := []
  let mut okFns := #[]
  let mut badFns := #[]
  for (n, ls) in fns do
    try
      let p ← Kraken.X64.Parser.parse (Kraken.Parser.stripDirectives ("\n".intercalate ls.toList))
      prog := prog ++ p
      okFns := okFns.push n
    catch _ => badFns := badFns.push n
  return (prog, okFns, badFns)

def regionAt (base : UInt64) (n : Nat) (seed : Nat) : List (BitVec 64 × UInt8) :=
  (List.range n).map fun i => ((base + .ofNat i).toBitVec, .ofNat ((i * 7919 + seed * 104729) % 251))

def corpusXmss (st : Stats) : IO (Stats × Array String × Array String) := do
  let (prog, okFns, badFns) ← xmssProgram
  let e := prog.fakeLayout
  let base := e.labels panicSlots
  let gotBase : UInt64 := 0x600000
  let labels : Labels :=
    { label := base.label
      gotSlot := fun n => if n == "memcpy" then .ofNat gotBase.toNat
        else if n == "memset" then .ofNat (gotBase.toNat + 8) else .ofNat (gotBase.toNat + 16) }
  let sentinel : UInt64 := 0x5eed0000
  let stackTop : UInt64 := 0x7ff000
  let bufs : List UInt64 := [0x100000, 0x200000, 0x300000, 0x400000]
  let mut st := st
  for f in okFns do
    logp s!"xmss {f}"
    for (seed, rdx) in [(1, 64), (2, 136), (3, 0), (4, 7)] do
      let mem : Mem 64 := Std.ExtHashMap.ofList <|
        regionAt (stackTop - 0x4000) 0x4000 seed ++ bufs.flatMap (fun b => regionAt b 0x2000 seed) ++
        ((Int.toBytes 8 (sentinel.toNat : Int)).mapIdx fun i b => ((stackTop - 8 + .ofNat i).toBitVec, b)) ++
        ((Int.toBytes 8 (base.label "memcpy").toInt).mapIdx fun i b => ((gotBase + .ofNat i).toBitVec, b)) ++
        ((Int.toBytes 8 (base.label "memset").toInt).mapIdx fun i b => ((gotBase + 8 + .ofNat i).toBitVec, b))
      let regs : Reg64s := { rdi := 0x100000, rsi := 0x200000, rdx := .ofNat rdx, rcx := 0x300000 }
      let regs := { regs with r8 := 0x400000, r9 := 3, rsp := stackTop - 8 }
      let s0 : MachineState := ⟨{ regs, dmem := mem }, base.label f⟩
      st ← compareEval 5000 s!"xmss {f} seed {seed}" e s0 (fun s => s.pc == .ofNat sentinel.toNat) (some labels) st
    st ← compareEval 5000 s!"xmss {f} none" e ⟨initData, base.label f⟩ (fun _ => false) none st
  return (st, okFns, badFns)

def report (st : Stats) : String :=
  s!"eval-vs-evalT cases: {st.cases}, agree: {st.agree}, skipped (outOfFuel): {st.skippedFuel}, of which shown divergent (block-start state repeats): {st.skippedCycle}\n" ++
  s!"  results: ok {st.ok}, unimplemented {st.errUnimpl}, #GP {st.errGP}, unmapped load {st.errLoad}, unmapped store {st.errStore}, GOT refusal {st.errGot}\n" ++
  s!"  coverage: runs resolving >= 1 undefined {st.withUndef}, runs with >= 2 blocks {st.multiBlock}, blocks in total {st.blocks}\n" ++
  s!"            until_ true at start {st.untilAtStart}, until_ stopped the run after >= 1 block {st.untilAfterBoundary}, labels = none {st.labelsNone}\n" ++
  s!"evalEffects-vs-evalEffectsT cases: {st.effCases}, agree: {st.effAgree}; some {st.effSome} (undefined seen {st.effUndef}), none {st.effNone}\n" ++
  s!"divergence walks: block transitions by Kraken's handler {st.cycleBlocks}, disagreeing with the mirror {st.cycleDisagree}\n" ++
  s!"max (prog.map fakeSizeBound).sum over the eval cases: {st.maxBound} (fakeHost needs < 65536)\n" ++
  s!"mismatches: {st.mismatches.size}"

/-- `$EXECDIFF_CORPORA` selects corpora by digit (default `1234`, all of them). -/
def runDiff : IO Unit := do
  IO.FS.writeFile progressPath ""
  let sel := (← IO.getEnv "EXECDIFF_CORPORA").getD "1234"
  let t0 ← IO.monoMsNow
  let mut st : Stats := {}
  if sel.contains '1' then
    let (st', nFiles) ← corpusAsm st
    st := st'
    IO.println s!"[corpus 1] {nFiles} asm files\n{report st}"
    logp s!"[corpus 1] {(← IO.monoMsNow) - t0} ms\n{report st}"
  if sel.contains '2' then
    st ← corpusHand st
    IO.println s!"[+ corpus 2]\n{report st}"
  if sel.contains '3' then
    let (st', _) ← (corpusRandom 2000 st).run (mkStdGen 20261207)
    st := st'
    IO.println s!"[+ corpus 3]\n{report st}"
    logp s!"[+ corpus 3] {(← IO.monoMsNow) - t0} ms\n{report st}"
  if sel.contains '4' then
    match ← xmssPath with
    | some path =>
      unless ← path.pathExists do throw (.userError s!"XMSS_ASM: {path} not found")
      let (st', okFns, badFns) ← corpusXmss st
      st := st'
      IO.println s!"[+ corpus 4] parsed functions {okFns.size}: {okFns}; not parsed: {badFns}"
    | none => IO.println "[corpus 4] SKIPPED: XMSS_ASM not set"
  IO.println s!"[all]\n{report st}"
  IO.println s!"time {(← IO.monoMsNow) - t0} ms"
  for m in st.mismatches.toList.take 20 do IO.println s!"MISMATCH {m}"
  if st.maxBound ≥ 2 ^ 16 then
    throw (.userError s!"a program exceeds the fakeHost size bound: {st.maxBound}")
  if st.mismatches.size > 0 then throw (.userError "differential test failed")

end

#eval runDiff
