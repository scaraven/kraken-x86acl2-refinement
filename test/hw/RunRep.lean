import Lockstep3.Forms
import HwVec.Emit

/-!
Hardware vectors for the string instructions (stage E6, `test/hw/rep/`). Run from the repository
root:

  HW_CASES=test/hw/rep/cases.tsv HW_OUT=v.jsonl timeout 900 lake env lean test/hw/RunRep.lean

One case per line: `name<TAB>instruction (AT&T)<TAB>reg=hex,...<TAB>CZSO<TAB>DF<TAB>regions`.
Every GPR the line does not name is 0, except rsp (lockstep3's `rsp0`). DF is the direction flag
(0/1), which `RunCases.lean` cannot set (lockstep3's start state has `df = false`). `regions` is
`0xADDR+0xLEN,...`: data bytes at `ADDR .. ADDR+LEN-1`, filled with the pattern
`(37 * i + 11) mod 256` (i counted over all regions), all of them in Kraken's `dmem` and in `L`.

A `rep` string instruction is one Kraken step and `count + 1` model steps (EXTEND-ABC §3.1), and
the CPU single-steps it one iteration at a time (`repro/singlestep-probe.out`). The vector's `n`
is therefore `count + 1` for a `rep` form (`count` = rcx at the address size), and the vector
carries `"until_leave": true`: `hw.py mkinput` then writes a negative step count, and the runner
single-steps until rip leaves the instruction, at most `count + 1` times, recording the steps it
took. Only the final states are compared.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Check Lockstep3 Lockstep3.Forms

/-- The model step count of a string instruction at `s`: `count + 1` under `rep`, else 1. -/
def repSteps (s : MachineState) : Instr → Option Nat
  | .regular aw _ (.movs true) | .regular aw _ (.stos true) =>
    let c := (s.data.regs.get (.low .rcx aw)).toNat
    some (c + 1)
  | _ => none

def pat (i : Nat) : UInt8 := ((37 * i + 11) % 256).toUInt8

/-- One case on its laid-out program. -/
def runOne [Host] (cx : HwVec.Ctx) (info : IO.Ref Json) (gv : List (String × Nat))
    (regions : List (Nat × Nat)) (cf zf sf ovf df : Bool) (name : String) : IO Unit := do
  let labels : Labels := inferInstance
  let hintF : Nat → Enc.Hint := fun _ => {}
  let mut rg : Reg64s := {}
  for r in allReg64 do rg := rg.set64 r 0
  rg := rg.set64 .rsp (BitVec.ofNat 64 rsp0)
  for (r, v) in gv do rg := rg.set64 (regOf r) (BitVec.ofNat 64 v)
  let mut dm : DataMem := ∅
  let mut L : List (BitVec 64) := []
  let mut i := 0
  for (a, n) in regions do
    for j in List.range n do
      dm := dm.insert (BitVec.ofNat 64 (a + j)) (pat i)
      L := L ++ [BitVec.ofNat 64 (a + j)]
      i := i + 1
  let status : StatusFlags := { cf, pf := false, af := false, zf, sf, of := ovf }
  let s0 : MachineState :=
    ⟨{ regs := rg, zmms := {}, status, df, dmem := dm },
      Int64.ofNat ((labels.label! "start").toBitVec.toNat)⟩
  let first := (Host.prog.filterMap fun d => match d with | .instr i => some i | _ => none).head?.bind
    (repSteps s0)
  info.set (Json.mkObj ([("suite", toJson "rep"), ("case", toJson name)] ++
    (if first.isSome then [("until_leave", toJson true)] else [])))
  let hook : ∀ [Host], (Nat → Enc.Hint) → List (BitVec 64 × UInt8) → List (BitVec 64) →
      MachineState → Nat → Nat → IO Unit := fun hints cl L s k n =>
    HwVec.hook cx hints cl L s k (match Host.prog[k]? with
      | some (.instr i) => (repSteps s i).getD n
      | _ => n)
  let stop : List Nat := [(labels.label! "end").toBitVec.toNat]
  let opts : Opts := { blockEval := false, onStep := some hook, maxSteps := 1, stopPcs := stop }
  let code : List (BitVec 64 × UInt8) := codeList Enc.enc hintF
  let _ ← runChoice "trivial" (mix 7) fun c => lockstep "rep" hintF code L s0 c opts

def repMain : IO Unit := do
  let some path ← IO.getEnv "HW_CASES" | throw (IO.userError "HW_CASES not set")
  let outF := (← IO.getEnv "HW_OUT").getD "rep.jsonl"
  let out ← IO.FS.Handle.mk outF .write
  let info ← IO.mkRef (Json.mkObj [])
  let cx : HwVec.Ctx := { out, info, step := ← IO.mkRef 0, count := ← IO.mkRef 0 }
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter fun l => l != "" && !l.startsWith "#"
  let hexv (v : String) : Nat :=
    String.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
      (v.drop 2).toString
  for l in lines do
    let (name, text, regs, fl, df, rgs) ← match l.splitOn "\t" with
      | [a, b, c, d, e, f] => pure (a, b, c, d, e, f)
      | _ => throw (IO.userError s!"bad line: {l}")
    let given : List (String × Nat) := (regs.splitOn ",").filterMap fun kv =>
      match kv.splitOn "=" with
      | [k, v] => some (k, hexv v)
      | _ => none
    let regions : List (Nat × Nat) ← (rgs.splitOn ",").filter (· != "") |>.mapM fun r =>
      match r.splitOn "+" with
      | [a, n] => pure (hexv a, hexv n)
      | _ => throw (IO.userError s!"bad region: {r}")
    let d (j : Nat) := (fl.toList.getD j '0') == '1'
    let src := s!"start:\n  {text}\nend:\n  nop\nF:\n  ret\n"
    let prog ← try Kraken.X64.Parser.parse src catch e => IO.eprintln s!"{name}: parse: {e}"; continue
    let hintF : Nat → Enc.Hint := fun _ => {}
    let got : Label → Option Int64 := fun _ => some (Int64.ofNat gotAddr)
    match fixSizes prog codeStart hintF got (prog.toArray.map fun _ => 4) with
    | .error e => IO.eprintln s!"{name}: layout: {e}"
    | .ok sizes =>
      match mkHost prog codeStart sizes got with
      | .error e => IO.eprintln s!"{name}: host: {e}"
      | .ok h => @runOne h cx info given regions (d 0) (d 1) (d 2) (d 3) (df == "1") name
  IO.eprintln s!"vectors: {← cx.count.get}"

#eval repMain
