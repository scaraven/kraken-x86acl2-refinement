import Lockstep3.Forms
import HwVec.Emit

/-!
Stage T4 (round 3): `RunCases.lean` with extra mapped data regions, for the bit-string `btc [m], r`
cases whose operand lies far from lockstep3's heap and stack. Run from the repository root:

  HW_CASES=test/hw/t4/cases.tsv HW_OUT=v.jsonl timeout 3600 lake env lean test/hw/t4/RunT4.lean

The case format is `RunCases.lean`'s. In the fifth column, besides `0xADDR=0xVALUE` memory writes,
an entry `map=0xADDR+0xLEN` maps LEN more bytes at ADDR: they become part of the start state's data
memory (filled with the byte `(a * 29 + 7) % 256` at address `a`, unless a memory write names
them) and of the region list `L` that the model, Kraken and the CPU runner see. An instruction
text starting with `{a32} ` is given address size 32, as in `RunCases.lean`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Check Lockstep3 Lockstep3.Forms

/-- `Forms.runWith` with the regions `extra` (address, length) added to the start state. -/
def runWithX [Host] (key : String) (hintF : Nat → Enc.Hint) (needs : Needs) (seed : UInt64)
    (choices : List String) (opts : Opts) (extra : List (Nat × Nat)) : IO (Array Json) := do
  let enc := encodableB Enc.enc hintF
  let code : List (BitVec 64 × UInt8) := codeList Enc.enc hintF
  let labels : Labels := inferInstance
  let lbl (l : String) : Nat := (labels.label! l).toBitVec.toNat
  let ((s0, L), _) := (startState needs lbl).run (mix (seed + 77))
  let mut dm := s0.data.dmem
  let mut L := L
  for (a0, n) in extra do
    for j in List.range n do
      let a := a0 + j
      let k := BitVec.ofNat 64 a
      if dm[k]?.isNone then dm := dm.insert k (UInt8.ofNat ((a * 29 + 7) % 256))
      L := L ++ [k]
  let s0 : MachineState := ⟨{ s0.data with dmem := dm }, s0.pc⟩
  let keys := Host.prog.filterMap fun d => match d with | .instr i => some (formKey i) | _ => none
  let mismatched := (keys.filter fun k => k != key && k != "nop a64 w64 " && k != "ret a64 w64 ").eraseDups
  let mut out : Array Json := #[]
  for ch in choices do
    let t0 ← IO.monoMsNow
    let j ← runChoice ch (mix seed) fun c =>
      lockstep key hintF code L s0 c { opts with stopPcs := [lbl "end"] }
    let t1 ← IO.monoMsNow
    out := out.push (Json.mkObj [("form", key), ("seed", toString seed), ("choice", ch), ("encodable", enc),
      ("other_forms", toJson mismatched), ("ms", t1 - t0), ("result", j)])
  return out

def casesMain : IO Unit := do
  let some path ← IO.getEnv "HW_CASES" | throw (IO.userError "HW_CASES not set")
  let outF := (← IO.getEnv "HW_OUT").getD "cases.jsonl"
  let out ← IO.FS.Handle.mk outF .write
  let info ← IO.mkRef (Json.mkObj [])
  let cx : HwVec.Ctx := { out, info, step := ← IO.mkRef 0, count := ← IO.mkRef 0 }
  let opts : Opts := { blockEval := false, onStep := some (HwVec.hook cx) }
  -- `HW_HINT` (optional): `swap`, `noAcc` or `immLong` selects that encoder hint for every case.
  let hint0 : Enc.Hint ← match (← IO.getEnv "HW_HINT").getD "" with
    | "" => pure {} | "swap" => pure { swap := true } | "noAcc" => pure { noAcc := true }
    | "immLong" => pure { imm := Enc.Choice.long }
    | v => throw (IO.userError s!"HW_HINT={v}: expected unset, swap, noAcc or immLong")
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter fun l => l != "" && !l.startsWith "#"
  for (l, i) in lines.zip (List.range lines.length) do
    let (name, text, regs, fl, mem) ← match l.splitOn "\t" with
      | [name, text, regs, fl] => pure (name, text, regs, fl, "")
      | [name, text, regs, fl, mem] => pure (name, text, regs, fl, mem)
      | _ => throw (IO.userError s!"bad line: {l}")
    let hexv (v : String) : Nat :=
      String.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0 (v.drop 2).toString
    let given : List (String × Nat) := (regs.splitOn ",").filterMap fun kv =>
      match kv.splitOn "=" with
      | [k, v] => some (k, hexv v)
      | _ => none
    let isGot := mem == "got"
    let ents := ((if isGot then "" else mem).splitOn ",").filter (· != "")
    let hintE : Enc.Hint := { hint0 with swap := hint0.swap || ents.contains "hint=swap",
                                         noAcc := hint0.noAcc || ents.contains "hint=noacc" }
    let maps : List (Nat × Nat) := (ents.filter (·.startsWith "map=")).filterMap fun e =>
      match ((e.drop 4).toString.splitOn "+") with
      | [a, n] => some (hexv a, hexv n)
      | _ => none
    let memVals : List (Nat × List UInt8) ←
        (ents.filter fun e => !e.startsWith "hint=" && !e.startsWith "map=") |>.mapM fun kv =>
      match kv.splitOn "=" with
      | [a, v] => pure (hexv a, le ((v.length - 2) / 2) (hexv v))
      | _ => throw (IO.userError s!"bad memory entry: {kv}")
    let rv := r64s.map fun r => (r, (given.lookup r).getD 0)
    let d (j : Nat) := (fl.toList.getD j '0') == '1'
    let needs : Needs := { regVals := rv, memVals, flags := some (d 0, d 1, d 2, d 3), got := isGot }
    info.set (Json.mkObj [("suite", toJson "repro"), ("case", toJson name)])
    -- stage S7: a leading `{a32} ` sets the address size of the instruction to 32 (`67`), for the
    -- base-less operands without an index register, which the AT&T text cannot mark otherwise
    let a32 := text.startsWith "{a32} "
    let text := if a32 then (text.drop 6).toString else text
    let src := s!"start:\n  {text}\nend:\n  nop\nF:\n  ret\n"
    let prog ← try Kraken.X64.Parser.parse src catch e => IO.eprintln s!"{name}: parse: {e}"; continue
    let prog := if a32 then prog.map (fun
      | .instr (.regular _ w op) => .instr (.regular .W32 w op)
      | d => d) else prog
    let hintF : Nat → Enc.Hint := fun _ => hintE
    let got : Label → Option Int64 := fun _ => some (Int64.ofNat gotAddr)
    match fixSizes prog codeStart hintF got (prog.toArray.map fun _ => 4) with
    | .error e => IO.eprintln s!"{name}: layout: {e}"
    | .ok sizes =>
      match mkHost prog codeStart sizes got with
      | .error e => IO.eprintln s!"{name}: host: {e}"
      | .ok h => let _ ← @runWithX h "repro" hintF needs (mix (i.toUInt64 + 7)) ["trivial"] opts maps
  IO.eprintln s!"vectors: {← cx.count.get}"

#eval casesMain
