import Lockstep3.Forms
import HwVec.Emit

/-!
Hardware vectors for listed one-instruction cases (reproducers of non-agree vectors). Run from
the repository root:

  HW_CASES=cases.tsv HW_OUT=v.jsonl timeout 900 lake env lean test/hw/RunCases.lean

One case per line: `name<TAB>instruction (AT&T)<TAB>reg=hex,...<TAB>CZSO[<TAB>addr=hex,...]`
(start CF, ZF, SF, OF as four 0/1 digits). Every GPR other than rsp that the line does not name is
0; rsp, the stack and heap are lockstep3's (`Forms.startState`); PF and AF are drawn by
`startState`'s generator. The optional fifth column writes memory after the random stack and heap
(`Needs.memVals`): `0xADDR=0xVALUE` stores VALUE little-endian in as many bytes as it has pairs of
hex digits (`0x7ffe00001010=0x0000000000500000` writes 8 bytes).
One case per line: `name<TAB>instruction (AT&T)<TAB>reg=hex,...<TAB>CZSO` (start CF, ZF, SF, OF
as four 0/1 digits), and an optional fifth field `got`: map lockstep3's 8-byte GOT slot at
`gotAddr` (0x600000, holding the address of `F`), the one data region below 2^32, which the
address-size-32 memory cases (`addr32/`) access. Every GPR other than rsp that the line does not
name is 0; rsp, the stack and heap are lockstep3's (`Forms.startState`); PF and AF are drawn by
`startState`'s generator.
-/

open Lean KrakenRefinement KrakenRefinement.Check Lockstep3 Lockstep3.Forms

def casesMain : IO Unit := do
  let some path ← IO.getEnv "HW_CASES" | throw (IO.userError "HW_CASES not set")
  let outF := (← IO.getEnv "HW_OUT").getD "cases.jsonl"
  let out ← IO.FS.Handle.mk outF .write
  let info ← IO.mkRef (Json.mkObj [])
  let cx : HwVec.Ctx := { out, info, step := ← IO.mkRef 0, count := ← IO.mkRef 0 }
  let opts : Opts := { blockEval := false, onStep := some (HwVec.hook cx) }
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter fun l => l != "" && !l.startsWith "#"
  for (l, i) in lines.zip (List.range lines.length) do
    let (name, text, regs, fl, mem) ← match l.splitOn "\t" with
      | [name, text, regs, fl] => pure (name, text, regs, fl, "")
      | [name, text, regs, fl, mem] => pure (name, text, regs, fl, mem)
      | _ => throw (IO.userError s!"bad line: {l}")
    let hexv (v : String) : Nat :=
      String.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0 (v.drop 2).toString
    let (name, text, regs, fl, opt) ← match l.splitOn "\t" with
      | [name, text, regs, fl] => pure (name, text, regs, fl, "")
      | [name, text, regs, fl, opt] => pure (name, text, regs, fl, opt)
      | _ => throw (IO.userError s!"bad line: {l}")
    let given : List (String × Nat) := (regs.splitOn ",").filterMap fun kv =>
      match kv.splitOn "=" with
      | [k, v] => some (k, hexv v)
      | _ => none
    let memVals : List (Nat × List UInt8) ← (mem.splitOn ",").filter (· != "") |>.mapM fun kv =>
      match kv.splitOn "=" with
      | [a, v] => pure (hexv a, le ((v.length - 2) / 2) (hexv v))
      | _ => throw (IO.userError s!"bad memory entry: {kv}")
    let rv := r64s.map fun r => (r, (given.lookup r).getD 0)
    let d (j : Nat) := (fl.toList.getD j '0') == '1'
    let needs : Needs := { regVals := rv, memVals, flags := some (d 0, d 1, d 2, d 3) }
    let needs : Needs := { regVals := rv, flags := some (d 0, d 1, d 2, d 3), got := opt == "got" }
    info.set (Json.mkObj [("suite", toJson "repro"), ("case", toJson name)])
    let src := s!"start:\n  {text}\nend:\n  nop\nF:\n  ret\n"
    let prog ← try Kraken.X64.Parser.parse src catch e => IO.eprintln s!"{name}: parse: {e}"; continue
    let hintF : Nat → Enc.Hint := fun _ => {}
    let got : Label → Int64 := fun _ => Int64.ofNat gotAddr
    match fixSizes prog codeStart hintF got (prog.toArray.map fun _ => 4) with
    | .error e => IO.eprintln s!"{name}: layout: {e}"
    | .ok sizes =>
      match mkHost prog codeStart sizes got with
      | .error e => IO.eprintln s!"{name}: host: {e}"
      | .ok h => let _ ← @runWith h "repro" hintF needs (mix (i.toUInt64 + 7)) ["trivial"] opts
  IO.eprintln s!"vectors: {← cx.count.get}"

#eval casesMain
