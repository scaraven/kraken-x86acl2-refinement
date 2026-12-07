import Lean.Data.Json
import NativeRustcX64.Code.Xmss
import KrakenRefinement.Encoder.Core
import Kraken.X64.PrintATT

/-!
# Encoder vs the real ELF, directive by directive

Input (JSON from `elf_insns.py`): the function symbols of a linked ELF with every instruction's
address and bytes, the values of labels defined outside the eight programs, and the GOT slots.

1. Layout from the ELF: walk each of leanVM's eight Kraken programs from its function symbol.
   An instruction takes the next ELF instruction (its address must be the current address).
   `.nopalign a pad` takes `(-addr) mod a` bytes of ELF instructions (the padding). A label is at
   the current address. This gives every directive's address and size, and every label.
2. For every instruction, try the hints in a fixed order (default first) and accept the first
   whose `Enc.encode` (with the ELF size) equals the ELF bytes.
-/

open Lean KrakenRefinement.Enc NativeRustcX64

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

structure Insn where
  addr : Nat
  bytes : List UInt8

structure Func where
  name : String
  start : Nat
  insns : Array Insn

def hexByte (b : UInt8) : String :=
  let s := Nat.toDigits 16 b.toNat
  String.ofList (if s.length = 1 then '0' :: s else s)

def hex (bs : List UInt8) : String := " ".intercalate (bs.map hexByte)

def parseHex (s : String) : List UInt8 :=
  let cs := s.toList
  let rec go : List Char → List UInt8
    | a :: b :: rest =>
      UInt8.ofNat ((Char.toNat a |> fun c => if c ≤ 57 then c - 48 else c - 87) * 16 +
        (Char.toNat b |> fun c => if c ≤ 57 then c - 48 else c - 87)) :: go rest
    | _ => []
  go cs

def getNat (j : Json) : Except String Nat := do
  let n ← j.getNat?
  pure n

def parseFunc (j : Json) : Except String Func := do
  let name ← (← j.getObjVal? "name").getStr?
  let start ← getNat (← j.getObjVal? "start")
  let arr ← (← j.getObjVal? "insns").getArr?
  let insns ← arr.mapM fun x => do
    let a ← getNat (← x.getArrVal? 0)
    let h ← (← x.getArrVal? 1).getStr?
    pure { addr := a, bytes := parseHex h : Insn }
  pure { name, start, insns }

def parseMap (j : Json) : Except String (List (String × Nat)) := do
  let o ← j.getObj?
  o.toList.mapM fun (k, v) => do pure (k, ← getNat v)

/-- A directive with its real address and size (bytes from the ELF). -/
structure Placed where
  d : Directive
  addr : Nat
  bytes : List UInt8

/-- Walk a program over the ELF instructions from `start`. -/
def place (f : Func) (p : Program) : Except String (List Placed) := do
  let mut cur := f.start
  let mut i := 0
  let mut out : Array Placed := #[]
  for d in p do
    match d with
    | .label _ => out := out.push ⟨d, cur, []⟩
    | .instr (.regular _ _ (.nopalign a _)) =>
      let n := (a - cur % a) % a
      let mut got : List UInt8 := []
      while got.length < n do
        let some ins := f.insns[i]? | throw s!"{f.name}: ran out of ELF instructions in padding"
        got := got ++ ins.bytes
        i := i + 1
      if got.length != n then throw s!"{f.name}: padding at {cur} is not {n} bytes"
      out := out.push ⟨d, cur, got⟩
      cur := cur + n
    | .instr _ =>
      let some ins := f.insns[i]? | throw s!"{f.name}: ran out of ELF instructions"
      if ins.addr != cur then throw s!"{f.name}: directive at {cur} but ELF instruction at {ins.addr}"
      out := out.push ⟨d, cur, ins.bytes⟩
      cur := cur + ins.bytes.length
      i := i + 1
    | _ => throw s!"{f.name}: unexpected data directive"
  if i != f.insns.size then throw s!"{f.name}: {f.insns.size - i} ELF instructions left over"
  pure out.toList

/-- Hints in the order they are tried: the default first, then single changes, then pairs. -/
def hintsToTry (style : NopStyle) : List Hint :=
  let base : Hint := { nops := style }
  let singles : List Hint :=
    [{ base with rel := Choice.long }, { base with disp := Choice.long },
     { base with imm := Choice.long }, { base with swap := true }, { base with noAcc := true },
     { base with disp := Choice.short }, { base with imm := Choice.short },
     { base with repFirst := true }]
  let pairs : List Hint := singles.flatMap fun a => singles.map fun b =>
    { a with rel := if b.rel != Choice.auto then b.rel else a.rel,
             disp := if b.disp != Choice.auto then b.disp else a.disp,
             imm := if b.imm != Choice.auto then b.imm else a.imm,
             swap := a.swap || b.swap, noAcc := a.noAcc || b.noAcc,
             repFirst := a.repFirst || b.repFirst }
  base :: singles ++ pairs

def choiceName : Choice → String
  | Choice.auto => "auto" | Choice.short => "short" | Choice.long => "long"

def hintName (h : Hint) : String :=
  let parts := (if h.rel != .auto then [s!"rel={choiceName h.rel}"] else []) ++
    (if h.disp != .auto then [s!"disp={choiceName h.disp}"] else []) ++
    (if h.imm != .auto then [s!"imm={choiceName h.imm}"] else []) ++
    (if h.swap then ["swap"] else []) ++ (if h.noAcc then ["noAcc"] else []) ++
    (if h.repFirst then ["repFirst"] else [])
  if parts.isEmpty then "default" else ",".intercalate parts

def main (args : List String) : IO UInt32 := do
  let (path, styleS, mode) ← match args with
    | [p, s] => pure (p, s, "")
    | [p, s, m] => pure (p, s, m)
    | _ => do IO.eprintln "usage: check INPUT.json llvm|gnu [long]"; return 2
  let style := if styleS == "gnu" then NopStyle.gnu else .llvm
  -- Negative control `long`: only the all-32-bit hint, which must NOT reproduce the ELF.
  let hs := if mode == "long" then [{ nops := style, disp := Choice.long, imm := Choice.long, rel := Choice.long }]
    else hintsToTry style
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let funcs ← IO.ofExcept ((← IO.ofExcept (j.getObjValAs? (Array Json) "funcs")).mapM parseFunc)
  let ext ← IO.ofExcept (parseMap (← IO.ofExcept (j.getObjVal? "labels")))
  let got ← IO.ofExcept (parseMap (← IO.ofExcept (j.getObjVal? "got")))
  -- Pass 1: layout and labels.
  let mut placed : List (String × List Placed) := []
  for p in programs do
    let some (.label sym) := p.head? | throw (IO.userError "program does not start with a label")
    let some f := funcs.find? (·.name == sym) | throw (IO.userError s!"no ELF symbol {sym}")
    placed := placed ++ [(sym, ← IO.ofExcept (place f p))]
  let mut lbl : Std.HashMap String Nat := {}
  for (k, v) in ext do lbl := lbl.insert k v
  for (_, ps) in placed do
    for x in ps do
      if let .label l := x.d then
        if let some v := lbl[l]? then
          if v != x.addr then throw (IO.userError s!"label {l}: ELF symbol {v} but layout {x.addr}")
        lbl := lbl.insert l x.addr
  let L : Labels := ⟨fun l => Int64.ofNat (lbl.getD l 0), fun l => Int64.ofNat ((got.lookup l).getD 0)⟩
  -- Pass 2: encode every instruction.
  let mut fails := 0
  for (sym, ps) in placed do
    let mut nDir := 0; let mut nInstr := 0; let mut nDefault := 0; let mut nHint := 0
    let mut hintHist : Std.HashMap String Nat := {}
    let mut problems : Array String := #[]
    for x in ps do
      nDir := nDir + 1
      let .instr i := x.d | continue
      nInstr := nInstr + 1
      let size := x.bytes.length
      match hs.find? (fun h => encode L (Int64.ofNat x.addr) size h i == some x.bytes) with
      | some h =>
        if size == 0 then
          problems := problems.push
            s!"  0x{String.ofList (Nat.toDigits 16 x.addr)}: {Kraken.X64.ATT.instr i}: bytes agree (0 bytes) but size 0 violates instrSize_pos (issue I-2): unencodable"
          fails := fails + 1
        else if hintName h == "default" then nDefault := nDefault + 1
        else
          nHint := nHint + 1
          hintHist := hintHist.insert (hintName h) (hintHist.getD (hintName h) 0 + 1)
      | none =>
        fails := fails + 1
        let mine := (encodeAt L (Int64.ofNat x.addr) { nops := style } i).map hex
        problems := problems.push
          s!"  0x{String.ofList (Nat.toDigits 16 x.addr)}: {Kraken.X64.ATT.instr i}: ELF [{hex x.bytes}] enc(default) [{mine.getD "none"}]"
    IO.println s!"{sym}: {nDir} directives, {nInstr} instructions: {nDefault} match with the default hint, {nHint} with another hint, {problems.size} do not match"
    for (k, v) in hintHist.toList do IO.println s!"  hint {k}: {v}"
    for s in problems do IO.println s
  IO.println s!"TOTAL non-matching instructions: {fails}"
  return 0
