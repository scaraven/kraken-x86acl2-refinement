import Lean
import Lean.Data.Json
import KrakenRefinement.Encoder.Hints
import KrakenRefinement.Encoder.Vex
import Kraken.X64.Parser

/-!
# Gate G-parse: Kraken's x64 parser on generated text, against GNU as and LLVM MC through `Enc`

`gparse rules` prints every syntax rule (node kind) of the `x64_*` syntax categories of the
pinned Kraken, with the source line of its declaration.

`gparse check OUT SHARD NSHARD` reads `OUT/cases.jsonl` (one case per line: `id`, `text`,
`canon`, `kcanon`; written by `gen.py` or `corpus.py`) and the assembled bytes that `drive.py`
wrote (`OUT/res_<asm>_<chunk>.json`). For every case `id` with `id % NSHARD = SHARD` it parses
`text` with Kraken's string parser `Kraken.X64.Parser.parse` (the program or the error), and
for each assembler encodes the program with `Enc.encodeAtX` at the address where the assembler
put the text, with the label values of the linked file. It also parses `canon` (the same
meaning in Kraken's core syntax, as the generator intends it) and `kcanon` (the generator's
prediction of Kraken's reading where Kraken is known to read the text differently). It writes
one row per (case, assembler) to `OUT/rows-SHARD.tsv` and the syntax rules each text and its canon used to
`OUT/kinds-SHARD.tsv`. Classification is done by `classify.py`.

Nothing here is proved or used by a proof.
-/

open Lean
open Kraken (Labels)
open KrakenRefinement.Enc

namespace GParse

abbrev Prog := _root_.Program

/-! ## Syntax rules -/

/-- The environment `Kraken.X64.Parser.parse` uses (cached by Kraken). -/
unsafe def parserEnv : IO Environment := getEnvironmentForElabModule `Kraken.X64.Parser.Elab

/-- The text `parse` hands to the syntax parser (`elabX64`'s preprocessing). -/
def prep (s : String) : String := Kraken.Parser.replaceLineComments "#" (s.replace "\t" " ")

def isRule (k : Name) : Bool := (`Kraken.X64.Parser).isPrefixOf k

/-- The syntax rules (node kinds in Kraken's namespace) of the parse tree of `s`, without
duplicates, or `none` if the syntax parser rejects `s`. -/
unsafe def kindsOf (s : String) : IO (Option (Array Name)) := do
  match Parser.runParserCategory (← parserEnv) `x64_prog (prep s) with
  | .error _ => pure none
  | .ok stx => pure (some (go stx #[]))
where
  go : Syntax → Array Name → Array Name
    | .node _ k args, acc =>
      let acc := if isRule k && !acc.contains k then acc.push k else acc
      args.foldl (fun a s => go s a) acc
    | _, acc => acc

/-- Every rule of the `x64_*` categories: category, kind, declaration line in its module. -/
unsafe def allRules : IO (Array (String × Name × String)) := do
  let env ← parserEnv
  let cats := (Parser.parserExtension.getState env).categories
  let mut out := #[]
  for (cat, c) in cats.toList do
    if !(cat.toString.startsWith "x64_") then continue
    for (k, _) in c.kinds.toList do
      let pos := match declRangeExt.find? (level := .server) env k with
        | some r => s!"{(env.getModuleIdxFor? k).bind (fun i => env.header.moduleNames[i.toNat]?) |>.getD .anonymous}:{r.range.pos.line}"
        | none => "-"
      out := out.push (cat.toString, k, pos)
  pure (out.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1.toString < b.2.1.toString))

/-! ## Encoding a program -/

def hintNameX (h : HintX) : String :=
  let b := hintName h.1
  if h.2.vex3 then (if b == "default" then "vex3" else b ++ ",vex3") else b

def hintsToTryX (style : NopStyle) : List HintX :=
  (hintsToTry style).flatMap fun h => [(h, {}), (h, { vex3 := true })]

/-- The bytes of a data word `.word n e` at `addr` (what an assembler emits for it; Kraken gives
a data word no bytes, `Directive.interp` skips it): the value of `e` over `[addr, addr + n)`,
little-endian, modulo `2^(8n)`. As in G-enc. -/
def wordBytes (L : Labels) (addr n : Nat) (e : ConstExpr) : List UInt8 :=
  let a := Int64.ofNat addr
  leBytes (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat n⟩).toInt n

/-- Planted mutation `GPARSE_MUTATE=enc` (the gate's self-test): the last byte of every encoded
instruction is flipped (xor 1). -/
def flipLast (m : Bool) (bs : List UInt8) : List UInt8 :=
  if m then (match bs.reverse with | [] => [] | b :: r => r.reverse ++ [b ^^^ 1]) else bs

/-- `Enc.encodeAtX` on each directive in turn, from `addr` (`m`: the planted mutation). Labels have
no bytes. -/
def encProgM (m : Bool) (L : Labels) (h : HintX) : Nat → Prog → Option (List UInt8)
  | _, [] => some []
  | addr, d :: ds => do
    let bs ← match d with
      | .label _ => some []
      | .instr i => (encodeAtX L (Int64.ofNat addr) h i).map (flipLast m)
      | .word n e => if n == 1 || n == 2 || n == 4 || n == 8 then some (wordBytes L addr n e) else none
      | .byteArray a => some a.toList
    let rest ← encProgM m L h (addr + bs.length) ds
    pure (bs ++ rest)

def encProg := encProgM false

/-- Whether a program holds a data word (no encoder involved). -/
def hasWord (p : Prog) : Bool := p.any fun | .word .. => true | _ => false

/-! ## Inputs -/

structure Case where
  id : Nat
  k : Nat
  text : String
  canon : Option String
  kcanon : Option String

def loadCases (out : String) : IO (Array Case) := do
  let mut cs := #[]
  for l in ← IO.FS.lines s!"{out}/cases.jsonl" do
    if l.isEmpty then continue
    let j ← IO.ofExcept (Json.parse l)
    let s? (f : String) : Option String := (j.getObjValAs? String f).toOption
    cs := cs.push ⟨← IO.ofExcept (j.getObjValAs? Nat "id"), (j.getObjValAs? Nat "k").toOption.getD 0,
      ← IO.ofExcept (j.getObjValAs? String "text"), s? "canon", s? "kcanon"⟩
  pure cs

structure Asm where
  ok : Bool
  msg : String
  s : Nat
  bytes : List UInt8
  warn : String
  chunk : Nat

structure Variant where
  name : String
  style : NopStyle
  syms : Array (Std.HashMap String Nat)
  got : Array Nat
  res : Std.HashMap Nat Asm

def loadVariant (out name : String) (style : NopStyle) (nchunks : Nat) : IO Variant := do
  let mut symsA := #[]
  let mut gotA := #[]
  let mut res : Std.HashMap Nat Asm := {}
  for ch in [0:nchunks] do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{out}/res_{name}_{ch}.json"))
    let syms ← IO.ofExcept (j.getObjValAs? Json "syms" >>= Json.getObj?)
    let mut m : Std.HashMap String Nat := {}
    for (k, v) in syms.toList do m := m.insert k (← IO.ofExcept v.getNat?)
    symsA := symsA.push m
    gotA := gotA.push (← IO.ofExcept (j.getObjValAs? Nat "got"))
    for c in ← IO.ofExcept (j.getObjValAs? (Array Json) "cases") do
      let id ← IO.ofExcept (c.getObjValAs? Nat "id")
      let bytes ← IO.ofExcept (parseHex ((c.getObjValAs? String "bytes").toOption.getD ""))
      res := res.insert id ⟨← IO.ofExcept (c.getObjValAs? Bool "ok"),
        (c.getObjValAs? String "msg").toOption.getD "", (c.getObjValAs? Nat "s").toOption.getD 0,
        bytes, (c.getObjValAs? String "warn").toOption.getD "", ch⟩
  pure ⟨name, style, symsA, gotA, res⟩

/-- The label values of the chunk a case was linked in; for a case the assembler rejected, its
section is placed at `B = 0x10000000` (`cN_b = B`, text at `B + 0x80 + k`, `cN_f = B + 0x100`),
as G-enc's `fakeLabels` does. -/
def labelsFor (v : Variant) (c : Case) : Labels × Nat :=
  match v.res[c.id]? with
  | some a =>
    let syms := v.syms[a.chunk]!
    let got := v.got[a.chunk]!
    if a.ok then (⟨fun l => some (Int64.ofNat (syms.getD l 0)), fun _ => some (Int64.ofNat got)⟩, a.s)
    else
      let B := 0x10000000
      (⟨fun l => some (Int64.ofNat (if l == s!"c{c.id}_b" then B else if l == s!"c{c.id}_f" then B + 0x100
          else syms.getD l 0)), fun _ => some (Int64.ofNat got)⟩, B + 0x80 + c.k)
  | none => (⟨fun _ => some 0, fun _ => some 0⟩, 0)

/-! ## Check -/

def oneLine (s : String) : String :=
  " ".intercalate ((s.split (fun c => c == '\n' || c == '\t' || c == '\r')).toList.map (·.toString.trimAscii.toString)
    |>.filter (· != ""))

def showProg (p : Prog) : String := oneLine ((repr p).pretty 100000)

/-- Planted mutation `GPARSE_MUTATE=imm` (the gate's self-test): the first `$` followed by decimal
digits reads as the next number, as if the parser misread that immediate. -/
def bumpImm (s : String) : String :=
  match s.splitOn "$" with
  | a :: b :: rest =>
    let ds := b.toList.takeWhile Char.isDigit
    if ds.isEmpty then s
    else "$".intercalate (a :: (toString ((String.ofList ds).toNat! + 1) ++ String.ofList (b.toList.drop ds.length)) :: rest)
  | _ => s

def tryParse (s : String) : IO (Except String Prog) := do
  let s := if (← IO.getEnv "GPARSE_MUTATE") == some "imm" then bumpImm s else s
  try pure (.ok (← Kraken.X64.Parser.parse s))
  catch e => pure (.error (oneLine (toString e)))

def hexOpt : Option (List UInt8) → String
  | some bs => if bs.isEmpty then "empty" else String.join (bs.map hexByte)
  | none => "none"

/-- The first hint (in `hintsToTryX` order, the default first) under which `p` encodes to `bs`. -/
def matchHintM (m : Bool) (L : Labels) (style : NopStyle) (addr : Nat) (p : Prog) (bs : List UInt8) :
    Option String :=
  (hintsToTryX style).findSome? fun h => if encProgM m L h addr p == some bs then some (hintNameX h) else none

unsafe def check (out : String) (shard nshard : Nat) : IO Unit := do
  let mutE := (← IO.getEnv "GPARSE_MUTATE") == some "enc"
  let encProg := encProgM mutE
  let matchHint := matchHintM mutE
  let cs ← loadCases out
  let nchunks := (← IO.FS.readFile s!"{out}/nchunks").trimAscii.toString.toNat!
  let vs := [← loadVariant out "gnu" .gnu nchunks, ← loadVariant out "llvm" .llvm nchunks]
  let rowsH ← IO.FS.Handle.mk s!"{out}/rows-{shard}.tsv" .write
  let kindsH ← IO.FS.Handle.mk s!"{out}/kinds-{shard}.tsv" .write
  for c in cs do
    if c.id % nshard != shard then continue
    let pT ← tryParse c.text
    let pC ← match c.canon with | some t => (some <$> tryParse t) | none => pure none
    let pK ← match c.kcanon with | some t => (some <$> tryParse t) | none => pure none
    let kinds ← kindsOf c.text
    let kindsC ← match c.canon with | some t => kindsOf t | none => pure none
    let showKs : Option (Array Name) → String
      | some ks => " ".intercalate (ks.toList.map toString)
      | none => "-"
    kindsH.putStrLn s!"{c.id}\t{match pT with | .ok _ => "acc" | .error _ => "rej"}\t\
      {showKs kinds}\t{showKs kindsC}"
    let ceq := match pT, pC with
      | .ok a, some (.ok b) => if a == b then "1" else "0"
      | _, _ => "-"
    let keq := match pT, pK with
      | .ok a, some (.ok b) => if a == b then "1" else "0"
      | .error _, some (.error _) => "rr"
      | _, _ => "-"
    let cst := match pC with | some (.ok _) => "ok" | some (.error _) => "rej" | none => "none"
    let kst := match pK with | some (.ok _) => "ok" | some (.error _) => "rej" | none => "none"
    for v in vs do
      let some a := v.res[c.id]? | throw (IO.userError s!"case {c.id}: no {v.name} result")
      let (L, addr) := labelsFor v c
      let dflt : HintX := ({ nops := v.style }, {})
      let (tst, tshow, encD, mT, anyT, word) := match pT with
        | .ok p =>
          let d := encProg L dflt addr p
          let m := if a.ok then matchHint L v.style addr p a.bytes else none
          let any := d.isSome || (hintsToTryX v.style).any fun h => (encProg L h addr p).isSome
          ("ok", showProg p, hexOpt d, m.getD "-", if any then "1" else "0", if hasWord p then "1" else "0")
        | .error e => ("rej", e, "-", "-", "-", "-")
      let mC := match pC, a.ok with
        | some (.ok p), true => (matchHint L v.style addr p a.bytes).getD "-"
        | _, _ => "-"
      let encC := match pC with
        | some (.ok p) => hexOpt (encProg L dflt addr p)
        | _ => "-"
      let encK := match pK with
        | some (.ok p) => hexOpt (encProg L dflt addr p)
        | _ => "-"
      let abytes := if a.ok then (if a.bytes.isEmpty then "empty" else String.join (a.bytes.map hexByte)) else "-"
      rowsH.putStrLn ("\t".intercalate [toString c.id, v.name, tst, if a.ok then "1" else "0", abytes,
        mT, encD, anyT, word, cst, mC, encC, kst, keq, ceq, encK, toString addr, oneLine a.msg,
        oneLine a.warn, tshow])
  rowsH.flush; kindsH.flush

/-! ## Semantic runs (`gparse sem OUT`)

For the rows whose bytes `Enc` does not produce (it refuses, or it produces other bytes in a
named class), the assembler's bytes run on the CPU and Kraken's `Instr.interp` runs on the parsed
instruction, from the same start state, three start states per row. The start state, the
runner and the comparison are Sweep K's (`test/hw/sweep-k/`): the generator below is copied from
`SweepEmit.lean` (`mix`, `zmmState`, `regionBytes`, `genRegs`, `drive`, `render`), so that
`sweep_hw.c` rebuilds the same zmm registers and data bytes from the two seeds; `mkinput.py` and
`check.py` are used unchanged. A memory operand's base (or index) register is set so that the
address Kraken computes lies inside the data region (64-byte aligned); rows whose instruction
names a label, a `rip`-relative or absolute address, or that hold more than one instruction are
not run (`OUT/sem-skip.tsv` lists them with the reason). -/

namespace Sem

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def fspecial : Array UInt32 := #[
  0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000,
  0x7fc12345, 0xffd00001, 0x7f800001, 0xff812345, 0x7fbfffff, 0x00000001, 0x80000001, 0x007fffff,
  0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x33800000, 0x3f800001, 0x4b000001, 0xcb7fffff]

abbrev R := StateM UInt64

def nxtR : R UInt64 := modifyGet fun s => let s := s + 0x9e3779b97f4a7c15; (mix s, s)

def lane32 (sel : UInt64) : R UInt32 := do
  let r ← nxtR
  if sel ≥ 8 && (r &&& 3) != 0 then return fspecial[((r >>> 8) % 24).toNat]!
  return (r >>> 16).toUInt32

def zmmState : R (Array (BitVec 512)) := do
  let mut out := #[]
  for _ in [0:32] do
    let sel := (← nxtR) % 12
    let mut v : Nat := 0
    for j in [0:16] do
      let w ← lane32 sel
      let w : UInt32 := if sel == 0 then 0 else if sel == 1 then 0xffffffff
        else if sel == 2 then w ||| 0x80808080 else if sel == 3 then w &&& 0x0f0f0f0f else w
      v := v + w.toNat * 2 ^ (32 * j)
    out := out.push (BitVec.ofNat 512 v)
  return out

def DATA : Nat := 0x10000000
def DLEN : Nat := 0x2000
def W4G : Nat := 0xfffff000
def WLEN : Nat := 0x2000
def CODE_END : Nat := 0x10005000

def regionBytes : R ByteArray := do
  let sel := (← nxtR) % 12
  let mut b := ByteArray.empty
  for _ in [0:(DLEN + WLEN) / 4] do
    let v ← lane32 sel
    b := ((b.push v.toUInt8).push (v >>> 8).toUInt8 |>.push (v >>> 16).toUInt8).push
      (v >>> 24).toUInt8
  return b

def byteAddr (j : Nat) : Nat := if j < DLEN then DATA + j else W4G + (j - DLEN)

def gprNames : Array String := #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9",
  "r10", "r11", "r12", "r13", "r14", "r15"]

def gprOf (k : Nat) : Reg64 :=
  #[Reg64.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15].getD k .rax

def setGpr (r : Reg64s) (k : Nat) (v : UInt64) : Reg64s := r.set64 (gprOf k) (BitVec.ofNat 64 v.toNat)
def getGpr (r : Reg64s) (k : Nat) : UInt64 := (r.get64 (gprOf k)).toNat.toUInt64

def mmOf (k : Nat) : RegMm :=
  #[RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
    .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26,
    .mm27, .mm28, .mm29, .mm30, .mm31].getD k .mm0

def edge64 : Array UInt64 := #[0, 1, 2, 0xffffffffffffffff, 0x8000000000000000,
  0x7fffffffffffffff, 0x80000000, 0x7fffffff, 0xffffffff, 0x100000000, 0x8000, 0x7fff, 0xffff,
  0x80, 0x7f, 0xff, 0xffffffff80000000, 0xffffffffffff8000, 0xffffffffffffff80, 0x3f, 0x40,
  0x1f, 0x20, 0x10, 0x11, 0x41, 0x8, 0x9, 0x21, 0xfffffffffffffffe, 0x00000000ffffff80]

abbrev G := StateM UInt64

def nxt : G UInt64 := modifyGet fun s => let r := s + 0x9e3779b97f4a7c15; (mix r, r)
def rnd (n : Nat) : G Nat := do let x ← nxt; return if n == 0 then 0 else x.toNat % n

def genVal : G UInt64 := do
  match ← rnd 6 with
  | 0 | 1 => return edge64[← rnd edge64.size]!
  | 2 => return (← nxt) % 300
  | 3 => return (← nxt) &&& 0xffffffff
  | _ => nxt

inductive KOut | ok (d : MachineData) (pc : Int64) | fault (s : String)
instance : Inhabited KOut := ⟨.fault ""⟩

partial def drive (h : UInt64) : Effects → KOut × Bool
  | .done s => (.ok s.data s.pc, false)
  | .require_read_access _ k => drive h (k ())
  | .require_write_access _ k => drive h (k ())
  | .require_exec_access _ k => drive h (k ())
  | .unimplemented m => (.fault s!"unimplemented:{m}", false)
  | .gp_unaligned a w => (.fault s!"gp_unaligned:{a.toNat}:{w}", false)
  | .nonmem_load _ a _ _ => (.fault s!"nonmem_load:{a.toNat}", false)
  | .nonmem_store _ a _ _ => (.fault s!"nonmem_store:{a.toNat}", false)
  | @Effects.undefined _ t cont => ((drive h (cont (t.from_hash h))).1, true)

def hexS (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def hexN (v : Nat) (digits : Nat) : String :=
  let s := hexS v
  String.ofList (List.replicate (digits - s.length) '0') ++ s

def flagsOf (st : StatusFlags) (df : Bool) : Nat :=
  (if st.cf then 1 else 0) + (if st.pf then 4 else 0) + (if st.af then 0x10 else 0) +
  (if st.zf then 0x40 else 0) + (if st.sf then 0x80 else 0) + (if df then 0x400 else 0) +
  (if st.of then 0x800 else 0)

def gprsStr (r : Reg64s) : String := ",".intercalate ((List.range 16).map fun k => hexS (getGpr r k).toNat)

def render (z0 : Array (BitVec 512)) (m0 : ByteArray) : KOut → String
  | .fault s => s!"fault|{s}"
  | .ok d pc =>
    let zs := (List.range 32).filterMap fun k =>
      let v := d.zmms.get512 (mmOf k)
      if v == z0[k]! then none else some s!"{k}={hexN v.toNat 128}"
    let ms := (List.range (DLEN + WLEN)).filterMap fun j =>
      let a := byteAddr j
      let b := (d.dmem[BitVec.ofNat 64 a]?).getD 0
      if b == m0.get! j then none else some s!"{hexS a}={hexN b.toNat 2}"
    let zs := if zs.isEmpty then "-" else ",".intercalate zs
    let ms := if ms.isEmpty then "-" else ",".intercalate ms
    s!"ok|{hexS pc.toBitVec.toNat}|{hexS (flagsOf d.status d.df)}|{gprsStr d.regs}|{zs}|{ms}"

/-- The text after the first occurrence of `pat` in `s`. -/
def after (s pat : String) : Option String :=
  match s.splitOn pat with
  | _ :: rest@(_ :: _) => some (pat.intercalate rest)
  | _ => none

/-- The register index (`gprNames`) named right after `pat` in `s` (`Reg64.rbx` ...). -/
def regAfter (s pat : String) : Option Nat := do
  let r ← after s pat
  let name := (r.takeWhile fun c => c.isAlphanum).toString
  gprNames.findIdx? (· == name)

/-- The memory operand of an instruction, read from its `repr`: base, index and scale,
displacement, address size 32; `none` if there is none; an error if it cannot be placed. -/
def memOf (rp : String) : Except String (Option (Option Nat × Option (Nat × Nat) × Int × Bool)) := do
  if (rp.splitOn "{ base := ").length > 2 then throw "two memory operands"
  let some m := after rp "{ base := " | return none
  let aw32 := rp.startsWith "Instr.regular (Width.W32)" || rp.startsWith "Instr.avx (Width.W32)"
  let base ← if m.startsWith "none" then pure none
    else if m.startsWith "some (RegOrRip.rip)" then throw "rip-relative"
    else match regAfter m "some (RegOrRip.reg (Reg64." with
      | some k => pure (some k)
      | none => throw "base?"
  let idx ← match after m "idx := " with
    | some r => if r.startsWith "none" then pure none else
        match regAfter r "reg := Reg64.", after r "scale := Width.W" with
        | some k, some sc => pure (some (k, (sc.takeWhile Char.isDigit).toString.toNat! / 8))
        | _, _ => throw "idx?"
    | none => throw "idx?"
  let disp ← match after m "disp := ConstExpr.int64 " with
    | some r =>
      let neg := r.startsWith "(-"
      let digits := ((if neg then r.drop 2 else r).takeWhile Char.isDigit).toString
      pure (if neg then -(digits.toNat! : Int) else digits.toNat!)
    | none => throw "displacement not a number"
  if base.isNone && idx.isNone then throw "absolute address"
  return some (base, idx, disp, aw32)

/-- Modular inverse of an odd `a` modulo 2^64. -/
def inv64 (a : Nat) : Nat := Id.run do
  let mut x := 1
  for _ in [0:7] do x := (x * (2 + 2 ^ 64 - a * x % 2 ^ 64)) % 2 ^ 64
  return x

/-- Set the memory operand's registers so that its address is `DATA + off`, or a few bytes above it
when a scaled index cannot reach that exactly. -/
def place (regs : Reg64s) (m : Option Nat × Option (Nat × Nat) × Int × Bool) (off : Nat) :
    Except String Reg64s := do
  let (base, idx, d, aw32) := m
  let modulus : Nat := if aw32 then 2 ^ 32 else 2 ^ 64
  let tgt : Int := DATA + off
  let v (k : Nat) : Int := (getGpr regs k).toNat
  let toU (x : Int) : UInt64 := (BitVec.ofInt 64 x).toNat.toUInt64
  match base, idx with
  | some b, some (i, s) =>
    if b == i then
      -- b * (1 + s) + d = tgt (mod 2^aw)
      let c := 1 + s
      let rhs := ((tgt - d) % (modulus : Int)).toNat
      if c % 2 == 1 then return setGpr regs b (toU (rhs * inv64 c % modulus))
      -- an odd address is out of reach: move the target up one byte (still inside the region)
      let rhs := if rhs % 2 == 1 then (rhs + 1) % modulus else rhs
      return setGpr regs b (toU (rhs / 2 % modulus))
    return setGpr regs b (toU (tgt - d - v i * s))
  | some b, none => return setGpr regs b (toU (tgt - d))
  | none, some (i, s) =>
    -- move the target up by less than the scale (still inside the region) so that it divides
    let rest := tgt - d
    let rest := rest + (((s : Int) - rest % s) % s)
    return setGpr regs i (toU (rest / s))
  | none, none => throw "absolute address"

/-- One semantic case: `key`, the text, the assembler's bytes. Prints Sweep K's case lines (one
per seed) or a skip line. -/
def runOne (key text bytesHex : String) (seeds : Nat) (outH skipH : IO.FS.Handle) : IO Unit := do
  let prog ← match ← tryParse text with
    | .ok p => pure p
    | .error e => skipH.putStrLn s!"{key}\tparse: {e}"; return
  let instrs := prog.filterMap fun | .instr i => some i | _ => none
  if prog.any (fun | .instr _ => false | _ => true) || instrs.length != 1 then
    skipH.putStrLn s!"{key}\tnot one instruction"; return
  let some ins := instrs.head? | return
  let rp := oneLine ((repr ins).pretty 100000)
  if (rp.splitOn "ConstExpr.label").length > 1 || (rp.splitOn "ConstExpr.gotSlot").length > 1 ||
      (rp.splitOn "_current_instruction").length > 1 then
    skipH.putStrLn s!"{key}\tlabel"; return
  let mem ← match memOf rp with
    | .ok m => pure m
    | .error e => skipH.putStrLn s!"{key}\t{e}"; return
  let bytes := (parseHex bytesHex).toOption.getD []
  if bytes.isEmpty then
    skipH.putStrLn s!"{key}\tno bytes"; return
  let len := bytes.length
  for j in [0:seeds] do
    let seed := mix (mix (hash key) + j.toUInt64)
    let gen : G (Reg64s × UInt64 × UInt64 × Nat × Nat) := do
      let mut regs : Reg64s := {}
      for k in [0:16] do regs := setGpr regs k (← genVal)
      let sp := DATA + 0x800 + (← rnd 0x1000) / 8 * 8
      regs := setGpr regs 4 sp.toUInt64
      let zs ← nxt
      let ms := 0x5eed0000 + (← rnd 48).toUInt64
      let fl := (← rnd 64)
      let fl := (fl &&& 1) + (fl >>> 1 &&& 1) * 4 + (fl >>> 2 &&& 1) * 0x10 + (fl >>> 3 &&& 1) * 0x40 +
        (fl >>> 4 &&& 1) * 0x80 + (fl >>> 5 &&& 1) * 0x800
      let off := 0x400 + (← rnd 0x18) * 64
      return (regs, zs, ms, fl, off)
    let ((regs, zs, ms, fl, off), _) := gen.run seed
    let regs ← match mem with
      | none => pure regs
      | some m => match place regs m off with
        | .ok r => pure r
        | .error e => skipH.putStrLn s!"{key}\t{e}"; return
    let (m0b, _) := (regionBytes.run ms)
    let m0 : DataMem := (List.range (DLEN + WLEN)).foldl (fun m j =>
      m.insert (BitVec.ofNat 64 (byteAddr j)) (m0b.get! j)) ∅
    let z0 := (zmmState.run zs).1
    let mut zr : RegZmms := {}
    for k in [0:32] do zr := zr.set512 (mmOf k) z0[k]!
    let status : StatusFlags := ⟨fl &&& 1 != 0, fl &&& 4 != 0, fl &&& 0x10 != 0, fl &&& 0x40 != 0,
      fl &&& 0x80 != 0, fl &&& 0x800 != 0⟩
    let d : MachineData := { regs := regs, zmms := zr, status := status, df := false, dmem := m0 }
    let p : Std.Rco Int64 := ⟨Int64.ofNat (CODE_END - len), Int64.ofNat CODE_END⟩
    let run (hh : UInt64) : KOut × Bool :=
      letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
      drive hh (ins.interp d p (fun d' => Effects.done ⟨d', Int64.ofNat CODE_END⟩)
        (fun pc d' => Effects.done ⟨d', pc⟩))
    let (k0, u0) := run 0
    let r0 := render z0 m0b k0
    let r1 := if u0 then render z0 m0b (run 0xffffffffffffffff).1 else "="
    outH.putStrLn s!"{key}#{j}\tgp.{(key.splitOn ":")[1]!}.{(key.splitOn ":")[2]!}\tin\t{bytesHex}\t0\t{hexS fl}\t\
      {hexS zs.toNat}\t{hexS ms.toNat}\t{gprsStr regs}\t-\t{r0}\t{r1}"

end Sem

/-- `gparse sem OUT`: `OUT/sem.in` (key, text, bytes) to `OUT/sem-cases.tsv` (Sweep K's case
format) and `OUT/sem-skip.tsv`. -/
unsafe def sem (out : String) (shard nshard : Nat) : IO Unit := do
  let outH ← IO.FS.Handle.mk s!"{out}/sem-cases-{shard}.tsv" .write
  let skipH ← IO.FS.Handle.mk s!"{out}/sem-skip-{shard}.tsv" .write
  let mut i := 0
  for l in ← IO.FS.lines s!"{out}/sem.in" do
    i := i + 1
    if i % nshard != shard then continue
    match l.splitOn "\t" with
    | [key, text, bs] => Sem.runOne key text bs 3 outH skipH
    | _ => pure ()
  outH.flush; skipH.flush

unsafe def rules : IO Unit := do
  for (cat, k, pos) in ← allRules do
    IO.println s!"{cat}\t{k}\t{pos}"

end GParse

unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["rules"] => GParse.rules
  | ["check", out, s, n] => GParse.check out s.toNat! n.toNat!
  | ["sem", out, s, n] => GParse.sem out s.toNat! n.toNat!
  | ["parse", f] =>
    for l in ← IO.FS.lines f do
      match ← GParse.tryParse l with
      | .ok p => IO.println s!"{l}\t{GParse.showProg p}"
      | .error e => IO.println s!"{l}\tERR {e}"
  | _ => throw (IO.userError "usage: gparse rules | check OUT SHARD NSHARD | sem OUT SHARD NSHARD | parse FILE")
