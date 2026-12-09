import Lean.Data.Json
import NativeRustcX64.Code.Xmss
import KrakenRefinement.Encoder.Hints
import KrakenRefinement.Sim.Lib.Classify
import Kraken.X64.PrintATT

/-!
# Census of the Kraken instruction forms of the eight leanXMSS programs

Input: the ELF facts JSON of `test/encoder-vs-elf/elf_insns.py` (function symbols, every
instruction's address and bytes, external labels, GOT slots). The layout walk is the one of
`test/encoder-vs-elf/Check.lean` (copied below, `place`).

Output (stdout, TSV, one line per directive of the eight programs):
`func idx addr size kind form att hint cand ncand shape bytes pilot lib allshapes`
* `kind`: `instr`, `nopalign`, `nop`, `label` (no other directive occurs).
* `form`: the AST shape (operation, address size, operand size, operand kinds), see `formKey`.
* `hint`: the first hint of `hintsToTry` whose encoding equals the ELF bytes (`default` = `{}`).
* `cand`/`ncand`: index of the candidate form `firstFit` chose under that hint, and the number of
  candidate forms; `shape`: that candidate's pieces (`hh` literal byte, `Nn` an n-byte field).
* `pilot`: `Classify.pilotB` (the Boolean mirror of `S_pilot`).
* `lib`: `Classify.lib7B` (the Boolean mirror of the Stage C1 library set `S_lib7`).
* `allshapes`: every candidate shape of `operationForms` under every hint of `hintsToTry`
  (whether or not its fields fit), `|`-separated: the encodings a proof of the form must cover,
  since `StepSimFor` quantifies over all hints and layouts.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement.Enc NativeRustcX64

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

/-! ## AST shape -/

def regK {w} : Reg w → String
  | .low _ w => s!"r{w.bits}"
  | _ => "r8h"

def cexprK : ConstExpr → String
  | .int64 v => if v == 0 then "0" else "int"
  | .label _ => "label"
  | .gotSlot _ => "got"
  | .sub (.label _) .after_current_instruction => "label-after"
  | .sub (.gotSlot _) .after_current_instruction => "got-after"
  | _ => "expr"

def memK (a : AddrExpr) : String :=
  let b := match a.base with
    | none => "none" | some .rip => "rip" | some (.reg _) => "reg"
  let x := match a.idx with
    | none => "" | some ⟨_, s⟩ => s!"+idx*{s.bits / 8}"
  s!"m[{b}{x}+{cexprK a.disp}]"

def rmK {w} : RegOrMem w → String
  | .reg r => regK r
  | .mem a => memK a

def opndK {w} : Operand w → String
  | .regOrMem x => rmK x
  | .imm e => s!"imm:{cexprK e}"

def cntK : ShiftCountExpr → String
  | .cl => "cl"
  | .imm8 (.int64 v) => if v == 1 then "imm8:1" else "imm8:int"
  | .imm8 e => s!"imm8:{cexprK e}"

def relK : RelRegOrMem → String
  | .rel e => s!"rel:{cexprK e}"
  | .reg _ => "r64"
  | .mem a => memK a

def bitK {w} : BitOffset w → String
  | .reg r => regK r
  | .imm e => s!"imm:{cexprK e}"

/-- Operation name and operand kinds. -/
def opK {w} : Operation w → String × List String
  | .mov d x => ("mov", [rmK d, opndK x])
  | @Operation.movsx _ w' d x => (s!"movsx{w'.bits}", [rmK d, rmK x])
  | @Operation.movzx _ w' d x => (s!"movzx{w'.bits}", [rmK d, rmK x])
  | .push x => ("push", [opndK x])
  | .pop d => ("pop", [rmK d])
  | .setcc _ d => ("setcc", [rmK d])
  | .cmovcc _ d x => ("cmovcc", [regK d, rmK x])
  | .movs r => (if r then "rep movs" else "movs", [])
  | .stos r => (if r then "rep stos" else "stos", [])
  | .lea d a => ("lea", [regK d, memK a])
  | .add d x => ("add", [rmK d, opndK x])
  | .adc d x => ("adc", [rmK d, opndK x])
  | .adcx d x => ("adcx", [regK d, rmK x])
  | .adox d x => ("adox", [regK d, rmK x])
  | .inc x => ("inc", [rmK x])
  | .dec x => ("dec", [rmK x])
  | .neg x => ("neg", [rmK x])
  | .sub d x => ("sub", [rmK d, opndK x])
  | .sbb d x => ("sbb", [rmK d, opndK x])
  | .cmp d x => ("cmp", [rmK d, opndK x])
  | .mul x => ("mul", [rmK x])
  | .mulx h l x => ("mulx", [regK h, regK l, rmK x])
  | .imul1 x => ("imul1", [rmK x])
  | .imul d a b => ("imul", (d.map rmK).toList ++ [rmK a, opndK b])
  | .test a b => ("test", [rmK a, opndK b])
  | .and d x => ("and", [rmK d, opndK x])
  | .not d => ("not", [rmK d])
  | .or d x => ("or", [rmK d, opndK x])
  | .xor d x => ("xor", [rmK d, opndK x])
  | .shl d c => ("shl", [rmK d, cntK c])
  | .shr d c => ("shr", [rmK d, cntK c])
  | .sar d c => ("sar", [rmK d, cntK c])
  | .shld d s c => ("shld", [rmK d, regK s, cntK c])
  | .shrd d s c => ("shrd", [rmK d, regK s, cntK c])
  | .rol d c => ("rol", [rmK d, cntK c])
  | .ror d c => ("ror", [rmK d, cntK c])
  | .rcl d c => ("rcl", [rmK d, cntK c])
  | .rcr d c => ("rcr", [rmK d, cntK c])
  | .bswap d => ("bswap", [regK d])
  | .bt b o => ("bt", [regK b, bitK o])
  | .bts b o => ("bts", [regK b, bitK o])
  | .cld => ("cld", [])
  | .std => ("std", [])
  | .jcc _ _ => ("jcc", ["label"])
  | .jmp t => ("jmp", [relK t])
  | .call t => ("call", [relK t])
  | .ret => ("ret", [])
  | .nop _ => ("nop", [])
  | .nopalign a p => ("nopalign", [s!"{a}", match p with | none => "none" | some p => s!"{p}"])
  -- operations upstream Kraken added (no set S admits them)
  | .tzcnt d x => ("tzcnt", [regK d, rmK x])
  | .lzcnt d x => ("lzcnt", [regK d, rmK x])
  | .bsr d x => ("bsr", [regK d, rmK x])
  | .popcnt d x => ("popcnt", [regK d, rmK x])
  | .btc d x => ("btc", [rmK d, opndK x])
  | .xchg d x => ("xchg", [rmK d, regK x])
  | .rorx d x i => ("rorx", [regK d, rmK x, s!"imm:{cexprK i}"])
  | .shlx d x c => ("shlx", [regK d, rmK x, regK c])
  | .shrx d x c => ("shrx", [regK d, rmK x, regK c])
  | .sarx d x c => ("sarx", [regK d, rmK x, regK c])

def formKey : Instr → String
  | .regular aw w op =>
    let (n, os) := opK op
    s!"{n} a{aw.bits} w{w.bits} {",".intercalate os}"
  | .avx _ _ _ => "avx"

/-! ## Layout (as in `test/encoder-vs-elf/Check.lean`) -/

structure Insn where
  addr : Nat
  bytes : List UInt8

structure Func where
  name : String
  start : Nat
  insns : Array Insn

def parseFunc (j : Json) : Except String Func := do
  let name ← (← j.getObjVal? "name").getStr?
  let start ← (← j.getObjVal? "start").getNat?
  let arr ← (← j.getObjVal? "insns").getArr?
  let insns ← arr.mapM fun x => do
    let a ← (← x.getArrVal? 0).getNat?
    let h ← (← x.getArrVal? 1).getStr?
    pure { addr := a, bytes := ← parseHex h : Insn }
  pure { name, start, insns }

def parseMap (j : Json) : Except String (List (String × Nat)) := do
  let o ← j.getObj?
  o.toList.mapM fun (k, v) => do pure (k, ← v.getNat?)

structure Placed where
  d : Directive
  addr : Nat
  bytes : List UInt8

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

/-! ## Which candidate the encoder chose -/

def pieceK : Piece → String
  | .lit b => hexByte b
  | .num _ n _ => s!"N{n}"

/-- Index of the first candidate that resolves, and its shape. -/
def chosen (L : Labels) (addr : Int64) (cs : List (List Piece)) : Option (Nat × String) :=
  let rec go (k : Nat) : List (List Piece) → Option (Nat × String)
    | [] => none
    | ps :: rest => match resolve L addr ps with
      | some _ => some (k, " ".intercalate (ps.map pieceK))
      | none => go (k + 1) rest
  go 0 cs

def main (args : List String) : IO UInt32 := do
  let (path, styleS) ← match args with
    | [p, s] => pure (p, s)
    | _ => do IO.eprintln "usage: census INPUT.json llvm|gnu"; return 2
  let style := if styleS == "gnu" then NopStyle.gnu else .llvm
  let hs := hintsToTry style
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let funcs ← IO.ofExcept ((← IO.ofExcept (j.getObjValAs? (Array Json) "funcs")).mapM parseFunc)
  let ext ← IO.ofExcept (parseMap (← IO.ofExcept (j.getObjVal? "labels")))
  let got ← IO.ofExcept (parseMap (← IO.ofExcept (j.getObjVal? "got")))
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
        lbl := lbl.insert l x.addr
  let L : Labels :=
    ⟨fun l => Int64.ofNat (lbl.getD l 0), fun l => Int64.ofNat ((got.lookup l).getD 0)⟩
  IO.println "func\tidx\taddr\tsize\tkind\tform\tatt\thint\tcand\tncand\tshape\tbytes\tpilot\tlib\tallshapes"
  for (sym, ps) in placed do
    let mut idx := 0
    for x in ps do
      let a := Int64.ofNat x.addr
      let row (kind form att hint cand ncand shape pilot : String) (lib : String := "") (all : String := "") :=
        s!"{sym}\t{idx}\t0x{String.ofList (Nat.toDigits 16 x.addr)}\t{x.bytes.length}\t{kind}\t{form}\t{att}\t{hint}\t{cand}\t{ncand}\t{shape}\t{hex x.bytes}\t{pilot}\t{lib}\t{all}"
      match x.d with
      | .label l => IO.println (row "label" "label" l "" "" "" "" "")
      | .instr i =>
        let kind := match i with
          | .regular _ _ (.nopalign _ _) => "nopalign"
          | .regular _ _ (.nop _) => "nop"
          | _ => "instr"
        let pilot := if KrakenRefinement.Sim.Classify.pilotB i then "yes" else "no"
        let lib := if KrakenRefinement.Sim.Classify.lib7B i then "yes" else "no"
        let size := x.bytes.length
        let h? := hs.find? (fun h => encode L a size h i == some x.bytes)
        let hint := match h? with | some h => hintName h | none => "NOMATCH"
        let (cand, ncand, shape) := match h?, i with
          | some h, .regular aw _ op =>
            match operationForms aw h op with
            | some cs => match chosen L a cs with
              | some (k, s) => (s!"{k}", s!"{cs.length}", s)
              | none => ("", s!"{cs.length}", "")
            | none => ("", "", "")
          | _, _ => ("", "", "")
        let all : List String := match i with
          | .regular aw _ op => (hs.flatMap fun h =>
              ((operationForms aw h op).getD []).map fun ps => " ".intercalate (ps.map pieceK))
          | _ => []
        let all := all.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
        IO.println (row kind (formKey i) (Kraken.X64.ATT.instr i) hint cand ncand shape pilot
          lib ("|".intercalate all))
      | _ => IO.println (row "data" "data" "" "" "" "" "" "")
      idx := idx + 1
  return 0
