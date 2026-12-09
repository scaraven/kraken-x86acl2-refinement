import Lockstep3.Core

/-!
# Random short programs, one form at a time (DESIGN §5.3 coverage, Stage D item 2 (iii))

For a census form key (`test/census/results/forms-llvm.tsv`, e.g. `xor a64 w64 m[reg+int],r64`)
`genProgram` writes `K` instances with random operands as AT&T text, parsed by Kraken's own
parser; the harness checks that every generated instruction has the requested form key. The
program ends at label `end`; a helper `F: ret` after `end` serves the call forms. Memory operands
use a reserved base register (or `rsp`) pointing into a mapped heap (or the stack) and a reserved
small index register; `call *%reg` uses a reserved register holding `F`; `ret` pops return
addresses the start state puts on the stack; `call *F@GOTPCREL(%rip)` reads a GOT slot in `dmem`.
Register values are random with a bias to edge values (0, 1, sign boundaries, all-ones), flags
random, so flag outcomes vary.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Check Lockstep3

namespace Lockstep3.Forms

def r64s : List String := ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

/-- The name of 64-bit register `r` at width `w`. -/
def regAt (w : Nat) (r : String) : String :=
  let legacy := [("rax", "eax", "ax", "al"), ("rbx", "ebx", "bx", "bl"), ("rcx", "ecx", "cx", "cl"),
    ("rdx", "edx", "dx", "dl"), ("rsi", "esi", "si", "sil"), ("rdi", "edi", "di", "dil"),
    ("rbp", "ebp", "bp", "bpl"), ("rsp", "esp", "sp", "spl")]
  match legacy.find? (·.1 == r) with
  | some (_, e, x, l) => if w == 64 then r else if w == 32 then e else if w == 16 then x else l
  | none => if w == 64 then r else if w == 32 then r ++ "d" else if w == 16 then r ++ "w" else r ++ "b"

def suffix (w : Nat) : String := if w == 8 then "b" else if w == 16 then "w" else if w == 32 then "l" else "q"

def ccs : List String := ["e", "ne", "b", "ae", "be", "a", "l", "ge", "le", "g", "s", "ns", "o", "no", "p", "np"]

def edge : List Nat :=
  [0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff,
   2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64 - 2]

def randWord : Rng Nat := do
  if ← coin then pickL edge else bits 64

def immText (w : Nat) : Rng Int := do
  let lim : Int := if w == 8 then 128 else if w == 16 then 32768 else 2 ^ 31
  let e : List Int := [1, -1, lim - 1, -lim, 2, 16, -16]
  if ← coin then pickL e else do
    let v : Nat ← bits 32
    let x := (v : Int) % (2 * lim) - lim
    return (if x == 0 then 3 else x)

/-- What a generated program needs from the start state. -/
structure Needs where
  base : Option String := none   -- register pointing into the heap
  idx : Option String := none    -- small index register
  target : Option String := none -- register holding `F`
  rets : Nat := 0                -- return addresses (labels `.Lret_i`) at the stack top
  got : Bool := false            -- GOT slot of `F`
  /-- Directed mode (`Lockstep3/Directed.lean`): GPR values set after the random ones (64-bit
  names), memory bytes written after the random heap and stack, and CF, ZF, SF, OF. -/
  regVals : List (String × Nat) := []
  memVals : List (Nat × List UInt8) := []
  flags : Option (Bool × Bool × Bool × Bool) := none

structure Gen where
  lines : Array String := #[]
  needs : Needs := {}
  free : List String := r64s

/-- The heap base register used for memory operands is either `rsp` or the reserved `base`. -/
def memText (kind : String) (base : String) (idx : String) (useRsp : Bool) : Rng String := do
  let b := if useRsp then "rsp" else base
  let r : Nat ← below (if useRsp then 0x6f0 else 0x600)
  -- the stack is mapped on [rsp0 - 0x800, rsp0 + 0x100); an index adds up to 0x1fe
  let hasIdx := (kind.splitOn "idx").length > 1
  let disp : Int := if useRsp then (r : Int) - 0x600 - (if hasIdx then 0x200 else 0) else (r : Int) - 0x300
  let disp := if disp == 0 then 8 else disp
  if kind == "m[reg+int]" then pure s!"{disp}(%{b})"
  else if kind == "m[reg+0]" then pure s!"(%{b})"
  else if kind == "m[reg+idx*1+int]" then pure s!"{disp}(%{b},%{idx},1)"
  else if kind == "m[reg+idx*1+0]" then pure s!"(%{b},%{idx},1)"
  else if kind == "m[reg+idx*2+0]" then pure s!"(%{b},%{idx},2)"
  else if kind == "m[rip+label-after]" then pure "end(%rip)"
  else if kind == "m[rip+got-after]" then pure "F@GOTPCREL(%rip)"
  else pure s!"?{kind}"

/-- Operand text of a key operand kind at width `w`. -/
def opText (kind : String) (w : Nat) (free : List String) (base idx : String) (useRsp : Bool) : Rng String := do
  if kind == "r64" || kind == "r32" || kind == "r16" || kind == "r8" then
    let rw := (kind.drop 1).toString.toNat!
    pure s!"%{regAt rw (← pickL free)}"
  else if kind == "imm:int" then pure s!"${← immText w}"
  else if kind == "imm:0" then pure "$0"
  else if kind == "imm8:1" then pure "$1"
  else if kind == "imm8:int" then pure s!"${2 + (← below (w - 2))}"
  else if kind == "cl" then pure "%cl"
  else if kind.startsWith "m[" then memText kind base idx useRsp
  else pure s!"?{kind}"

/-- One instance of the form (AT&T lines), numbered `i`. -/
def instance1 (key : String) (i : Nat) (g : Gen) : Rng Gen := do
  let parts := key.splitOn " "
  let mn := parts.headD ""
  let w := ((parts.getD 2 "w64").drop 1).toString.toNat!
  let ops := (parts.getD 3 "").splitOn "," |>.filter (· ≠ "")
  let base := g.needs.base.getD "rbx"
  let idx := g.needs.idx.getD "rsi"
  let useRsp ← do pure ((← below 3) == 0)
  let free := g.free
  let txt (k : String) : Rng String := opText k w free base idx useRsp
  -- AT&T operand order: reversed key order
  let att (os : List String) : Rng String := do
    let ts ← os.reverse.mapM txt
    pure (", ".intercalate ts)
  let line ← match mn with
    | "jcc" => do pure s!"j{← pickL ccs} .Lskip_{i}\n  nop\n.Lskip_{i}:"
    | "jmp" => pure s!"jmp .Lskip_{i}\n  nop\n.Lskip_{i}:"
    | "ret" => pure s!"ret\n.Lret_{i}:"
    | "call" => match ops with
      | ["r64"] => pure s!"call *%{g.needs.target.getD "rbp"}"
      | ["m[rip+got-after]"] => pure "call *F@GOTPCREL(%rip)"
      | _ => pure "call F"
    | "nopalign" => do
      let k ← below 16
      pure (String.join ((List.range k).map fun _ => "nop\n  ") ++ ".align 16")
    | "push" | "pop" => do pure s!"{mn}q {← att ops}"
    | "cmovcc" => do pure s!"cmov{← pickL ccs} {← att ops}"
    | "setcc" => do pure s!"set{← pickL ccs} {← att ops}"
    | "lea" => do pure s!"lea{suffix w} {← att ops}"
    | "imul" => do pure s!"imul{suffix w} {← att ops}"
    | "movzx8" => do pure s!"movzb{suffix w} {← att ops}"
    | "movzx16" => do pure s!"movzw{suffix w} {← att ops}"
    | "shrd" | "shld" => do
      -- key order: dst, src, cl; AT&T: %cl, src, dst
      let d ← txt (ops.getD 0 "r64"); let s ← txt (ops.getD 1 "r64")
      pure s!"{mn}{suffix w} %cl, {s}, {d}"
    | _ => do pure s!"{mn}{suffix w} {← att ops}"
  pure { g with lines := g.lines.push line }

/-- A program of `K` instances of `key` and the start-state needs. -/
def genProgram (key : String) (K : Nat) : Rng (String × Needs) := do
  let parts := key.splitOn " "
  let mn := parts.headD ""
  let ops := (parts.getD 3 "").splitOn ","
  let mut free := r64s
  let mut needs : Needs := {}
  if ops.any (·.startsWith "m[reg") then
    let b ← pickL free; free := free.erase b
    let x ← pickL free; free := free.erase x
    needs := { needs with base := some b, idx := some x }
  if mn == "call" && ops == ["r64"] then
    let t ← pickL free; free := free.erase t
    needs := { needs with target := some t }
  -- `%cl` counts are read from rcx: keep rcx out of the reserved set (it is never reserved above
  -- unless chosen as base/index; then the count is the pointer's low byte, which is fine)
  if mn == "ret" then needs := { needs with rets := K }
  if key.contains "got-after" then needs := { needs with got := true }
  let mut g : Gen := { needs, free }
  for i in List.range K do g ← instance1 key i g
  let body := "\n".intercalate (g.lines.toList.map ("  " ++ ·))
  pure (s!"start:\n{body}\nend:\n  nop\nF:\n  ret\n", needs)

/-! ## Start state -/

def rsp0 : Nat := 0x7ffecafee1f8
def stackLo : Nat := rsp0 - 0x800
def stackLen : Nat := 0x900
def heap : Nat := 0x7ffe00001000
def heapLen : Nat := 0x1000
def gotAddr : Nat := 0x600000
def codeStart : Nat := 0x401000

def le (n v : Nat) : List UInt8 := (List.range n).map fun i => (v >>> (8 * i)).toUInt8

def putBytes (m : DataMem) (a : Nat) (bs : List UInt8) : DataMem :=
  (bs.zip (List.range bs.length)).foldl (fun m (b, i) => m.insert (BitVec.ofNat 64 (a + i)) b) m

def regOf (n : String) : Reg64 :=
  match n with
  | "rax" => .rax | "rbx" => .rbx | "rcx" => .rcx | "rdx" => .rdx | "rsi" => .rsi | "rdi" => .rdi
  | "rbp" => .rbp | "rsp" => .rsp | "r8" => .r8 | "r9" => .r9 | "r10" => .r10 | "r11" => .r11
  | "r12" => .r12 | "r13" => .r13 | "r14" => .r14 | _ => .r15

/-- The start state for a generated program; `lbl` gives label addresses of the laid-out program. -/
def startState (needs : Needs) (lbl : String → Nat) : Rng (MachineState × List (BitVec 64)) := do
  let mut regs : Reg64s := {}
  for r in allReg64 do regs := regs.set64 r (BitVec.ofNat 64 (← randWord))
  regs := regs.set64 .rsp (BitVec.ofNat 64 rsp0)
  if let some b := needs.base then regs := regs.set64 (regOf b) (BitVec.ofNat 64 (heap + 0x800))
  if let some x := needs.idx then regs := regs.set64 (regOf x) (BitVec.ofNat 64 (← below 0x100))
  if let some t := needs.target then regs := regs.set64 (regOf t) (BitVec.ofNat 64 (lbl "F"))
  for (r, v) in needs.regVals do regs := regs.set64 (regOf r) (BitVec.ofNat 64 v)
  let mut z : RegZmms := {}
  for i in List.range 32 do
    z := z.set512 (match i with
      | 0 => .mm0 | 1 => .mm1 | 2 => .mm2 | 3 => .mm3 | 4 => .mm4 | 5 => .mm5 | 6 => .mm6 | 7 => .mm7
      | 8 => .mm8 | 9 => .mm9 | 10 => .mm10 | 11 => .mm11 | 12 => .mm12 | 13 => .mm13 | 14 => .mm14
      | 15 => .mm15 | 16 => .mm16 | 17 => .mm17 | 18 => .mm18 | 19 => .mm19 | 20 => .mm20 | 21 => .mm21
      | 22 => .mm22 | 23 => .mm23 | 24 => .mm24 | 25 => .mm25 | 26 => .mm26 | 27 => .mm27 | 28 => .mm28
      | 29 => .mm29 | 30 => .mm30 | _ => .mm31) (BitVec.ofNat 512 (← bits 512))
  let fl ← (List.range 6).mapM fun _ => coin
  let status : StatusFlags := ⟨fl[0]!, fl[1]!, fl[2]!, fl[3]!, fl[4]!, fl[5]!⟩
  let status := match needs.flags with
    | some (c, z, s, o) => { status with cf := c, zf := z, sf := s, of := o }
    | none => status
  let mut dm : DataMem := ∅
  dm := putBytes dm stackLo (← bytes stackLen)
  dm := putBytes dm heap (← bytes heapLen)
  for (a, bs) in needs.memVals do dm := putBytes dm a bs
  for i in List.range needs.rets do dm := putBytes dm (rsp0 + 8 * i) (le 8 (lbl s!".Lret_{i}"))
  let mut L := (List.range stackLen).map (fun i => BitVec.ofNat 64 (stackLo + i)) ++
    (List.range heapLen).map (fun i => BitVec.ofNat 64 (heap + i))
  if needs.got then
    dm := putBytes dm gotAddr (le 8 (lbl "F"))
    L := L ++ (List.range 8).map fun i => BitVec.ofNat 64 (gotAddr + i)
  pure (⟨{ regs, zmms := z, status, df := false, dmem := dm }, Int64.ofNat (lbl "start")⟩, L)

/-! ## Running one form -/

def runWith [Host] (key : String) (hintF : Nat → Enc.Hint) (needs : Needs) (seed : UInt64)
    (choices : List String) (opts : Opts) : IO (Array Json) := do
  let enc := encodableB Enc.enc hintF
  let code : List (BitVec 64 × UInt8) := codeList Enc.enc hintF
  let labels : Labels := inferInstance
  let lbl (l : String) : Nat := (labels.label! l).toBitVec.toNat
  let ((s0, L), _) := (startState needs lbl).run (mix (seed + 77))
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

/-- All runs of one form: `nStates` random programs/start states, each under every choice source. -/
def runForm (key : String) (nStates K : Nat) (seed0 : Nat) (choices : List String) (opts : Opts) :
    IO (Array Json) := do
  let mut out : Array Json := #[]
  for i in List.range nStates do
    let seed : UInt64 := mix (seed0.toUInt64 * 1000003 + i.toUInt64 + (hash key))
    let ((src, needs), _) := (genProgram key K).run seed
    let prog ← try Kraken.X64.Parser.parse src catch e =>
      out := out.push (Json.mkObj [("form", key), ("seed", toString seed), ("error", s!"parse: {e}"), ("src", src)]); continue
    let hintF : Nat → Enc.Hint := fun _ => {}
    let got : Label → Option Int64 := fun _ => some (Int64.ofNat gotAddr)
    match fixSizes prog codeStart hintF got (prog.toArray.map fun _ => 4) with
    | .error e => out := out.push (Json.mkObj [("form", key), ("seed", toString seed), ("error", s!"layout: {e}"), ("src", src)])
    | .ok sizes =>
      match mkHost prog codeStart sizes got with
      | .error e => out := out.push (Json.mkObj [("form", key), ("seed", toString seed), ("error", s!"host: {e}")])
      | .ok h =>
        let r ← @runWith h key hintF needs seed choices opts
        out := out ++ (r.map fun j => j.setObjVal! "src" (toJson src))
  return out

end Lockstep3.Forms
