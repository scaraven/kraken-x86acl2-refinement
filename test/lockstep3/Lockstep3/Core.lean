import Out.Main
import Kraken.X64.Parser
import Kraken.X64.PrintATT
import KrakenRefinement.Check
import KrakenRefinement.Encoder
import KrakenRefinement.Exec.Mirror
import KrakenRefinement.Exec.Straightline
import Lockstep3.Runner
import Lean.Data.Json

/-!
# Three-way lockstep core (DESIGN §5.3, M3 harness)

For every executed Kraken step from `(s, σ)` this file computes
1. Kraken's `step1` tree `Executable.step Host.exe s .done labels` and searches its leaves
   (`Check.findLeaf`/`anyFail`/`leafList`; Booleans and flags enumerated, words tried at 0,
   all-ones and every GPR and zmm value of the model successor σ', plus, for check (a) only,
   the hashes Kraken's interpreters use);
2. Kraken's executable interpreters on the same step: Kraken's own `eval` handler
   `Executable.eval.handleEffects` (resolving `undefined` with the hash of the block-start
   registers, as `eval` does) and the fuzz runner's `evalEffects` on the directive (real partial
   functions), the total mirrors `handleEffectsT`/`evalEffectsT`, and at each block start the full
   `Executable.eval` and `evalT` over the block;
3. the model: `runN n σ` with `n` the number of x86 instructions the directive encodes to (one,
   or the number of NOPs of a padding directive), from a σ that holds only the bytes R names.

Checks: (a) the interpreters' results are leaves; (b) some leaf `s'` passes the proved checkers
`checkR`, `frameB`, `sameDomB` (and `CanonSucc` is reported), so `Check.stepSim_at_of_checks`
makes the step an instance of `StepSimFor`'s conclusion; (c) eval's own leaf is reported when it
is not R-related although another leaf is (demonic `undefined`), and a step where no leaf is
R-related is a soundness-bug candidate.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Check KrakenRefinement.Exec
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace Lockstep3

/-! ## Utilities -/

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

abbrev Rng := StateM UInt64

def rnd : Rng UInt64 := modifyGet fun s => let s := s + 0x9e3779b97f4a7c15; (mix s, s)
def below (n : Nat) : Rng Nat := do pure ((← rnd).toNat % max n 1)
def bits (n : Nat) : Rng Nat := do
  let mut v := 0
  for i in List.range ((n + 63) / 64) do v := v ||| ((← rnd).toNat <<< (64 * i))
  pure (v % 2 ^ n)
def coin : Rng Bool := do pure ((← rnd) &&& 1 == 1)
def bytes (n : Nat) : Rng (List UInt8) := (List.range n).mapM fun _ => do pure (← rnd).toUInt8
def pickL {α} [Inhabited α] (l : List α) : Rng α := do pure (l[← below l.length]!)

/-! ## Choice sources (as `satisfiability/Lockstep.lean`; the model's undefined flags come from
`undefined_nat`, so every source varies `.nat`) -/

def onesChoice : ChoiceSource where
  α := Unit
  nextState _ _ := ()
  choose p _ :=
    match p with
    | .bool => true
    | .bit => 1
    | .int => -1
    | .nat => 2 ^ 64 - 1
    | .string => ""
    | .fin _ => 0
    | .bitvector n => BitVec.allOnes n

def randChoice : ChoiceSource where
  α := UInt64
  nextState _ s := s + 0x9e3779b97f4a7c15
  choose p s :=
    let w (i : Nat) : Nat := (mix (s + 0x632be59bd9b4e019 * (i.toUInt64 + 1))).toNat
    match p with
    | .bool => w 0 % 2 == 1
    | .bit => BitVec.ofNat 1 (w 0)
    | .int => Int.ofNat (w 0 % 256) - 128
    | .nat => w 0 % 256
    | .string => ""
    | .fin _ => 0
    | .bitvector n => BitVec.ofNat n ((List.range ((n + 63) / 64)).foldl (fun a i => a ||| (w i <<< (64 * i))) 0)

def runChoice {β} (name : String) (seed : UInt64) (k : ∀ [SailChoice], SailChoice.src.α → IO β) : IO β :=
  match name with
  | "trivial" => letI : SailChoice := ⟨trivialChoiceSource⟩; k ()
  | "ones" => letI : SailChoice := ⟨onesChoice⟩; k ()
  | _ => letI : SailChoice := ⟨randChoice⟩; k seed

/-! ## Form keys (the same function as `test/census/Census.lean`'s `formKey`) -/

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

def formKey : Instr → String
  | .regular aw w op =>
    let (n, os) := opK op
    s!"{n} a{aw.bits} w{w.bits} {",".intercalate os}"
  | .avx _ _ _ => "avx"

def directiveForm : Directive → String
  | .instr i => formKey i
  | .label _ => "label"
  | _ => "data"

/-! ## Layout from the encoder -/

/-- Layout with the given sizes (an instruction's size is at least 1, as `Layout` requires;
the harness rejects a size-0 instruction before building it). -/
@[instance_reducible] def mkLayout (start : Nat) (sizes : Array Nat) : Layout where
  start := Int64.ofNat start
  instrSize i := max 1 (sizes.getD i 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

/-- Iterate `size k := length of Enc.encodeAt at addr k` to a fixed point (branch offsets and
padding depend on addresses). `init` gives the first guess. -/
def fixSizes (prog : Program) (start : Nat) (hint : Nat → Enc.Hint) (got : Label → Int64)
    (init : Array Nat) : Except String (Array Nat) := do
  let mut sizes := init
  for _ in List.range 30 do
    let exe := (mkLayout start sizes).apply prog
    let L := Executable.labels exe got
    let mut addr := start
    let mut next : Array Nat := #[]
    for (d, k) in prog.zip (List.range prog.length) do
      let n ← match d with
        | .instr i => match Enc.encodeAt L (Int64.ofNat addr) (hint k) i with
          | some bs => pure bs.length
          | none => throw s!"directive {k}: {Kraken.X64.ATT.directive d}: not encodable"
        | .label _ => pure 0
        | .byteArray a => pure a.size
        | .word b _ => pure b
      next := next.push n
      addr := addr + n
    if next == sizes then return sizes
    sizes := next
  throw "layout did not reach a fixed point in 30 iterations"

/-- The `Host` of a program, layout and GOT table. `addr_determines_offset` comes from
`addrDeterminesOffset_of_lt` (Exec/Straightline.lean): the image must end below `2^64`. -/
def mkHost (prog : Program) (start : Nat) (sizes : Array Nat) (got : Label → Int64) :
    Except String Host := do
  for (d, k) in prog.zip (List.range prog.length) do
    if let .instr _ := d then
      if sizes.getD k 0 == 0 then throw s!"directive {k} is an instruction of size 0 (issue I-2)"
  let layout := mkLayout start sizes
  let exe := layout.apply prog
  if h : exe.startAddr.toBitVec.toNat + exe.sizeBefore exe.program.length < 2 ^ 64 then
    return { prog, layout, gotSlot := got, addr_determines_offset := addrDeterminesOffset_of_lt exe h }
  else throw "image reaches 2^64"

/-! ## The model state σ₀ = `userState` plus the values R names -/

section X
variable [SailChoice]

def gprSet (m : Std.ExtDHashMap Register RegisterType) (r : Reg64) (v : BitVec 64) :
    Std.ExtDHashMap Register RegisterType :=
  match r with
  | .rax => m.insert .rax v | .rbx => m.insert .rbx v | .rcx => m.insert .rcx v
  | .rdx => m.insert .rdx v | .rsi => m.insert .rsi v | .rdi => m.insert .rdi v
  | .rsp => m.insert .rsp v | .rbp => m.insert .rbp v | .r8 => m.insert .r8 v
  | .r9 => m.insert .r9 v | .r10 => m.insert .r10 v | .r11 => m.insert .r11 v
  | .r12 => m.insert .r12 v | .r13 => m.insert .r13 v | .r14 => m.insert .r14 v
  | .r15 => m.insert .r15 v

def rflagsOf (d : MachineData) : BitVec 32 :=
  let f : BitVec 32 := 0x202
  let set (f : BitVec 32) (i : Nat) (b : Bool) : BitVec 32 := if b then f ||| (1#32 <<< i) else f
  let f := set f 0 d.status.cf
  let f := set f 2 d.status.pf
  let f := set f 4 d.status.af
  let f := set f 6 d.status.zf
  let f := set f 7 d.status.sf
  let f := set f 11 d.status.of
  set f 10 d.df

/-- `userState c` (Statement/UserInit.lean) with the GPRs, zmms, flags and rip of `s`, the
instruction bytes `cl` and the data-memory bytes of `s` (keys `L`). Nothing else: data
directives outside `dmem` are not loaded (DESIGN §5.3). -/
def buildσ (cl : List (BitVec 64 × UInt8)) (L : List (BitVec 64)) (s : MachineState)
    (c : SailChoice.src.α) : XState :=
  let u := userState c
  let regs := allReg64.foldl (fun m r => gprSet m r (s.data.regs.get64 r)) u.regs
  let regs := regs.insert .zmms (zmmVec s.data.zmms)
  let regs := regs.insert .rflags (rflagsOf s.data)
  let regs := regs.insert .rip s.pc.toBitVec
  let mem := cl.foldl (fun m (a, b) => m.insert (memKey a) b.toBitVec) u.mem
  let mem := L.foldl (fun m a => match s.data.dmem[a]? with
    | some b => m.insert (memKey a) b.toBitVec | none => m) mem
  { u with regs, mem }

def xgpr (σ : XState) (r : Reg64) : Option (BitVec 64) := gprGet? σ.regs r
def xrip (σ : XState) : Option Nat := (σ.regs.get? .rip).map (·.toNat)
def xflags (σ : XState) : Option (BitVec 32) := σ.regs.get? .rflags

def showErr : Sail.Error exception → String
  | .User (.Emsg m) => s!"model exception: {m}"
  | e => e.print

/-- `runN n σ` (Statement/Defs.lean) itself; on failure, the first failing step's message. -/
def runModel (n : Nat) (σ : XState) : Except String XState :=
  match runN n σ with
  | some σ' => .ok σ'
  | none => Id.run do
    let mut τ := σ
    for i in List.range n do
      match (x86_fetch_decode_execute ()).run τ with
      | .ok _ τ' => τ := τ'
      | .error e _ => return .error s!"model step {i + 1} of {n} at rip {(xrip τ).map hex}: {showErr e}"
    return .error "runN none but every step succeeded (impossible)"

/-- Cheap prefilter for the R search: GPRs, flags and pc only. -/
def coreB (s : MachineState) (σ : XState) : Bool :=
  regsAgreeB s.data σ && flagsAgreeB s.data σ && pcAgreeB s σ

/-- Names of the R clauses `s σ` violates (diagnostics only; the verdict is `checkR`). -/
def rViolations (cl : List (BitVec 64 × UInt8)) (L : List (BitVec 64)) (s : MachineState)
    (σ : XState) : List String :=
  let d := s.data
  let gp := allReg64.filterMap fun r =>
    if gprGet? σ.regs r == some (d.regs.get64 r) then none
    else some s!"R.regs.{repr r}: kraken {hex (d.regs.get64 r).toNat} model {((xgpr σ r).map (hex ·.toNat)).getD "absent"}"
  let z := if decide (σ.regs.get? .zmms = some (zmmVec d.zmms)) then [] else ["R.regs.zmms"]
  let fl := match xflags σ with
    | some f => [("cf", 0, d.status.cf), ("pf", 2, d.status.pf), ("af", 4, d.status.af),
        ("zf", 6, d.status.zf), ("sf", 7, d.status.sf), ("of", 11, d.status.of), ("df", 10, d.df)].filterMap
        fun (n, i, b) => if f.getLsbD i == b then none else some s!"R.flags.{n}: kraken {b} model {f.getLsbD i}"
    | none => ["R.flags: absent"]
  let pc := if pcAgreeB s σ then [] else [s!"R.pc: kraken {hex s.pc.toBitVec.toNat} model {(xrip σ).map hex}"]
  let mem := if memAgreeB L d.dmem σ.mem then [] else ["R.dmem"]
  let code := if codeAtB cl σ then [] else ["R.code"]
  let disj := if codeDisjointB cl d.dmem then [] else ["R.disj"]
  let mode := if userMode64B σ then [] else ["R.mode (UserMode64)"]
  gp ++ z ++ fl ++ pc ++ mem ++ code ++ disj ++ mode

end X

/-! ## Kraken states -/

def stateEq (x y : MachineState) : Bool :=
  x.pc == y.pc && x.data.regs == y.data.regs && x.data.status == y.data.status &&
    x.data.df == y.data.df && x.data.zmms == y.data.zmms && x.data.dmem == y.data.dmem

def resEq : Except String MachineState → Except String MachineState → Bool
  | .ok x, .ok y => stateEq x y
  | .error a, .error b => a == b
  | _, _ => false

def resStr : Except String MachineState → String
  | .ok x => s!"ok pc={hex x.pc.toBitVec.toNat}"
  | .error e => s!"error {e}"

def optEq : Option (MachineData × Bool) → Option (MachineData × Bool) → Bool
  | some (a, b), some (c, d) => a == c && b == d
  | none, none => true
  | _, _ => false

/-- Map every leaf of a tree (mutation self-test: a wrong Kraken step). -/
def mapLeaves (f : MachineState → MachineState) : Effects → Effects
  | .done x => .done (f x)
  | @Effects.undefined _ t k => @Effects.undefined _ t fun v => mapLeaves f (k v)
  | .require_read_access sp k => .require_read_access sp fun u => mapLeaves f (k u)
  | .require_write_access sp k => .require_write_access sp fun u => mapLeaves f (k u)
  | .require_exec_access sp k => .require_exec_access sp fun u => mapLeaves f (k u)
  | .nonmem_load d a w r => .nonmem_load d a w fun v m => mapLeaves f (r v m)
  | .nonmem_store d a v r => .nonmem_store d a v fun m => mapLeaves f (r m)
  | e => e

/-- Number of x86 instructions the bytes of a directive decode to: the NOPs of padding (the
encoder's `nops`: `n / maxLen` maximal NOPs and one more if `n % maxLen ≠ 0`), else 1. -/
def modelInstrCount (d : Directive) (size : Nat) (h : Enc.Hint) : Nat :=
  let nopsCount := size / h.nops.maxLen + (if size % h.nops.maxLen == 0 then 0 else 1)
  match d with
  | .instr (.regular _ _ (.nop _)) => nopsCount
  | .instr (.regular _ _ (.nopalign _ none)) => nopsCount
  | _ => 1

/-! ## The run -/

/-- A Kraken mutation (self-test): `flag p` flips CF in every leaf of an instruction whose form
starts with `p`; `store p` flips bit 0 of the first data byte the leaf changed; `jump p` adds 1
to the successor pc when it is not the fall-through address; `succ p` adds 1 to the successor pc
in every leaf (for `ret` to the next instruction, where `jump` changes nothing).
Model-side mutations leave Kraken's leaves alone and perturb the model's successor σ':
`mframe p` changes the byte at address 8 (outside `L` and the code), which `Frame` forbids;
`merr p` discards σ', as if the model had faulted. -/
inductive KMut
  | flag (p : String) | store (p : String) | jump (p : String) | succ (p : String)
  | mframe (p : String) | merr (p : String)

def KMut.pre : KMut → String
  | .flag p | .store p | .jump p | .succ p | .mframe p | .merr p => p

def KMut.isModel : KMut → Bool
  | .mframe _ | .merr _ => true
  | _ => false

def KMut.parse (s : String) : Option KMut :=
  match s.splitOn ":" with
  | ["flag", p] => some (.flag p) | ["store", p] => some (.store p) | ["jump", p] => some (.jump p)
  | ["succ", p] => some (.succ p) | ["mframe", p] => some (.mframe p) | ["merr", p] => some (.merr p)
  | _ => none

/-- The model-side mutations on σ' (the identity for the others). -/
def KMut.model [SailChoice] (km : KMut) (σ' : XState) : Option XState :=
  match km with
  | .mframe _ =>
    let k := memKey 8
    some { σ' with mem := σ'.mem.insert k (match σ'.mem[k]? with | some b => b ^^^ 1 | none => 0x5a) }
  | .merr _ => none
  | _ => some σ'

def KMut.apply (km : KMut) (L : List (BitVec 64)) (s : MachineState) (fall : Int64)
    (x : MachineState) : MachineState :=
  match km with
  | .flag _ => { x with data := { x.data with status := { x.data.status with cf := !x.data.status.cf } } }
  | .store _ => match L.find? (fun a => s.data.dmem[a]? != x.data.dmem[a]?) with
    | some a => match x.data.dmem[a]? with
      | some b => { x with data := { x.data with dmem := x.data.dmem.insert a (b ^^^ 1) } }
      | none => x
    | none => x
  | .jump _ => if x.pc != fall then { x with pc := x.pc + 1 } else x
  | .succ _ => { x with pc := x.pc + 1 }
  | .mframe _ | .merr _ => x

structure Opts where
  maxSteps : Nat := 100000
  stopPcs : List Nat := []
  kmut : Option KMut := none
  /-- Check the block-level `Executable.eval` (expensive on long blocks). -/
  blockEval : Bool := true
  trace : Option IO.FS.Handle := none
  /-- Called at every step before it is checked, with the hints, code list, `L`, the Kraken
  state, the directive index and the model instruction count (`test/hw` writes its hardware
  vectors from it). It does not change the run. -/
  onStep : Option (∀ [Host], (Nat → Enc.Hint) → List (BitVec 64 × UInt8) → List (BitVec 64) →
    MachineState → Nat → Nat → IO Unit) := none

structure Stats where
  ksteps : Nat := 0
  xsteps : Nat := 0
  undefSteps : Nat := 0
  leafCount : Nat := 0
  aEvalPass : Nat := 0
  aEvalFail : Nat := 0
  aEvalErr : Nat := 0
  aRunnerPass : Nat := 0
  aRunnerFail : Nat := 0
  aRunnerNone : Nat := 0
  mirrorHandleEq : Nat := 0
  mirrorHandleNe : Nat := 0
  mirrorRunnerEq : Nat := 0
  mirrorRunnerNe : Nat := 0
  blocks : Nat := 0
  blockEvalEq : Nat := 0
  blockEvalNe : Nat := 0
  blockEvalSkipped : Nat := 0
  /-- Steps where eval's handler takes a jump whose target is the fall-through address (eval
  starts a new block there too). -/
  jumpsToFall : Nat := 0
  bPass : Nat := 0
  bFail : Nat := 0
  cDemonic : Nat := 0
  canonFail : Nat := 0
  failures : Array Json := #[]
  /-- form → (steps, flag classes) -/
  forms : Std.HashMap String (Nat × Std.HashMap String Nat) := {}

def Stats.fail (st : Stats) (j : Json) : Stats := { st with failures := st.failures.push j }

def Stats.bump (st : Stats) (form cls : String) : Stats :=
  let (n, m) := st.forms.getD form (0, {})
  { st with forms := st.forms.insert form (n + 1, m.insert cls (m.getD cls 0 + 1)) }

def Stats.json (st : Stats) : Json :=
  Json.mkObj [("kraken_steps", st.ksteps), ("model_steps", st.xsteps), ("undef_steps", st.undefSteps),
    ("leaves_enumerated", st.leafCount),
    ("a_eval", Json.mkObj [("pass", st.aEvalPass), ("fail", st.aEvalFail), ("eval_error", st.aEvalErr)]),
    ("a_runner", Json.mkObj [("pass", st.aRunnerPass), ("fail", st.aRunnerFail), ("none", st.aRunnerNone)]),
    ("mirror_handleEffects", Json.mkObj [("equal", st.mirrorHandleEq), ("differ", st.mirrorHandleNe)]),
    ("mirror_evalEffects", Json.mkObj [("equal", st.mirrorRunnerEq), ("differ", st.mirrorRunnerNe)]),
    ("block_eval", Json.mkObj [("blocks", st.blocks), ("equal", st.blockEvalEq), ("differ", st.blockEvalNe),
      ("skipped", st.blockEvalSkipped), ("jumps_to_fall", st.jumpsToFall)]),
    ("b", Json.mkObj [("pass", st.bPass), ("fail", st.bFail)]),
    ("c_demonic", st.cDemonic), ("canonsucc_fail", st.canonFail),
    ("failures", Json.arr st.failures),
    ("forms", Json.mkObj (st.forms.toList.map fun (f, (n, m)) =>
      (f, Json.mkObj [("steps", n), ("classes", Json.mkObj (m.toList.map fun (c, k) => (c, toJson k)))])))]

/-- Mnemonics whose forms write status flags (for the coverage classes). -/
def flagWriters : List String :=
  ["add", "adc", "sub", "sbb", "cmp", "xor", "and", "or", "test", "inc", "dec", "neg", "shl", "shr",
   "sar", "rol", "ror", "rcl", "rcr", "shld", "shrd", "imul", "imul1", "mul", "bt", "bts",
   -- flag readers (flags unchanged, so the class is the input flags)
   "jcc", "cmovcc", "setcc"]

/-- Flag class of a step for coverage: the model's CF, ZF, SF, OF after it, for a form whose
mnemonic writes or reads flags, else `-`. -/
def flagClass [SailChoice] (form : String) (σ' : XState) : String :=
  if !flagWriters.contains ((form.splitOn " ").headD "") then "-" else
  match xflags σ' with
  | some f => s!"C{f.getLsbD 0 |>.toNat}Z{f.getLsbD 6 |>.toNat}S{f.getLsbD 7 |>.toNat}O{f.getLsbD 11 |>.toNat}"
  | none => "?"

/-- The positive-size directive at `pc`: its index, the directive and its size. -/
def directiveAt [Host] (idx : Std.HashMap Int64 Nat) (pc : Int64) : Option (Nat × Directive × Nat) := do
  let k ← idx[pc]?
  let c ← Host.exe.program[k]?
  pure (k, c.directive, c.size)

/-- Eval's block from `bs`, computed step by step with Kraken's own handler (closed over `bs`,
so `undefined` is resolved with `hash bs.data.regs`), until a jump is taken (the step tree whose
`jmp` continuation is marked reaches the mark) or the program ends. -/
def evalChain [Host] (idx : Std.HashMap Int64 Nat) (bs : MachineState) (maxLen : Nat) :
    Except String MachineState := Id.run do
  let labels : Labels := inferInstance
  let mut c := bs
  for _ in List.range maxLen do
    let some (k, d, size) := directiveAt idx c.pc | return .ok c
    let lo := Host.addrOf k
    let hi := lo + Int64.ofNat size
    let marked := d.interp c.data ⟨lo, hi⟩ (fun x => .done ⟨x, hi⟩) (fun t _ => .unimplemented s!"\x00JUMP {t.toBitVec.toNat}")
    match Executable.eval.handleEffects Host.exe bs (fun _ => true) (some labels) marked with
    | .ok c' => c := c'
    | .error e =>
      if e.startsWith "\x00JUMP" then
        -- taken jump: the step tree's own leaf (the jump target)
        return Executable.eval.handleEffects Host.exe bs (fun _ => true) (some labels)
          (Executable.step Host.exe c .done labels)
      else return .error e
  return .error "evalChain: block longer than the bound"

/-- One lockstep run. Returns the statistics and the stop reason. -/
def lockstep [Host] [SailChoice] (name : String) (hints : Nat → Enc.Hint)
    (cl : List (BitVec 64 × UInt8)) (L : List (BitVec 64)) (s0 : MachineState) (ch : SailChoice.src.α)
    (o : Opts) : IO Json := do
  let labels : Labels := inferInstance
  -- index of positive-size directives by address
  let mut idx : Std.HashMap Int64 Nat := {}
  for k in List.range Host.prog.length do
    if let some c := Host.exe.program[k]? then
      if c.size > 0 then idx := idx.insert (Host.addrOf k) k
  let σ0 := buildσ cl L s0 ch
  let r0 := checkR cl L s0 σ0
  let r0v := if r0 then [] else rViolations cl L s0 σ0
  let mut st : Stats := {}
  let mut s := s0
  let mut σ := σ0
  let mut bs := s0
  let mut atBlockStart := true
  let mut stop := "max_steps"
  let mut detail : Json := Json.null
  let fixedW : List Nat := [0, 2 ^ 64 - 1]
  if !r0 then
    return Json.mkObj [("prog", name), ("R0", false), ("R0_violations", toJson r0v)]
  while st.ksteps < o.maxSteps do
    if o.stopPcs.contains s.pc.toBitVec.toNat then stop := "stop pc reached"; break
    let some (k, d, size) := directiveAt idx s.pc
      | stop := s!"no directive of positive size at pc {hex s.pc.toBitVec.toNat} (left the program)"; break
    let text := Kraken.X64.ATT.directive d
    let form := directiveForm d
    let lo := Host.addrOf k
    let fall := lo + Int64.ofNat size
    let es0 := Executable.step Host.exe s .done labels
    let mutHere := match o.kmut with | some km => form.startsWith km.pre | none => false
    let es := match o.kmut with
      | some km => if mutHere && !km.isModel then mapLeaves (km.apply L s fall) es0 else es0
      | none => es0
    -- does eval's handler (resolving with `hash bs.data.regs`) take a jump here? Eval starts a
    -- new block after every taken jump, also one to the fall-through address
    let jumped : Bool :=
      match Executable.eval.handleEffects Host.exe bs (fun _ => true) (some labels)
          (d.interp s.data ⟨lo, fall⟩ (fun x => .done ⟨x, fall⟩) (fun _ _ => .unimplemented "\x00JUMP")) with
      | .error e => e.startsWith "\x00JUMP"
      | .ok _ => false
    -- the model
    let n := modelInstrCount d size (hints k)
    if let some f := o.onStep then f hints cl L s k n
    let xr := runModel n σ
    let σ'? := match xr with | .ok τ => some τ | .error _ => none
    let σ'? := match o.kmut, σ'? with
      | some km, some τ => if mutHere then km.model τ else some τ
      | _, x => x
    let regW : List Nat := match σ'? with
      | some τ => (allReg64.filterMap fun r => (xgpr τ r).map (·.toNat)) ++
          ((τ.regs.get? .zmms).map fun (z : Vector (BitVec 512) 32) => z.toList.map (·.toNat)).getD []
      | none => (allReg64.map fun r => (s.data.regs.get64 r).toNat)
    let wsR := fixedW ++ regW
    -- the interpreters' hashes (for check (a) only)
    let hEval := hash bs.data.regs
    let hRun : List UInt64 := [0, 0xFFFFFFFFFFFFFFFF, hash s.data.regs]
    let wsA := wsR ++ (hEval :: hRun).map (·.toNat)
    -- Kraken failure reachable: step1 is False here
    if anyFail wsA es then
      let msg := match handleEffectsT (hashResolver bs) .ok es with
        | .error e => e | .ok _ => "(a failure leaf under another resolution)"
      stop := "kraken step1 false (a failure leaf is reachable)"
      detail := Json.mkObj [("step", st.ksteps), ("pc", hex lo.toBitVec.toNat), ("instr", text), ("kraken", msg),
        ("model", match xr with | .ok _ => "ok" | .error e => e)]
      break
    let undef : Bool := (leafList fixedW es).length > 1
    if undef then st := { st with undefSteps := st.undefSteps + 1 }
    st := { st with leafCount := st.leafCount + (leafList fixedW es).length }
    -- (2) Kraken's interpreters on this step, and (a)
    if o.kmut.isNone then
      let hK := Executable.eval.handleEffects Host.exe bs (fun _ => true) (some labels) es
      let hM := handleEffectsT (hashResolver bs) .ok es
      st := if resEq hK hM then { st with mirrorHandleEq := st.mirrorHandleEq + 1 }
        else ({ st with mirrorHandleNe := st.mirrorHandleNe + 1 }).fail (Json.mkObj [("kind", "mirror handleEffectsT"), ("step", st.ksteps), ("instr", text)])
      match hK with
      | .ok x =>
        if (findLeaf wsA (fun y => stateEq y x) es).isSome then st := { st with aEvalPass := st.aEvalPass + 1 }
        else st := ({ st with aEvalFail := st.aEvalFail + 1 }).fail (Json.mkObj [("kind", "(a) eval leaf not a step1 leaf"), ("step", st.ksteps), ("instr", text)])
      | .error _ => st := { st with aEvalErr := st.aEvalErr + 1 }
      for h in hRun do
        let tree := d.interp s.data ⟨lo, fall⟩ (fun x => .done ⟨x, fall⟩) (fun _ _ => .unimplemented "jump")
        let rK := runnerEvalEffects h false tree
        let rM := evalEffectsT h false tree
        st := if optEq rK rM then { st with mirrorRunnerEq := st.mirrorRunnerEq + 1 }
          else ({ st with mirrorRunnerNe := st.mirrorRunnerNe + 1 }).fail (Json.mkObj [("kind", "mirror evalEffectsT"), ("step", st.ksteps), ("instr", text)])
        match rK with
        | some (d', _) =>
          let x : MachineState := ⟨d', fall⟩
          if (findLeaf wsA (fun y => stateEq y x) es).isSome then st := { st with aRunnerPass := st.aRunnerPass + 1 }
          else st := ({ st with aRunnerFail := st.aRunnerFail + 1 }).fail (Json.mkObj [("kind", "(a) runner leaf not a step1 leaf"), ("step", st.ksteps), ("instr", text), ("hash", toString h)])
        | none => st := { st with aRunnerNone := st.aRunnerNone + 1 }
      -- block level: the real `Executable.eval` from the block start vs `evalT` vs the chain
      if atBlockStart && o.blockEval then
        st := { st with blocks := st.blocks + 1 }
        let untilF := fun t : MachineState => !stateEq t bs
        let rT := evalT 2 Host.exe bs untilF (some labels)
        match rT with
        | .error e =>
          if e == outOfFuel then st := { st with blockEvalSkipped := st.blockEvalSkipped + 1 }
          else
            let rE := Executable.eval Host.exe bs untilF (some labels)
            let rC := evalChain idx bs (Host.prog.length + 1)
            st := if resEq rE rT && resEq rE rC then { st with blockEvalEq := st.blockEvalEq + 1 }
              else ({ st with blockEvalNe := st.blockEvalNe + 1 }).fail (Json.mkObj [("kind", "block eval"), ("step", st.ksteps),
                  ("eval", resStr rE), ("evalT", resStr rT), ("chain", resStr rC)])
        | .ok _ =>
          let rE := Executable.eval Host.exe bs untilF (some labels)
          let rC := evalChain idx bs (Host.prog.length + 1)
          st := if resEq rE rT && resEq rE rC then { st with blockEvalEq := st.blockEvalEq + 1 }
            else ({ st with blockEvalNe := st.blockEvalNe + 1 }).fail (Json.mkObj [("kind", "block eval"), ("step", st.ksteps),
                ("eval", resStr rE), ("evalT", resStr rT), ("chain", resStr rC)])
    -- the model must have stepped
    let some σ' := σ'?
      | let cs := (leafList fixedW es).all fun x => decide (CanonSucc x)
        stop := if cs then "model error where Kraken steps (soundness-bug candidate)"
          else "model error and CanonSucc fails (excluded by step1C)"
        detail := Json.mkObj [("step", st.ksteps), ("pc", hex lo.toBitVec.toNat), ("instr", text),
          ("model", match xr with | .error e => e | .ok _ => "(model result discarded by a mutation)"),
          ("canonsucc_all_leaves", cs)]
        -- no successor model state at all: a (b) failure (no R-related leaf can exist)
        if cs then
          st := ({ st with bFail := st.bFail + 1 }).fail (Json.mkObj [("kind", "(b) model error where Kraken steps"),
            ("step", st.ksteps), ("pc", hex lo.toBitVec.toNat), ("instr", text), ("form", form), ("model_n", n)])
        break
    -- (b) a leaf related to σ' by the proved checkers
    let frame := frameB L s σ σ'
    let found := findLeaf wsR (fun x => coreB x σ' && checkR cl L x σ' && sameDomB L s x) es
    let cls := flagClass form σ'
    st := { st with ksteps := st.ksteps + 1, xsteps := st.xsteps + n }
    st := st.bump form cls
    match found with
    | some s' =>
      if !frame then
        st := ({ st with bFail := st.bFail + 1 }).fail (Json.mkObj [("kind", "(b) Frame fails"),
          ("step", st.ksteps), ("pc", hex lo.toBitVec.toNat), ("instr", text)])
        stop := "Frame fails"; break
      st := { st with bPass := st.bPass + 1 }
      if !decide (CanonSucc s') then st := { st with canonFail := st.canonFail + 1 }
      -- (c) eval's own leaf
      if o.kmut.isNone then
        match handleEffectsT (hashResolver bs) .ok es with
        | .ok x => if !(checkR cl L x σ' && sameDomB L s x) then st := { st with cDemonic := st.cDemonic + 1 }
        | .error _ => pure ()
      if let some h := o.trace then
        h.putStrLn (Json.mkObj [("step", st.ksteps), ("pc", hex lo.toBitVec.toNat), ("instr", text), ("n", n),
          ("undef", undef)]).compress
      if jumped && s'.pc == fall then st := { st with jumpsToFall := st.jumpsToFall + 1 }
      atBlockStart := jumped || s'.pc != fall
      if atBlockStart then bs := s'
      s := s'
      σ := σ'
    | none =>
      -- no leaf: soundness-bug candidate; report the probe leaf with the fewest violations
      let leaves := leafList wsR es
      let best := leaves.foldl (fun (b : Option (MachineState × List String)) x =>
        let v := rViolations cl L x σ' ++ (if sameDomB L s x then [] else ["SameDom"])
        match b with
        | some (_, vb) => if v.length < vb.length then some (x, v) else b
        | none => some (x, v)) none
      st := ({ st with bFail := st.bFail + 1 }).fail (Json.mkObj [("kind", "(b) NO leaf R-related"),
        ("step", st.ksteps), ("pc", hex lo.toBitVec.toNat), ("instr", text), ("form", form), ("model_n", n),
        ("leaves_tried", leaves.length), ("best_leaf_violations", toJson ((best.map (fun (p : MachineState × List String) => p.2)).getD []))])
      stop := "no leaf R-related (soundness-bug candidate or mutation caught)"; break
  return Json.mkObj [("prog", name), ("R0", r0), ("stop", stop), ("detail", detail),
    ("final_pc", hex s.pc.toBitVec.toNat), ("final_rax", hex (s.data.regs.get64 .rax).toNat),
    ("dmem_keys", L.length), ("sigma0_mem_keys", σ0.mem.size), ("stats", st.json)]

end Lockstep3
