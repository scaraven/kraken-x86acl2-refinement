/-
x86isa side of the satisfiability harness.

Run inside a copy of sail-x86-from-acl2/lean (v4.29.0, `Out` built):
  lake env lean --run XDriver.lean serve <code.bin> <layout.txt> <kinds.txt>

It owns the x86isa state σ and answers one request per line:
  INIT <kraken state json>
      builds σ from the Kraken state s (the witness construction below), then runs the
      decidable checker `checkR` on (s, σ) and prints every violated clause.
  ADV <json {target, state, mask, min, max}>
      runs `x86_fetch_decode_execute` until RIP = target (at least `min`, at most `max` times),
      requiring `.ok` and ms/fault clear after every step, then checks R against the Kraken
      state with the fields in `mask` treated as wildcards. Prints the violations, the x86isa
      values of the masked and violated fields, and the "resolved" Kraken state (the Kraken
      state with those fields replaced by σ's values) from which the orchestrator continues.

The relation checked is the sketch of CONTEXT.md:
  RegsAgree, FlagsAgree (bits 0,2,4,6,7,11 and DF = bit 10), PcAgree (rip = pc, pc canonical),
  MemAgree (pointwise: every dmem byte at memKey a, a canonical; every instruction byte at
  memKey a, a ∉ dom dmem, a canonical; data directives unconstrained), UserMode64.
-/
import Out
import Lean.Data.Json
open Lean Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register

abbrev St := SequentialState RegisterType trivialChoiceSource

namespace XDriver

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def parseHex (s : String) : Except String Nat := do
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  s.foldl (fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c ∧ c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
      else throw s!"bad hex digit {c}"
    pure (a * 16 + d)) (pure 0)

def getHex (j : Json) : Except String Nat := do parseHex (← j.getStr?)

/-- A Kraken state as the Kraken driver serialises it. Registers in Kraken's order
(rax rbx rcx rdx rsi rdi rsp rbp r8 … r15); flags cf pf af zf sf of. -/
structure KState where
  pc : Nat
  regs : Array Nat
  zmm : Array Nat
  flags : Array Bool
  df : Bool
  mem : Array (Nat × Nat)

def KState.ofJson (j : Json) : Except String KState := do
  let pc ← getHex (← j.getObjVal? "pc")
  let regs ← (← (← j.getObjVal? "regs").getArr?).mapM getHex
  let zmm ← (← (← j.getObjVal? "zmm").getArr?).mapM getHex
  let flags ← (← (← j.getObjVal? "flags").getArr?).mapM (·.getBool?)
  let df ← (← j.getObjVal? "df").getBool?
  let mem ← (← (← j.getObjVal? "mem").getArr?).mapM fun e => do
    let a ← getHex (← e.getArrVal? 0); let v ← (← e.getArrVal? 1).getNat?; pure (a, v)
  unless regs.size = 16 ∧ zmm.size = 32 ∧ flags.size = 6 do throw "bad state shape"
  pure { pc, regs, zmm, flags, df, mem }

def KState.toJson (s : KState) : Json :=
  Json.mkObj [("pc", hex s.pc), ("regs", Json.arr (s.regs.map (Json.str ∘ hex))),
    ("zmm", Json.arr (s.zmm.map (Json.str ∘ hex))), ("flags", Json.arr (s.flags.map Json.bool)),
    ("df", Json.bool s.df),
    ("mem", Json.arr (s.mem.map fun (a, v) => Json.arr #[Json.str (hex a), Json.num v]))]

def regNames : Array String :=
  #["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
def flagNames : Array String := #["cf", "pf", "af", "zf", "sf", "of"]
/-- RFLAGS bit of Kraken's flag number `i`. -/
def flagBits : Array Nat := #[0, 2, 4, 6, 7, 11]

/-- Run a model action on σ without keeping the new state. -/
def peek {α} (σ : St) (m : SailM α) : Option α :=
  match m.run σ with
  | .ok a _ => some a
  | .error _ _ => none

def gpr (σ : St) (i : Nat) : Nat :=
  let r : SailM (BitVec 64) := match i with
    | 0 => readReg Register.rax | 1 => readReg Register.rbx | 2 => readReg Register.rcx
    | 3 => readReg Register.rdx | 4 => readReg Register.rsi | 5 => readReg Register.rdi
    | 6 => readReg Register.rsp | 7 => readReg Register.rbp | 8 => readReg Register.r8
    | 9 => readReg Register.r9 | 10 => readReg Register.r10 | 11 => readReg Register.r11
    | 12 => readReg Register.r12 | 13 => readReg Register.r13 | 14 => readReg Register.r14
    | _ => readReg Register.r15
  ((peek σ r).map (·.toNat)).getD 0

def writeGpr (i : Nat) (v : Nat) : SailM Unit :=
  match i with
  | 0 => writeReg Register.rax (BitVec.ofNat 64 v)
  | 1 => writeReg Register.rbx (BitVec.ofNat 64 v)
  | 2 => writeReg Register.rcx (BitVec.ofNat 64 v)
  | 3 => writeReg Register.rdx (BitVec.ofNat 64 v)
  | 4 => writeReg Register.rsi (BitVec.ofNat 64 v)
  | 5 => writeReg Register.rdi (BitVec.ofNat 64 v)
  | 6 => writeReg Register.rsp (BitVec.ofNat 64 v)
  | 7 => writeReg Register.rbp (BitVec.ofNat 64 v)
  | 8 => writeReg Register.r8 (BitVec.ofNat 64 v)
  | 9 => writeReg Register.r9 (BitVec.ofNat 64 v)
  | 10 => writeReg Register.r10 (BitVec.ofNat 64 v)
  | 11 => writeReg Register.r11 (BitVec.ofNat 64 v)
  | 12 => writeReg Register.r12 (BitVec.ofNat 64 v)
  | 13 => writeReg Register.r13 (BitVec.ofNat 64 v)
  | 14 => writeReg Register.r14 (BitVec.ofNat 64 v)
  | _ => writeReg Register.r15 (BitVec.ofNat 64 v)

def zmmOf (σ : St) (i : Nat) : Nat :=
  ((peek σ (readReg Register.zmms)).map fun v => (v[i]!).toNat).getD 0
def rflagsOf (σ : St) : Nat := ((peek σ (readReg Register.rflags)).map (·.toNat)).getD 0
def ripOf (σ : St) : Nat := ((peek σ (readReg Register.rip)).map (·.toNat)).getD 0
def boolReg (σ : St) (r : Register) (h : RegisterType r = Bool) : Option Bool :=
  peek σ (do let v ← readReg r; pure (cast h v))

def canonical (a : Nat) : Bool := a < 2 ^ 47 || (2 ^ 64 - 2 ^ 47 ≤ a && a < 2 ^ 64)
/-- x86isa's app-view memory key of linear address `a`: the low 48 bits, zero-extended
(`rvm08`/`wvm08` in `ApplicationLevelMemory.lean`). -/
def memKey (a : Nat) : Nat := a % 2 ^ 48
def memAt (σ : St) (a : Nat) : Option Nat := (σ.mem.get? (memKey a)).map (·.toNat)

/-- Layout facts from the assembler: start address, per-directive addresses, sizes and kinds,
and the assembled bytes. -/
structure Code where
  start : Nat
  bytes : ByteArray
  /-- (address, byte) for every byte of an instruction directive. -/
  instrBytes : Array (Nat × Nat)
  /-- (address, byte) for every byte of a data directive. -/
  dataBytes : Array (Nat × Nat)

def UserMode64 (σ : St) : List String :=
  let b (n : String) (r : Register) (h : RegisterType r = Bool) (want : Bool) :=
    if boolReg σ r h == some want then [] else [s!"UserMode64.{n}"]
  let cr4 := ((peek σ (readReg Register.ctrs)).map fun v => (v[4]!).toNat).getD 0
  let fl := rflagsOf σ
  b "app_view" .app_view rfl true ++ b "ms_reg" .ms_reg rfl false ++
  b "fault_reg" .fault_reg rfl false ++ b "handle_exceptions" .handle_exceptions rfl false ++
  b "enable_peripherals" .enable_peripherals rfl false ++
  b "inhibit_interrupts_one_instruction" .inhibit_interrupts_one_instruction rfl false ++
  (if peek σ (n64_bit_modep ()) == some true then [] else ["UserMode64.64-bit-mode"]) ++
  (if cr4 &&& 0x600 == 0x600 then [] else ["UserMode64.CR4"]) ++
  (if fl.testBit 1 then [] else ["UserMode64.rflags.bit1"]) ++
  (if fl.testBit 8 then ["UserMode64.rflags.TF"] else []) ++
  (if fl.testBit 18 then ["UserMode64.rflags.AC"] else [])

/-- The decidable relation, with every violated clause named. Fields named in `mask` are
wildcards (Kraken leaves them `undefined`). -/
def checkR (code : Code) (s : KState) (σ : St) (mask : List String) : List String := Id.run do
  let mut v : List String := []
  -- RegsAgree
  for i in List.range 16 do
    if !(mask.contains regNames[i]!) && gpr σ i != s.regs[i]! then
      v := v ++ [s!"RegsAgree.{regNames[i]!}: kraken {hex s.regs[i]!} x86 {hex (gpr σ i)}"]
  for i in List.range 32 do
    if !(mask.contains s!"zmm{i}") && zmmOf σ i != s.zmm[i]! then
      v := v ++ [s!"RegsAgree.zmm{i}: kraken {hex s.zmm[i]!} x86 {hex (zmmOf σ i)}"]
  -- FlagsAgree
  let fl := rflagsOf σ
  for i in List.range 6 do
    if !(mask.contains flagNames[i]!) && fl.testBit flagBits[i]! != s.flags[i]! then
      v := v ++ [s!"FlagsAgree.{flagNames[i]!}: kraken {s.flags[i]!} x86 {fl.testBit flagBits[i]!}"]
  if !(mask.contains "df") && fl.testBit 10 != s.df then
    v := v ++ [s!"FlagsAgree.df: kraken {s.df} x86 {fl.testBit 10}"]
  -- PcAgree
  if !(mask.contains "pc") && ripOf σ != s.pc then
    v := v ++ [s!"PcAgree.rip: kraken {hex s.pc} x86 {hex (ripOf σ)}"]
  if !canonical s.pc then v := v ++ [s!"PcAgree.canonical {hex s.pc}"]
  -- MemAgree, data part
  let dom : Std.HashSet Nat := s.mem.foldl (fun h (a, _) => h.insert a) {}
  for (a, b) in s.mem do
    if !canonical a then v := v ++ [s!"MemAgree.data.canonical {hex a}"]
    if !(mask.contains s!"mem:{hex a}") && memAt σ a != some b then
      v := v ++ [s!"MemAgree.data {hex a}: kraken {b} x86 {memAt σ a}"]
  -- MemAgree, code part
  for (a, b) in code.instrBytes do
    if !canonical a then v := v ++ [s!"MemAgree.code.canonical {hex a}"]
    if dom.contains a then v := v ++ [s!"MemAgree.code.disjoint {hex a}"]
    if memAt σ a != some b then v := v ++ [s!"MemAgree.code {hex a}: want {b} x86 {memAt σ a}"]
  return v ++ UserMode64 σ

/-- The Kraken state with field `f` replaced by σ's value. -/
def resolveField (σ : St) (s : KState) (f : String) : KState :=
  if let some i := regNames.idxOf? f then
    { s with regs := s.regs.set! i (gpr σ i) }
  else if let some i := flagNames.idxOf? f then
    { s with flags := s.flags.set! i ((rflagsOf σ).testBit flagBits[i]!) }
  else if f == "df" then { s with df := (rflagsOf σ).testBit 10 }
  else if f.startsWith "zmm" then
    let i := (f.drop 3).toString.toNat!
    { s with zmm := s.zmm.set! i (zmmOf σ i) }
  else if f.startsWith "mem:" then
    match parseHex (f.drop 4).toString with
    | .ok a => { s with mem := s.mem.map fun (a', b) => if a' == a then (a', (memAt σ a).getD b) else (a', b) }
    | .error _ => s
  else s

/-- The field a violation message is about (the inverse of the messages of `checkR`). -/
def fieldOf (msg : String) : Option String :=
  if msg.startsWith "RegsAgree." then some (((msg.drop 10).takeWhile (· != ':')).toString)
  else if msg.startsWith "FlagsAgree." then some (((msg.drop 11).takeWhile (· != ':')).toString)
  else if msg.startsWith "MemAgree.data 0x" then
    some ("mem:" ++ ((msg.drop 14).takeWhile (· != ':')).toString)
  else none


/-- Negative controls for the checker: each mutation of σ (or of s) must be reported, under the
expected clause name. Returns (mutation, detected?, violations). -/
def negTests (code : Code) (s : KState) (σ : St) : List (String × Bool × List String) :=
  let modR (m : SailM Unit) : St := match m.run σ with | .ok _ σ' => σ' | .error _ _ => σ
  let a0 := (s.mem[0]!).1
  let i0 := (code.instrBytes[0]!).1
  let flip (bit : Nat) : SailM Unit := do
    let f ← readReg rflags; writeReg rflags (f ^^^ BitVec.ofNat 32 (1 <<< bit))
  let cases : List (String × String × KState × St) := [
    ("rax+1", "RegsAgree.rax", s, modR (do let v ← readReg Register.rax; writeReg Register.rax (v + 1))),
    ("r15 bit63", "RegsAgree.r15", s, modR (do let v ← readReg Register.r15; writeReg Register.r15 (v ^^^ 1#64 <<< 63))),
    ("zmm7 bit300", "RegsAgree.zmm7", s, modR (do
        let v ← readReg Register.zmms; writeReg Register.zmms (v.set! 7 (v[7]! ^^^ (1#512 <<< 300))))),
    ("zmm31 bit511", "RegsAgree.zmm31", s, modR (do
        let v ← readReg Register.zmms; writeReg Register.zmms (v.set! 31 (v[31]! ^^^ (1#512 <<< 511))))),
    ("cf", "FlagsAgree.cf", s, modR (flip 0)), ("pf", "FlagsAgree.pf", s, modR (flip 2)),
    ("af", "FlagsAgree.af", s, modR (flip 4)), ("zf", "FlagsAgree.zf", s, modR (flip 6)),
    ("sf", "FlagsAgree.sf", s, modR (flip 7)), ("of", "FlagsAgree.of", s, modR (flip 11)),
    ("df", "FlagsAgree.df", s, modR (flip 10)),
    ("rip+1", "PcAgree.rip", s, modR (do let v ← readReg Register.rip; writeReg Register.rip (v + 1))),
    ("dmem byte changed", "MemAgree.data", s, { σ with mem := σ.mem.insert (memKey a0) (BitVec.ofNat 8 ((s.mem[0]!).2 + 1)) }),
    ("dmem byte missing", "MemAgree.data", s, { σ with mem := σ.mem.erase (memKey a0) }),
    ("code byte changed", "MemAgree.code", s, { σ with mem := σ.mem.insert (memKey i0) (BitVec.ofNat 8 ((code.instrBytes[0]!).2 + 1)) }),
    ("code byte in dmem", "MemAgree.code.disjoint", { s with mem := s.mem.push code.instrBytes[0]! }, σ),
    ("noncanonical pc", "PcAgree.canonical", { s with pc := 2 ^ 47 }, modR (writeReg Register.rip (BitVec.ofNat 64 (2 ^ 47)))),
    ("noncanonical dmem address", "MemAgree.data.canonical", { s with mem := s.mem.push (2 ^ 47, 0) },
      { σ with mem := σ.mem.insert (memKey (2 ^ 47)) 0 }),
    ("app_view off", "UserMode64.app_view", s, modR (writeReg app_view false)),
    ("ms_reg set", "UserMode64.ms_reg", s, modR (writeReg ms_reg true)),
    ("fault_reg set", "UserMode64.fault_reg", s, modR (writeReg fault_reg true)),
    ("handle_exceptions on", "UserMode64.handle_exceptions", s, modR (writeReg handle_exceptions true)),
    ("TF set", "UserMode64.rflags.TF", s, modR (flip 8)),
    ("AC set", "UserMode64.rflags.AC", s, modR (flip 18)),
    ("rflags bit1 clear", "UserMode64.rflags.bit1", s, modR (flip 1)),
    ("CR4 cleared", "UserMode64.CR4", s, modR (do let c ← readReg ctrs; writeReg ctrs (c.set! 4 0))),
    ("EFER cleared", "UserMode64.64-bit-mode", s, modR (do let m ← readReg msrs; writeReg msrs (m.set! 0 0)))]
  cases.map fun (name, want, s', σ') =>
    let v := checkR code s' σ' []
    (name, v.any (·.startsWith want), v)

def showErr : Sail.Error exception → String
  | .User (.Emsg m) => s!"model exception: {m}"
  | e => e.print

/-- The witness σ for a Kraken state s: the documented app-view, 64-bit user-mode setup of
`Smoke.lean`, then s's registers, flags and pc, the instruction bytes at their layout
addresses, the data-directive bytes (as a loader would), and finally s's data memory. -/
def build (code : Code) (s : KState) : SailM Unit := do
  sail_model_init ()
  writeReg app_view true
  writeReg ms_reg false
  writeReg fault_reg false
  writeReg enable_peripherals false
  writeReg handle_exceptions false
  writeReg inhibit_interrupts_one_instruction false
  writeReg implicit_supervisor_access false
  writeReg rflags 0x2
  for i in List.range 16 do write_rgfi i 0
  initialise_64_bit_mode ()
  let cr := (← readReg ctrs)
  writeReg ctrs (cr.set! 4 (cr[4]! ||| 0x600))
  for i in List.range 16 do writeGpr i s.regs[i]!
  writeReg zmms (Vector.ofFn fun (i : Fin 32) => BitVec.ofNat 512 s.zmm[i]!)
  let mut fl : Nat := 0x2
  for i in List.range 6 do
    if s.flags[i]! then fl := fl ||| (1 <<< flagBits[i]!)
  if s.df then fl := fl ||| (1 <<< 10)
  writeReg rflags (BitVec.ofNat 32 fl)
  writeReg rip (BitVec.ofNat 64 s.pc)
  for (a, b) in code.instrBytes ++ code.dataBytes do
    PreSail.writeByte (memKey a) (BitVec.ofNat 8 b)
  for (a, b) in s.mem do
    PreSail.writeByte (memKey a) (BitVec.ofNat 8 b)

def readCode (binPath layoutPath kindsPath : String) : IO Code := do
  let bytes ← IO.FS.readBinFile binPath
  let ls := (← IO.FS.readFile layoutPath).splitOn "\n" |>.filter (· ≠ "")
  let kinds := (← IO.FS.readFile kindsPath).splitOn "\n" |>.filter (· ≠ "")
  let mut start := 0
  let mut sizes : Array Nat := #[]
  for l in ls do
    match l.splitOn " " with
    | ["start", h] => start ← IO.ofExcept (parseHex h)
    | ["size", _, n] => sizes := sizes.push n.toNat!
    | _ => throw (IO.userError s!"bad layout line {l}")
  let mut off := 0
  let mut ib : Array (Nat × Nat) := #[]
  let mut db : Array (Nat × Nat) := #[]
  for i in List.range sizes.size do
    let sz := sizes[i]!
    for k in List.range sz do
      let e := (start + off + k, (bytes.get! (off + k)).toNat)
      if kinds[i]! == "i" then ib := ib.push e else if kinds[i]! == "d" then db := db.push e
    off := off + sz
  unless off == bytes.size do
    throw (IO.userError s!"layout covers {off} bytes, binary has {bytes.size}")
  pure { start, bytes, instrBytes := ib, dataBytes := db }

def serve (binPath layoutPath kindsPath : String) : IO Unit := do
  let code ← readCode binPath layoutPath kindsPath
  let σref ← IO.mkRef (default : St)
  -- Under `#eval`, `IO.getStdin` is empty and `IO.println` is collected as a message, so the
  -- process's own stdin and stdout are opened directly.
  let out ← IO.FS.Handle.mk "/dev/stdout" .write
  let inp ← IO.FS.Handle.mk "/dev/stdin" .read
  let reply (j : Json) : IO Unit := do out.putStrLn j.compress; out.flush
  repeat
    let line ← inp.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    if line.startsWith "INIT " then
      let s ← IO.ofExcept (KState.ofJson (← IO.ofExcept (Json.parse (line.drop 5).toString)))
      match (build code s).run default with
      | .error e _ => reply (Json.mkObj [("error", showErr e)])
      | .ok _ σ =>
        σref.set σ
        let v := checkR code s σ []
        -- Informational: does the loader image agree with the data memory on data directives?
        let dom : Std.HashMap Nat Nat := s.mem.foldl (fun h (a, b) => h.insert a b) {}
        let loaderDiff := code.dataBytes.toList.filterMap fun (a, b) =>
          match dom.get? a with
          | some b' => if b == b' then none else some (hex a)
          | none => none
        let dataInDmem := (code.dataBytes.filter fun (a, _) => dom.contains a).size
        reply (Json.mkObj [("R", v.isEmpty), ("violations", toJson v),
          ("instr_bytes", code.instrBytes.size), ("data_bytes", code.dataBytes.size),
          ("data_bytes_in_dmem", dataInDmem), ("loader_vs_dmem_diff", toJson loaderDiff),
          ("dmem_bytes", s.mem.size), ("sigma_mem_bytes", σ.mem.size),
          ("negative_controls", toJson ((negTests code s σ).map fun (n, ok, v) =>
            Json.mkObj [("mutation", n), ("detected", ok), ("violations", toJson (v.take 3))]))])
    else if line.startsWith "ADV " then
      let j ← IO.ofExcept (Json.parse (line.drop 4).toString)
      let target ← IO.ofExcept (getHex (← IO.ofExcept (j.getObjVal? "target")))
      let s ← IO.ofExcept (KState.ofJson (← IO.ofExcept (j.getObjVal? "state")))
      let mask ← IO.ofExcept (do (← j.getObjVal? "mask").getArr?)
      let mask := mask.toList.filterMap (·.getStr?.toOption)
      let minN := (j.getObjValAs? Nat "min").toOption.getD 1
      let maxN := (j.getObjValAs? Nat "max").toOption.getD 100000
      let mut σ ← σref.get
      let mut n := 0
      let mut err : Option String := none
      while n < maxN do
        if n ≥ minN && ripOf σ == target then break
        let rip0 := ripOf σ
        match (x86_fetch_decode_execute ()).run σ with
        | .error e _ => err := some s!"x86 error at rip {hex rip0}: {showErr e}"; break
        | .ok _ σ' =>
          σ := σ'; n := n + 1
          if boolReg σ .ms_reg rfl != some false then
            err := some s!"ms_reg set after rip {hex rip0}"; break
          if boolReg σ .fault_reg rfl != some false then
            err := some s!"fault_reg set after rip {hex rip0}"; break
      if err.isNone && ripOf σ != target then
        err := some s!"bound: rip {hex (ripOf σ)} ≠ target {hex target} after {n} steps"
      σref.set σ
      let v := checkR code s σ mask
      let fields := (mask ++ v.filterMap fieldOf).eraseDups
      let resolved := fields.foldl (resolveField σ) s
      let wild := mask.map fun f => (f, toJson (match f with
        | _ => if let some i := regNames.idxOf? f then hex (gpr σ i)
               else if let some i := flagNames.idxOf? f then toString ((rflagsOf σ).testBit flagBits[i]!)
               else if f == "df" then toString ((rflagsOf σ).testBit 10)
               else "see resolved"))
      reply (Json.mkObj [("n", n), ("error", toJson err), ("violations", toJson v),
        ("wild", Json.mkObj wild), ("resolved", resolved.toJson), ("rip", hex (ripOf σ))])
    else reply (Json.mkObj [("error", "bad request")])

end XDriver

/-- `Out` already declares a top-level `main`, so this file is run with `lake env lean` and
takes its arguments from the environment: XDRV_BIN, XDRV_LAYOUT, XDRV_KINDS. -/
def xmain : IO Unit := do
  let get (n : String) : IO String := do
    let some v ← IO.getEnv n | throw (IO.userError s!"set {n}")
    pure v
  XDriver.serve (← get "XDRV_BIN") (← get "XDRV_LAYOUT") (← get "XDRV_KINDS")

#eval xmain
