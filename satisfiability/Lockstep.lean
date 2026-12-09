/-
Lockstep harness, round 2: Kraken fork 6930e39c and the vendored v4.36 x86isa model, in one
Lean process. Run from the kraken-refinement root (see README.md):

  lake env lean --run satisfiability/Lockstep.lean list
  lake env lean --run satisfiability/Lockstep.lean att <prog> <out.s>
  lake env lean --run satisfiability/Lockstep.lean run <prog> <layout> <bin> <outdir> <nrandom> <seed> [opts]

`att` prints the program with Kraken's own AT&T printer and a marker label `__k_<i>:` before
each directive (sizes come back from the object file), plus `<out.s>.kinds` and `<out.s>.gots`.

`run` checks the round-1 relation of doc/DESIGN.md §2–§3 on every Kraken step boundary:
R (regs, zmms, flags, pc, dmem, code, disj, mode = UserMode64 against the literal `userInit`),
`Frame s σ σ'`, `SameDom s s'` and `CanonSucc s'` between consecutive boundary states, and the
static `Encodable` part `CodeFits` (every address up to one past the last byte canonical).
Kraken's `undefined` values are resolved by search (§5.3): Bool and StatusFlags by full
enumeration, words by the values the model produced. The model runs under several
`SailChoice` instances (trivial, all-ones, seeded pseudo-random).

`Out` (the model's root module) declares a top-level `main`, so this file imports `Out.Main`,
which has everything except `sail_model_init`; `userInit` below does not use it.
-/
import Out.Main
import Kraken.X64.Parser
import Kraken.X64.PrintATT
import Kraken.X64.OmniSemantics
import Kraken.X64.WP.Host
import Lean.Data.Json

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean Kraken.X64.Parser
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace L2

/-! ## Utilities -/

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

/-- `Canonical a := (a.setWidth 48).signExtend 64 = a` (DESIGN §2.1), for `a < 2^64`. -/
def canonical (a : Nat) : Bool :=
  let b := BitVec.ofNat 64 a
  (b.setWidth 48).signExtend 64 == b

/-- `memKey a := a.toNat % 2^48` (DESIGN §2.1). -/
def memKey (a : Nat) : Nat := a % 2 ^ 48

/-! ## Pseudo-random numbers (splitmix64) -/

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

/-! ## Choice sources (the model is generic over `[SailChoice]`) -/

/-- Every undefined bit is 1 (bool true, int −1, nat 2^64 − 1). The model's undefined flags
come from `undefined_nat` (`undef_read_logic`, Prelude.lean:59; `undef_flg` takes bit 0). -/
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

/-- A seeded pseudo-random source: the state is a splitmix64 counter. -/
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

/-! ## Registers of the model -/

open Register in
/-- All registers of the model (a total `match` below checks there are no others). -/
def allRegs : List Register :=
  [haltAddrReg, ssr_hidden_attrs, ssr_hidden_limits, ssr_hidden_bases, ssr_visibles, strs, zmms,
   seg_hidden_limits, seg_hidden_bases, seg_hidden_attrs, r15, r14, r13, r12, r11, r10, r9, r8,
   rbp, rsp, rdi, rsi, rdx, rcx, rbx, rax, msrs, seg_visibles, rflags, ctrs, fault_reg, ms_reg,
   log_register_writes, handle_exceptions, enable_peripherals, inhibit_interrupts_one_instruction,
   implicit_supervisor_access, marking_view, app_view, rip]

open Register in
/-- Position in `allRegs`, by an exhaustive match: if the model gains a register this fails to
compile; `checkAllRegs` checks the list is a permutation of `0..39`. -/
def regIdx : Register → Nat
  | haltAddrReg => 0 | ssr_hidden_attrs => 1 | ssr_hidden_limits => 2 | ssr_hidden_bases => 3
  | ssr_visibles => 4 | strs => 5 | zmms => 6 | seg_hidden_limits => 7 | seg_hidden_bases => 8
  | seg_hidden_attrs => 9 | r15 => 10 | r14 => 11 | r13 => 12 | r12 => 13 | r11 => 14 | r10 => 15
  | r9 => 16 | r8 => 17 | rbp => 18 | rsp => 19 | rdi => 20 | rsi => 21 | rdx => 22 | rcx => 23
  | rbx => 24 | rax => 25 | msrs => 26 | seg_visibles => 27 | rflags => 28 | ctrs => 29
  | fault_reg => 30 | ms_reg => 31 | log_register_writes => 32 | handle_exceptions => 33
  | enable_peripherals => 34 | inhibit_interrupts_one_instruction => 35
  | implicit_supervisor_access => 36 | marking_view => 37 | app_view => 38 | rip => 39

def checkAllRegs : Bool := allRegs.map regIdx == List.range 40

instance decEqRT : (r : Register) → DecidableEq (RegisterType r) := by
  intro r; cases r <;> infer_instance

def regName (r : Register) : String :=
  ((repr r).pretty.splitOn ".").getLast!

open Register in
/-- `Tracked` of DESIGN §3.1. -/
def tracked : Register → Bool
  | rax | rbx | rcx | rdx | rsi | rdi | rsp | rbp | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  | rip | rflags | zmms => true
  | _ => false

/-- `Pinned r := ¬ Tracked r ∧ r ≠ .msrs ∧ r ≠ .seg_hidden_bases` (DESIGN §3.3). -/
def pinned (r : Register) : Bool := !tracked r && r != .msrs && r != .seg_hidden_bases

/-- `flagMask` of DESIGN §3.1: bits 0,2,4,6,7,10,11. -/
def flagMask : Nat := 0x0CD5

section X
variable [SailChoice]

abbrev XSt := SequentialState RegisterType SailChoice.src

def peek {α} (σ : XSt) (m : SailM α) : Option α :=
  match m.run σ with
  | .ok a _ => some a
  | .error _ _ => none

def modR (σ : XSt) (m : SailM Unit) : XSt :=
  match m.run σ with | .ok _ σ' => σ' | .error _ _ => σ

def regEq (σ τ : XSt) (r : Register) : Bool :=
  match σ.regs.get? r, τ.regs.get? r with
  | some a, some b => @decide (a = b) (decEqRT r a b)
  | none, none => true
  | _, _ => false

/-! ## `userInit` (DESIGN §3.3), literally -/

/-- CS attributes `L=1, D=0, P=1, DPL=3, code/read`, built with the generated updaters. -/
def csAttr : BitVec 16 :=
  let v : BitVec 16 := 0
  let v := _update_code_segment_descriptor_attributesbits_l v 1#1
  let v := _update_code_segment_descriptor_attributesbits_d v 0#1
  let v := _update_code_segment_descriptor_attributesbits_p v 1#1
  let v := _update_code_segment_descriptor_attributesbits_dpl v 3#2
  let v := _update_code_segment_descriptor_attributesbits_s v 1#1          -- code/data descriptor
  let v := _update_code_segment_descriptor_attributesbits_msb_of_type v 1#1 -- code
  _update_code_segment_descriptor_attributesbits_r v 1#1                   -- readable

/-- The literal register file of DESIGN §3.3. Tracked registers (GPRs, rip, zmms) are 0 here,
and are overwritten by the R-named values; rflags is 0x202. -/
def userInitRegs : SailM Unit := do
  writeReg Register.app_view true
  for r in [Register.ms_reg, .fault_reg, .handle_exceptions, .enable_peripherals,
            .inhibit_interrupts_one_instruction, .implicit_supervisor_access, .marking_view,
            .log_register_writes] do
    match r with
    | .ms_reg => writeReg Register.ms_reg false
    | .fault_reg => writeReg Register.fault_reg false
    | .handle_exceptions => writeReg Register.handle_exceptions false
    | .enable_peripherals => writeReg Register.enable_peripherals false
    | .inhibit_interrupts_one_instruction => writeReg Register.inhibit_interrupts_one_instruction false
    | .implicit_supervisor_access => writeReg Register.implicit_supervisor_access false
    | .marking_view => writeReg Register.marking_view false
    | _ => writeReg Register.log_register_writes false
  writeReg Register.ctrs ((Vector.replicate 17 0).set! 0 0x80050033 |>.set! 4 0x620)
  writeReg Register.msrs ((Vector.replicate 7 0).set! 0 0xD01)
  writeReg Register.seg_visibles #v[0, 0x33, 0x2B, 0, 0, 0]
  writeReg Register.seg_hidden_attrs ((Vector.replicate 6 0).set! 1 csAttr)
  writeReg Register.seg_hidden_bases (Vector.replicate 6 0)
  writeReg Register.seg_hidden_limits (Vector.replicate 6 0)
  writeReg Register.strs (Vector.replicate 2 0)
  writeReg Register.ssr_visibles (Vector.replicate 2 0)
  writeReg Register.ssr_hidden_bases (Vector.replicate 2 0)
  writeReg Register.ssr_hidden_limits (Vector.replicate 2 0)
  writeReg Register.ssr_hidden_attrs (Vector.replicate 2 0)
  writeReg Register.haltAddrReg 0
  writeReg Register.rflags 0x202
  writeReg Register.rip 0
  writeReg Register.zmms (Vector.replicate 32 0)
  for r in [Register.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12,
            .r13, .r14, .r15] do
    match r with
    | .rax => writeReg Register.rax 0 | .rbx => writeReg Register.rbx 0
    | .rcx => writeReg Register.rcx 0 | .rdx => writeReg Register.rdx 0
    | .rsi => writeReg Register.rsi 0 | .rdi => writeReg Register.rdi 0
    | .rsp => writeReg Register.rsp 0 | .rbp => writeReg Register.rbp 0
    | .r8 => writeReg Register.r8 0 | .r9 => writeReg Register.r9 0
    | .r10 => writeReg Register.r10 0 | .r11 => writeReg Register.r11 0
    | .r12 => writeReg Register.r12 0 | .r13 => writeReg Register.r13 0
    | .r14 => writeReg Register.r14 0 | _ => writeReg Register.r15 0

def emptySt (c : SailChoice.src.α) : XSt := ⟨∅, c, ∅, (), 0, #[]⟩

def userInit (c : SailChoice.src.α) : XSt := modR (emptySt c) userInitRegs

end X

/-! ## Kraken state -/

instance : Inhabited RegMm := ⟨.mm0⟩
instance : Inhabited MachineState := ⟨⟨{}, 0⟩⟩

def reg64s : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def regNames : List String :=
  ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
   "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
def xreg : Reg64 → Register
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx | .rsi => .rsi | .rdi => .rdi
  | .rsp => .rsp | .rbp => .rbp | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15
def mms : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
   .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26,
   .mm27, .mm28, .mm29, .mm30, .mm31]
def flagNames : List String := ["cf", "pf", "af", "zf", "sf", "of"]
def flagBits : List Nat := [0, 2, 4, 6, 7, 11]
def flagList (f : StatusFlags) : List Bool := [f.cf, f.pf, f.af, f.zf, f.sf, f.of]
def ofFlagList (l : List Bool) : StatusFlags := ⟨l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!⟩

def zmmVec (z : RegZmms) : Vector (BitVec 512) 32 :=
  Vector.ofFn fun i => z.get512 (mms[i.val]!)

def pcN (s : MachineState) : Nat := s.pc.toUInt64.toNat
def rspN (s : MachineState) : Nat := (s.data.regs.get64 .rsp).toNat
def kmem (s : MachineState) (a : Nat) : Option UInt8 := s.data.dmem.get? (BitVec.ofNat 64 a)

def stateJson (dom : Array Nat) (s : MachineState) : Json :=
  let d := s.data
  Json.mkObj [
    ("pc", hex (pcN s)),
    ("regs", Json.arr ((reg64s.map fun r => Json.str (hex (d.regs.get64 r).toNat)).toArray)),
    ("zmm", Json.arr ((mms.map fun r => Json.str (hex (d.zmms.get512 r).toNat)).toArray)),
    ("flags", Json.arr ((flagList d.status).map Json.bool).toArray),
    ("df", Json.bool d.df),
    ("mem", Json.arr (dom.filterMap fun a => (kmem s a).map fun v =>
      Json.arr #[Json.str (hex a), Json.num v.toNat]))]

/-! ## Code (the "bytes + size per instruction" interface, from GNU as) -/

structure Code where
  start : Nat
  sizes : Array Nat
  kinds : Array String
  /-- `byteAddr k 0` for every directive `k` (mod 2^64). -/
  addrs : Array Nat
  /-- (address, byte) of every byte of an `.instr` directive: `codeBytes`. -/
  instrBytes : Array (Nat × Nat)
  /-- (address, byte) of every byte of a data directive (loader image of rodata). -/
  dataBytes : Array (Nat × Nat)

def mkCode (start : Nat) (sizes : Array Nat) (kinds : Array String) (bin : ByteArray)
    (patch : List (Nat × Nat)) : Except String Code := do
  let bin := patch.foldl (fun b (o, v) => b.set! o v.toUInt8) bin
  let mut off := 0
  let mut addrs := #[]
  let mut ib := #[]
  let mut db := #[]
  for i in List.range sizes.size do
    addrs := addrs.push ((start + off) % 2 ^ 64)
    for k in List.range sizes[i]! do
      let e := ((start + off + k) % 2 ^ 64, (bin.get! (off + k)).toNat)
      if kinds[i]! == "i" then ib := ib.push e else if kinds[i]! == "d" then db := db.push e
    off := off + sizes[i]!
  unless off == bin.size do throw s!"layout covers {off} bytes, binary has {bin.size}"
  pure { start, sizes, kinds, addrs, instrBytes := ib, dataBytes := db }

/-- `CodeFits` (DESIGN §3.1): for every `.instr` directive `k`, every `byteAddr k j` with
`j ≤ instrSize k` (one past the last byte included) is canonical. -/
def checkCodeFits (c : Code) : List String := Id.run do
  let mut v := []
  for k in List.range c.sizes.size do
    if c.kinds[k]! == "i" then
      for j in List.range (c.sizes[k]! + 1) do
        let a := (c.addrs[k]! + j) % 2 ^ 64
        if !canonical a then
          v := v ++ [s!"CodeFits{if j == c.sizes[k]! then ".one-past-end" else ""}: directive {k} byte {j} at {hex a}"]
  return v

/-! ## The checker (R, Frame, SameDom, CanonSucc), every violated clause named -/

section X
variable [SailChoice]

def xgpr (σ : XSt) (r : Reg64) : Option Nat :=
  match r with
  | .rax => (σ.regs.get? Register.rax).map (·.toNat) | .rbx => (σ.regs.get? Register.rbx).map (·.toNat)
  | .rcx => (σ.regs.get? Register.rcx).map (·.toNat) | .rdx => (σ.regs.get? Register.rdx).map (·.toNat)
  | .rsi => (σ.regs.get? Register.rsi).map (·.toNat) | .rdi => (σ.regs.get? Register.rdi).map (·.toNat)
  | .rsp => (σ.regs.get? Register.rsp).map (·.toNat) | .rbp => (σ.regs.get? Register.rbp).map (·.toNat)
  | .r8 => (σ.regs.get? Register.r8).map (·.toNat) | .r9 => (σ.regs.get? Register.r9).map (·.toNat)
  | .r10 => (σ.regs.get? Register.r10).map (·.toNat) | .r11 => (σ.regs.get? Register.r11).map (·.toNat)
  | .r12 => (σ.regs.get? Register.r12).map (·.toNat) | .r13 => (σ.regs.get? Register.r13).map (·.toNat)
  | .r14 => (σ.regs.get? Register.r14).map (·.toNat) | .r15 => (σ.regs.get? Register.r15).map (·.toNat)

def writeGpr (r : Reg64) (v : BitVec 64) : SailM Unit :=
  match r with
  | .rax => writeReg Register.rax v | .rbx => writeReg Register.rbx v
  | .rcx => writeReg Register.rcx v | .rdx => writeReg Register.rdx v
  | .rsi => writeReg Register.rsi v | .rdi => writeReg Register.rdi v
  | .rsp => writeReg Register.rsp v | .rbp => writeReg Register.rbp v
  | .r8 => writeReg Register.r8 v | .r9 => writeReg Register.r9 v
  | .r10 => writeReg Register.r10 v | .r11 => writeReg Register.r11 v
  | .r12 => writeReg Register.r12 v | .r13 => writeReg Register.r13 v
  | .r14 => writeReg Register.r14 v | .r15 => writeReg Register.r15 v

def xzmms (σ : XSt) : Option (Vector (BitVec 512) 32) := σ.regs.get? Register.zmms
def xrflags (σ : XSt) : Option Nat := (σ.regs.get? Register.rflags).map (·.toNat)
def xrip (σ : XSt) : Option Nat := (σ.regs.get? Register.rip).map (·.toNat)
def xmem (σ : XSt) (a : Nat) : Option Nat := (σ.mem.get? (memKey a)).map (·.toNat)
def ostr (o : Option Nat) : String := match o with | some n => hex n | none => "absent"

/-- `UserMode64 σ` (DESIGN §3.3), against the literal `userInit` register file `u`. -/
def checkMode (u σ : XSt) : List String := Id.run do
  let mut v := []
  for r in allRegs do
    if !σ.regs.contains r then v := v ++ [s!"UserMode64.present.{regName r}"]
    else if pinned r && !regEq σ u r then v := v ++ [s!"UserMode64.pinned.{regName r}"]
  match σ.regs.get? Register.msrs with
  | some m => if m[0]! != 0xD01 then v := v ++ [s!"UserMode64.EFER: {hex m[0]!.toNat}"]
  | none => pure ()
  match σ.regs.get? Register.seg_hidden_bases with
  | some b => if (List.range 4).any (fun i => b[i]! != 0) then v := v ++ ["UserMode64.seg_hidden_bases[0..3]"]
  | none => pure ()
  match xrflags σ with
  | some f =>
    if !f.testBit 1 then v := v ++ ["UserMode64.rflags.bit1"]
    if f.testBit 8 then v := v ++ ["UserMode64.rflags.TF"]
    if f.testBit 18 then v := v ++ ["UserMode64.rflags.AC"]
  | none => pure ()
  return v

/-- The clauses of R that depend on the Kraken successor's registers (a fast pre-filter). -/
def checkCore (s : MachineState) (σ : XSt) : List String := Id.run do
  let mut v := []
  let d := s.data
  for (n, r) in regNames.zip reg64s do
    if xgpr σ r != some (d.regs.get64 r).toNat then v := v ++ [n]
  match xzmms σ with
  | some z => if z != zmmVec d.zmms then v := v ++ ["zmms"]
  | none => v := v ++ ["zmms"]
  match xrflags σ with
  | some f =>
    for (b, x) in flagBits.zip (flagList d.status) do
      if f.testBit b != x then v := v ++ ["flags"]
    if f.testBit 10 != d.df then v := v ++ ["df"]
  | none => v := v ++ ["flags"]
  if xrip σ != some (pcN s) then v := v ++ ["pc"]
  return v

/-- `R hints s σ` (DESIGN §3.1), for the code in `c`; `dom` lists `dom s.data.dmem`. -/
def checkR (c : Code) (u : XSt) (dom : Array Nat) (s : MachineState) (σ : XSt) : List String := Id.run do
  let mut v := []
  let d := s.data
  for (n, r) in regNames.zip reg64s do
    let k := (d.regs.get64 r).toNat
    if xgpr σ r != some k then v := v ++ [s!"R.regs.{n}: kraken {hex k} x86 {ostr (xgpr σ r)}"]
  match xzmms σ with
  | some z =>
    for i in List.range 32 do
      if z[i]! != d.zmms.get512 mms[i]! then v := v ++ [s!"R.zmms.zmm{i}"]
  | none => v := v ++ ["R.zmms: absent"]
  match xrflags σ with
  | some f =>
    for ((n, b), x) in (flagNames.zip flagBits).zip (flagList d.status) do
      if f.testBit b != x then v := v ++ [s!"R.flags.{n}: kraken {x} x86 {f.testBit b}"]
    if f.testBit 10 != d.df then v := v ++ [s!"R.flags.df: kraken {d.df} x86 {f.testBit 10}"]
  | none => v := v ++ ["R.flags: absent"]
  if xrip σ != some (pcN s) then v := v ++ [s!"R.pc.rip: kraken {hex (pcN s)} x86 {ostr (xrip σ)}"]
  if !canonical (pcN s) then v := v ++ [s!"R.pc.canonical: {hex (pcN s)}"]
  for a in dom do
    match kmem s a with
    | some b =>
      if !canonical a then v := v ++ [s!"R.dmem.canonical: {hex a}"]
      if xmem σ a != some b.toNat then v := v ++ [s!"R.dmem {hex a}: kraken {b} x86 {ostr (xmem σ a)}"]
    | none => pure ()
  for (a, b) in c.instrBytes do
    if xmem σ a != some b then v := v ++ [s!"R.code {hex a}: want {hex b} x86 {ostr (xmem σ a)}"]
    if kmem s a |>.isSome then v := v ++ [s!"R.disj: code byte {hex a} in dmem"]
  return v ++ checkMode u σ

/-- `Frame s σ σ'` (DESIGN §3.1). `univ` is the key set of `σ.mem` (checked by size), so
"every key outside `memKey (dom s)` keeps its value, including absence" is decidable. -/
def checkFrame (dkeys : Std.HashSet Nat) (univ : Array Nat) (σ σ' : XSt) : List String := Id.run do
  let mut v := []
  if σ.mem.size != univ.size then v := v ++ [s!"Frame.harness: σ.mem has {σ.mem.size} keys, universe {univ.size}"]
  if σ'.mem.size != σ.mem.size then v := v ++ [s!"Frame.mem.keys: {σ.mem.size} → {σ'.mem.size}"]
  for k in univ do
    if !dkeys.contains k && σ'.mem.get? k != σ.mem.get? k then v := v ++ [s!"Frame.mem {hex k}"]
    if !σ'.mem.contains k then v := v ++ [s!"Frame.mem.keys: {hex k} dropped"]
  for r in allRegs do
    if !tracked r && !regEq σ σ' r then v := v ++ [s!"Frame.regs.{regName r}"]
  match xrflags σ, xrflags σ' with
  | some f, some f' =>
    if f &&& (0xFFFFFFFF ^^^ flagMask) != f' &&& (0xFFFFFFFF ^^^ flagMask) then
      v := v ++ [s!"Frame.rflags: {hex f} → {hex f'}"]
  | _, _ => v := v ++ ["Frame.rflags: absent"]
  return v

end X

/-- `SameDom s s'` (DESIGN §2.1). -/
def checkSameDom (dom : Array Nat) (s s' : MachineState) : List String :=
  (if s'.data.dmem.size != s.data.dmem.size then [s!"SameDom.size: {s.data.dmem.size} → {s'.data.dmem.size}"] else []) ++
  (dom.toList.filter fun a => !s'.data.dmem.contains (BitVec.ofNat 64 a)).map fun a => s!"SameDom: {hex a} dropped"

/-- `CanonSucc s'` (DESIGN §2.1, provisional D-A): canonical pc and rsp. -/
def checkCanonSucc (s' : MachineState) : List String :=
  (if canonical (pcN s') then [] else [s!"CanonSucc.pc: {hex (pcN s')}"]) ++
  (if canonical (rspN s') then [] else [s!"CanonSucc.rsp: {hex (rspN s')}"])

/-! ## The witness σ₀ (as `R_total` builds it, DESIGN §3.7) -/

section X
variable [SailChoice]

def rflagsOf (d : MachineData) : BitVec 32 :=
  let f := (flagBits.zip (flagList d.status)).foldl (fun f (b, x) => if x then f ||| (1 <<< b) else f) 0x202
  BitVec.ofNat 32 (if d.df then f ||| (1 <<< 10) else f)

/-- `userInit`, then the R-named values: GPRs, zmms, flags into rflags, rip, the instruction
bytes, the data-directive bytes (the loader image), then every dmem byte. -/
def build (c : Code) (dom : Array Nat) (s : MachineState) (ch : SailChoice.src.α) : XSt :=
  modR (userInit ch) do
    for r in reg64s do writeGpr r (s.data.regs.get64 r)
    writeReg Register.zmms (zmmVec s.data.zmms)
    writeReg Register.rflags (rflagsOf s.data)
    writeReg Register.rip (BitVec.ofNat 64 (pcN s))
    for (a, b) in c.instrBytes ++ c.dataBytes do PreSail.writeByte (memKey a) (BitVec.ofNat 8 b)
    for a in dom do
      if let some b := kmem s a then PreSail.writeByte (memKey a) (BitVec.ofNat 8 b.toNat)

def showErr : Sail.Error exception → String
  | .User (.Emsg m) => s!"model exception: {m}"
  | e => e.print

/-- Run `x86_fetch_decode_execute` until rip = `target` (at least once). `.ok` is required
after every step; the mode clause (incl. ms/fault) is checked by `checkR` afterwards. -/
def advance (σ : XSt) (target : Nat) (maxN : Nat := 100000) : XSt × Nat × Option String := Id.run do
  let mut σ := σ
  let mut n := 0
  while n < maxN do
    if n ≥ 1 && xrip σ == some target then break
    let rip0 := ostr (xrip σ)
    match (x86_fetch_decode_execute ()).run σ with
    | .error e σ' => return (σ', n, some s!"x86 error at rip {rip0}: {showErr e}")
    | .ok _ σ' => σ := σ'; n := n + 1
  if xrip σ != some target then
    return (σ, n, some s!"bound: rip {ostr (xrip σ)} ≠ target {hex target} after {n} steps")
  return (σ, n, none)

end X

/-! ## Kraken's `undefined`: resolution by search (DESIGN §5.3) -/

/-- Candidate values for an undefined word of a given bit width. -/
abbrev Cands := Nat → List Nat

def probeCands : Cands := fun w => [0, 2 ^ w - 1]

/-- Mutation self-test `kmut=@fix-undef`: a Kraken that fixes every undefined value to 0/false
(as if `undefined` were replaced by a constant) is simulated by offering only that value. -/
def candVals {α} (t : NondetSupportingType α) (c : Cands) (fixed : Bool := false) : List (α × String) :=
  if fixed then match t with
    | .bool => [(false, "0")]
    | .statusFlags => [(⟨false, false, false, false, false, false⟩, "flags0")]
    | .bitvec _ => [(0, "0x0")]
    | .avx_bitvec _ => [(0, "0x0")]
  else
  match t with
  | .bool => [(false, "0"), (true, "1")]
  | .statusFlags => (List.range 64).map fun i =>
      let h := BitVec.ofNat 6 i; (⟨h[0], h[1], h[2], h[3], h[4], h[5]⟩, s!"flags{i}")
  | .bitvec w => (c w.bits).eraseDups.map fun n => (BitVec.ofNat _ n, hex n)
  | .avx_bitvec aw => (c aw.bits).eraseDups.map fun n => (BitVec.ofNat _ n, hex n)

/-- Every leaf of the Effects tree, enumerating each `undefined` over `c`. -/
partial def leaves (c : Cands) (fixed : Bool := false) : Effects → List (Except String MachineState × List String)
  | .done s => [(.ok s, [])]
  | .unimplemented m => [(.error s!"unimplemented: {m}", [])]
  | .gp_unaligned a w => [(.error s!"gp_unaligned {hex a.toNat} {w}", [])]
  | .nonmem_load _ a w _ => [(.error s!"nonmem_load {hex a.toNat} {w.bytes}", [])]
  | .nonmem_store _ a _ _ => [(.error s!"nonmem_store {hex a.toNat}", [])]
  | @Effects.undefined _ t k => (candVals t c fixed).flatMap fun (v, d) =>
      (leaves c fixed (k v)).map fun (r, ds) => (r, d :: ds)
  | .require_read_access _ ok => leaves c fixed (ok ())
  | .require_write_access _ ok => leaves c fixed (ok ())
  | .require_exec_access _ ok => leaves c fixed (ok ())

/-- Depth-first search for a leaf accepted by `ok` (early exit). -/
partial def findLeaf (c : Cands) (ok : MachineState → Bool) (fixed : Bool := false) :
    Effects → Option (MachineState × List String)
  | .done s => if ok s then some (s, []) else none
  | @Effects.undefined _ t k => (candVals t c fixed).findSome? fun (v, d) =>
      (findLeaf c ok fixed (k v)).map fun (s, ds) => (s, d :: ds)
  | .require_read_access _ k => findLeaf c ok fixed (k ())
  | .require_write_access _ k => findLeaf c ok fixed (k ())
  | .require_exec_access _ k => findLeaf c ok fixed (k ())
  | _ => none

partial def countUndef : Effects → Nat
  | @Effects.undefined _ t k => match candVals t probeCands with
    | (v, _) :: _ => 1 + countUndef (k v)
    | [] => 1
  | .require_read_access _ k => countUndef (k ())
  | .require_write_access _ k => countUndef (k ())
  | .require_exec_access _ k => countUndef (k ())
  | _ => 0

/-! ## Programs -/

def swap : Program := ⸨prog|
  xor %rbx, %rax
  xor %rax, %rbx
  xor %rbx, %rax⸩

def p2 : Program := ⸨prog|
start:
  mov $1, %rax
  xor %rax, %rax
  jnz start
  mov $2, %rax⸩

def p2_jump : Program := ⸨prog|
  mov $2, %rax
loop:
  sub $1, %rax
  jnz loop
  mov $42, %rax⸩

def p3: Program := ⸨prog|
init:
  mov $2, %rdx             -- rdx: current result = 2
start:
  sub $0, %rbx             -- TEST: zf = (rbx == 0)
  jz _end                 -- end loop if rbx == 0
  mulx %rdx, %rdx, %rax    -- BODY: rdx := rdx * rdx
  sub $1, %rbx              -- rbx -= 1
  jmp start               -- go back to test & loop body
_end:
  nop⸩

def p5 := ⸨prog|start: mov $2, %rax
dec %rax
start2:
dec %rax⸩

def p6 := ⸨prog|push %rax
mov $0, %rax
pop %rax⸩

def p7 : Program := ⸨prog|
start:
  nop 5
  nop 3
end:
  movl size(%rip), %eax
  jmp done
size:
  .long end - start
done:
⸩

def move_2_regs_to_heap := ⸨prog|
    movq %rax, (%rdi)
    movq %rcx, 8(%rdi)
    movq (%rdi), %r12
    movq 8(%rdi), %r13
⸩

def sib_example := ⸨prog|
    movq $42, %rax
    movq %rax, (%rdi, %r15, 8)
    movq $0, %rax
    movq (%rdi, %r15, 8), %rax⸩

def alu_mem_example := ⸨prog|
    movq $42, %rax
    movq %rax, 136(%rdx)
    movq $100, %rcx
    addq 136(%rdx), %rcx⸩

def dynamic_stack_example := ⸨prog|
    movq $99, -8(%rsp)
    movq %rsp, %rbp
    leaq -1024(%rsp, %r9, 8), %rsp
    movq $42, %rax
    movq %rax, 16(%rsp, %r15, 8)
    movq $0, %rax
    movq 16(%rsp, %r15, 8), %rax
    movq %rbp, %rsp
    movq -8(%rsp), %rbx⸩

/-- Upstream `Kraken/X64/Examples/Memcpy.lean` (566929d1), verbatim; the fork lacks the file. -/
def memcpy : Program := ⸨prog|
memcpy:
  movq %rdi, %rax
  subq $0, %rdx
  jz done
loop:
  movb (%rsi), %cl
  movb %cl, (%rdi)
  addq $1, %rsi
  addq $1, %rdi
  subq $1, %rdx
  jnz loop
done:
  ret
⸩

/-- Upstream `CallConv/SysVInc.lean`, verbatim (absent from the fork). -/
def sysv_inc : Program := ⸨prog|
sysv_inc:
  movq %rdi, %rax
  addq $1, %rax
  ret
sysv_caller:
  -- We need to align the stack for the callee.
  subq $8, %rsp
  call sysv_inc
  addq $8, %rsp
  ret⸩

/-- Upstream `CallConv/Win64Inc.lean`, verbatim (absent from the fork). -/
def win64_inc : Program := ⸨prog|
win64_inc:
  movq %rcx, 8(%rsp)
  movq 8(%rsp), %rax
  addq $1, %rax
  ret
win64_caller:
  -- Allocate the shadow space (32 bytes) and align the stack (8 more bytes).
  subq $40, %rsp
  call win64_inc
  addq $40, %rsp
  ret⸩

/-- Upstream `CallConv/Win64Spill.lean`, verbatim (absent from the fork). -/
def win64_spill : Program := ⸨prog|
win64_spill:
  subq $24, %rsp
  movaps %xmm0, (%rsp)
  movaps (%rsp), %xmm1
  addq $24, %rsp
  ret⸩

def flags_mix : Program := ⸨prog|
flags_mix:
  movq $-1, %rax
  addq $1, %rax
  adcq $0, %rbx
  sbbq %rcx, %rdx
  setc %r8b
  cmovzq %rbx, %r9
  shlq $3, %r10
  shrq $1, %r10
  sarq %cl, %r11
  rolq $7, %r12
  imulq %r13, %r14
  mulq %rsi
  bswapq %r15
  negq %rdi
  incl %ebp
  decw %bx
  andq $0x0f0f, %rax
  orq %rdx, %rcx
  xorq %rax, %rax
  testq %r9, %r9
  pushq %r10
  popq %r11
  leaq 16(%rsp), %rsi
  leaq -64(%rsp), %rdi
  movq $5, %rcx
  rep movsb
  ret⸩

/-- Issue I-1 through the harness: the same instruction as
`issues/1-noncanonical-control-transfer/ForkRet.lean` (`.ret`). -/
def ret_only : Program := ⸨prog|
ret_only:
  ret⸩

/-! ## Initial states -/

def le (n : Nat) (v : Nat) : List UInt8 := (List.range n).map fun i => (v >>> (8 * i)).toUInt8
def put (m : Mem 64) (a : Nat) (bs : List UInt8) : Mem 64 := Mem.storeBytes m (BitVec.ofNat 64 a) bs

def rsp0 : Nat := 0x7ffecafee1f8
def ra : Nat := 0x400800
def heap : Nat := 0x7ffe00001000
def heapSize : Nat := 0x800
def gotBase : Nat := 0x600000
def stackLo : Nat := rsp0 - 1088
def stackSize : Nat := 1088 + 64

def baseStack : List UInt8 := (List.range stackSize).map fun i => (i * 7 + 3).toUInt8

def baseRegs : Reg64s :=
  { rax := 0x1111111111111111, rbx := 0x2222222222222222, rcx := 0x3333333333333333,
    rdx := 0x4444444444444444, rsi := 0x5555555555555555, rdi := 0x6666666666666666,
    rsp := rsp0.toUInt64, rbp := 0x7777777777777777, r8 := 0x8888888888888888,
    r9 := 0x9999999999999999, r10 := 0xaaaaaaaaaaaaaaaa, r11 := 0xbbbbbbbbbbbbbbbb,
    r12 := 0xcccccccccccccccc, r13 := 0xdddddddddddddddd, r14 := 0xeeeeeeeeeeeeeeee,
    r15 := 0x0f0f0f0f0f0f0f0f }

def baseZmms : RegZmms :=
  { zmm0 := BitVec.ofNat 512 0x0123456789abcdef_fedcba9876543210_0011223344556677_8899aabbccddeeff,
    zmm1 := BitVec.ofNat 512 (2 ^ 300 + 12345), zmm15 := BitVec.ofNat 512 (2 ^ 511 + 1),
    zmm31 := BitVec.ofNat 512 0xdeadbeef }

/-- The start state of the first run (SATISFIABILITY.md), or a random one: random GPRs (rsp =
rsp₀), all 32 zmms, the six status flags, stack and heap contents; `[rsp₀] = ra`; DF = 0 (ABI). -/
def startData (rand : Bool) : Rng MachineData := do
  if !rand then
    return { regs := baseRegs, zmms := baseZmms, status := ⟨true, false, true, false, true, false⟩,
             df := false, dmem := put (put ∅ stackLo baseStack) rsp0 (le 8 ra) }
  let mut regs : Reg64s := {}
  for r in reg64s do regs := regs.set64 r (BitVec.ofNat 64 (← bits 64))
  regs := regs.set64 .rsp (BitVec.ofNat 64 rsp0)
  let mut z : RegZmms := {}
  for m in mms do z := z.set512 m (BitVec.ofNat 512 (← bits 512))
  let fl ← (List.range 6).mapM fun _ => coin
  let st ← bytes stackSize
  return { regs, zmms := z, status := ofFlagList fl, df := false,
           dmem := put (put ∅ stackLo st) rsp0 (le 8 ra) }

def withHeap (rand : Bool) (d : MachineData) : Rng MachineData := do
  let hb ← if rand then bytes heapSize else pure ((List.range heapSize).map fun i => (i * 13 + 5).toUInt8)
  return { d with dmem := put d.dmem heap hb }

def setR (d : MachineData) (l : List (Reg64 × Nat)) : MachineData :=
  { d with regs := l.foldl (fun rs (r, v) => rs.set64 r (BitVec.ofNat 64 v)) d.regs }

def putD (d : MachineData) (a : Nat) (bs : List UInt8) : MachineData := { d with dmem := put d.dmem a bs }

/-- Choose `x` in the base run, a random value in `[lo, hi]` otherwise. -/
def pick (rand : Bool) (x lo hi : Nat) : Rng Nat := if rand then do pure (lo + (← below (hi - lo + 1))) else pure x

structure Spec where
  name : String
  prog : IO Program
  entry : Option String
  /-- GOT slots the program reads (`gotSlot l`, `l@GOTPCREL`). -/
  gots : List String := []
  /-- Extra dmem regions (address, length) beyond stack, heap and GOT. -/
  extra : List (Nat × Nat) := []
  /-- Initial data, given label addresses; `rand = false` gives the base state. -/
  init : (String → Nat) → Bool → Rng MachineData
  /-- Random start states for this program. -/
  nRandom : Nat := 20
  /-- Expected outcome: `ok`, or `i1` (the run must end at an x86 fault with CanonSucc false). -/
  expect : String := "ok"

def corpusDir : IO String := do pure ((← IO.getEnv "SAT_DIR").getD "satisfiability")

def corpusProg (file : String) : IO Program := do
  Kraken.X64.Parser.parse (← IO.FS.readFile s!"{← corpusDir}/corpus-fns/{file}.s")

def plain (rand : Bool) : Rng MachineData := startData rand

def specs : List Spec := [
  { name := "memcpy", prog := pure memcpy, entry := some "memcpy", init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let n ← pick rand 13 0 48
      let src := heap + 0x100 + (← pick rand 0 0 100); let dst := heap + (← pick rand 0 0 100)
      return setR d [(.rdi, dst), (.rsi, src), (.rdx, n)] },
  { name := "memcpy_n0", prog := pure memcpy, entry := some "memcpy", init := fun _ rand => do
      let d ← startData rand
      return setR d [(.rdi, heap), (.rsi, heap + 0x100), (.rdx, 0)] },
  { name := "swap", prog := pure swap, entry := none, init := fun _ rand => plain rand },
  { name := "p2", prog := pure p2, entry := some "start", init := fun _ rand => plain rand },
  { name := "p2_jump", prog := pure p2_jump, entry := none, init := fun _ rand => plain rand },
  { name := "p3", prog := pure p3, entry := some "init", init := fun _ rand => do
      return setR (← startData rand) [(.rbx, ← pick rand 3 0 5)] },
  { name := "p5", prog := pure p5, entry := some "start", init := fun _ rand => plain rand },
  { name := "p6", prog := pure p6, entry := none, init := fun _ rand => plain rand },
  { name := "p7", prog := pure p7, entry := some "start", init := fun lbl rand => do
      -- the loader's job (`h_mem` of `p7_correct`); the data image adds the same bytes
      let d ← startData rand
      let v : Int := (lbl "end" : Int) - lbl "start"
      return { d with dmem := Mem.storeInt d.dmem (BitVec.ofNat 64 (lbl "size")) 4 v } },
  { name := "move_2_regs_to_heap", prog := pure move_2_regs_to_heap, entry := none, init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      return setR d [(.rdi, heap + (← pick rand 0 0 0x7e0))] },
  { name := "sib_example", prog := pure sib_example, entry := none, init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      return setR d [(.rdi, heap + (← pick rand 0 0 0x400)), (.r15, ← pick rand 3 0 100)] },
  { name := "alu_mem_example", prog := pure alu_mem_example, entry := none, init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      return setR d [(.rdx, heap + (← pick rand 0 0 0x700))] },
  { name := "dynamic_stack_example", prog := pure dynamic_stack_example, entry := none, init := fun _ rand => do
      return setR (← startData rand) [(.r9, ← pick rand 0 0 4), (.r15, ← pick rand 2 0 4)] },
  { name := "sysv_inc", prog := pure sysv_inc, entry := some "sysv_caller", init := fun _ rand => do
      let d ← startData rand
      return if rand then d else setR d [(.rdi, 41)] },
  { name := "win64_inc", prog := pure win64_inc, entry := some "win64_caller", init := fun _ rand => do
      let d ← startData rand
      return if rand then d else setR d [(.rcx, 41)] },
  { name := "win64_spill", prog := pure win64_spill, entry := some "win64_spill", init := fun _ rand => plain rand },
  { name := "flags_mix", prog := pure flags_mix, entry := some "flags_mix", init := fun _ rand => do
      let d ← startData rand
      return if rand then d else setR d [(.rcx, 0x41)] },
  { name := "corpus_memcpy", prog := corpusProg "corpus_memcpy", entry := some "memcpy", init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let d := if rand then d else putD (putD d heap (List.replicate 21 0xee)) (heap + 0x101) ((List.range 21).map (·.toUInt8 + 0x30))
      return setR d [(.rdi, heap + (← pick rand 0 0 64)), (.rsi, heap + 0x101 + (← pick rand 0 0 64)),
                     (.rdx, ← pick rand 21 0 96)] },
  { name := "corpus_memcpy_aligned", prog := corpusProg "corpus_memcpy", entry := some "memcpy", init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let d := if rand then d else putD (putD d heap (List.replicate 24 0xee)) (heap + 0x100) ((List.range 24).map (·.toUInt8 + 0x30))
      return setR d [(.rdi, heap + 8 * (← pick rand 0 0 8)), (.rsi, heap + 0x100 + 8 * (← pick rand 0 0 8)),
                     (.rdx, 8 * (← pick rand 3 0 12))] },
  { name := "corpus_memset", prog := corpusProg "corpus_memset", entry := some "memset", init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let d := if rand then d else putD d (heap + 3) (List.replicate 19 0xee)
      return setR d [(.rdi, heap + 3 + (← pick rand 0 0 64)), (.rsi, ← if rand then bits 64 else pure 0x12a5),
                     (.rdx, ← pick rand 19 0 96)] },
  { name := "corpus_memset_aligned", prog := corpusProg "corpus_memset", entry := some "memset", init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let d := if rand then d else putD d heap (List.replicate 32 0xee)
      return setR d [(.rdi, heap + 8 * (← pick rand 0 0 8)), (.rsi, ← if rand then bits 64 else pure 0x5a),
                     (.rdx, 8 * (← pick rand 4 0 12))] },
  { name := "corpus_keccak_f", prog := corpusProg "corpus_keccak_f", entry := some "_RNvCsndc0WgnAaH_9keccak2568keccak_f",
    nRandom := 3, init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let d := if rand then d else putD d heap ((List.range 200).map fun i => (i * 37 + 11).toUInt8)
      return setR d [(.rdi, heap)] },
  -- New in round 2: leanVM functions that read GOT slots (memcpy/memset via `@GOTPCREL`), call
  -- through them, and call keccak_f (which reads rodata). Hasher layout: state [0,200), buffer
  -- [200,336), pos at 336.
  { name := "corpus_hasher_update", prog := corpusProg "corpus_hasher_update",
    entry := some "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update", gots := ["memcpy"],
    init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let pos ← pick rand 5 0 135
      let len ← pick rand 17 0 (135 - pos)        -- no absorb: no keccak_f call
      let d := putD d (heap + 336) (le 8 pos)
      return setR d [(.rdi, heap), (.rsi, heap + 0x400 + (← pick rand 0 0 64)), (.rdx, len)] },
  { name := "corpus_hasher_update_absorb", prog := corpusProg "corpus_hasher_update",
    entry := some "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update", gots := ["memcpy"], nRandom := 3,
    init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let pos ← pick rand 100 0 135
      let len ← pick rand 60 (136 - pos) (300 - pos)  -- crosses the 136-byte block: keccak_f
      let d := putD d (heap + 336) (le 8 pos)
      return setR d [(.rdi, heap), (.rsi, heap + 0x400 + (← pick rand 0 0 64)), (.rdx, len)] },
  { name := "corpus_hasher_finalize", prog := corpusProg "corpus_hasher_finalize",
    entry := some "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize", gots := ["memcpy", "memset"], nRandom := 3,
    init := fun _ rand => do
      let d ← withHeap rand (← startData rand)
      let pos ← pick rand 77 0 135
      let d := putD d (heap + 336) (le 8 pos)
      return setR d [(.rdi, heap + 0x600), (.rsi, heap)] },
  -- Review C-10 through the harness: `movaps` on a misaligned slot (rsp ≡ 0 mod 16 at entry).
  -- Kraken: `gp_unaligned` (step1 is False); the model at CPL 3, CR0.AM = 1, AC = 0 does not fault.
  { name := "c10_movaps_unaligned", prog := pure win64_spill, entry := some "win64_spill", nRandom := 0,
    expect := "kraken-false", init := fun _ rand => do
      let d ← startData rand
      return putD (setR d [(.rsp, rsp0 - 8)]) (rsp0 - 8) (le 8 ra) },
  -- Issue I-1 (expected disagreement): `ret` to 0x0000_8000_0000_0000, and `ret` with rsp at the
  -- top of the canonical lower half (as in ForkRet.lean / XRet.lean).
  { name := "i1_ret_noncanonical_target", prog := pure ret_only, entry := some "ret_only", nRandom := 0,
    expect := "i1", init := fun _ rand => do
      let d ← startData rand
      return putD d rsp0 (le 8 0x800000000000) },
  { name := "i1_ret_noncanonical_rsp", prog := pure ret_only, entry := some "ret_only", nRandom := 0,
    expect := "i1", extra := [(0x7ffffffffff8, 8)], init := fun _ rand => do
      let d ← startData rand
      return setR (putD d 0x7ffffffffff8 (le 8 ra)) [(.rsp, 0x7ffffffffff8)] }
]

def findSpec (n : String) : IO Spec := do
  match specs.find? (·.name == n) with
  | some s => pure s
  | none => throw (IO.userError s!"unknown program {n}")

/-! ## Printing for GNU as -/

def asmDirective : Directive → String
  | .instr (.regular _ _ (.nop n)) => if n ≤ 1 then "nop" else s!".nops {n}"
  | d => Kraken.X64.ATT.directive d

def kindOf : Directive → String
  | .instr _ => "i" | .label _ => "l" | .byteArray _ => "d" | .word _ _ => "d"

def att (spec : Spec) (out : String) : IO Unit := do
  let p ← spec.prog
  let mut lines : Array String := #[".text"]
  for (d, i) in p.zip (List.range p.length) do
    lines := lines.push s!"__k_{i}:"
    lines := lines.push ("  " ++ asmDirective d)
  lines := lines.push s!"__k_{p.length}:"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  IO.FS.writeFile (out ++ ".kinds") ("\n".intercalate (p.map kindOf) ++ "\n")
  IO.FS.writeFile (out ++ ".gots") (String.join (spec.gots.map fun g => s!"{g}\n"))

def readLayout (path : String) : IO (Nat × Array Nat) := do
  let ls := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  let mut start : Nat := 0
  let mut sizes : Array Nat := #[]
  for l in ls do
    match l.splitOn " " with
    | ["start", h] => start ← IO.ofExcept (parseHex h)
    | ["size", _, n] => sizes := sizes.push n.toNat!
    | _ => throw (IO.userError s!"bad layout line {l}")
  pure (start, sizes)

/-! ## One lockstep run -/

/-- A Kraken mutation (self-test of the step comparison): flip CF in every successor of an
instruction whose AT&T text starts with `pre`. -/
structure KMut where
  pre : String

def applyKMut (km : Option KMut) (text : List String) (s : MachineState) : MachineState :=
  match km with
  | some m => if text.any (·.startsWith m.pre) then
      { s with data := { s.data with status := { s.data.status with cf := !s.data.status.cf } } } else s
  | none => s

structure Ctx where
  spec : Spec
  prog : Program
  code : Code
  exe : Executable
  labels : Labels
  pc0 : Nat
  lbl : String → Nat
  gotAddr : String → Nat

section X
variable [SailChoice]

/-- Negative controls (per-clause mutation self-test): every mutation must be reported under
the expected clause name, and the unmutated pairs must be clean. -/
def negTests (cx : Ctx) (u : XSt) (dom : Array Nat) (univ : Array Nat) (s : MachineState) (σ : XSt) :
    List (String × String × List String) :=
  let c := cx.code
  let a0 := dom[0]!
  let i0 := (c.instrBytes[0]!).1
  let nonDom := univ.find? fun k => !(dom.map memKey).contains k
  let flip (bit : Nat) : SailM Unit := do
    let f ← readReg Register.rflags; writeReg Register.rflags (f ^^^ BitVec.ofNat 32 (1 <<< bit))
  let setCtr (i : Nat) (v : BitVec 64) : SailM Unit := do
    let x ← readReg Register.ctrs; writeReg Register.ctrs (x.set! i v)
  let setMsr (i : Nat) (v : BitVec 64) : SailM Unit := do
    let x ← readReg Register.msrs; writeReg Register.msrs (x.set! i v)
  let setDm (s : MachineState) (dm : Mem 64) : MachineState := { s with data := { s.data with dmem := dm } }
  let rcases : List (String × String × MachineState × XSt) := [
    ("rax+1", "R.regs.rax", s, modR σ (do let v ← readReg Register.rax; writeReg Register.rax (v + 1))),
    ("r15 bit63", "R.regs.r15", s, modR σ (do let v ← readReg Register.r15; writeReg Register.r15 (v ^^^ 1#64 <<< 63))),
    ("zmm7 bit300", "R.zmms.zmm7", s, modR σ (do
        let v ← readReg Register.zmms; writeReg Register.zmms (v.set! 7 (v[7]! ^^^ (1#512 <<< 300))))),
    ("zmm31 bit511", "R.zmms.zmm31", s, modR σ (do
        let v ← readReg Register.zmms; writeReg Register.zmms (v.set! 31 (v[31]! ^^^ (1#512 <<< 511))))),
    ("cf", "R.flags.cf", s, modR σ (flip 0)), ("pf", "R.flags.pf", s, modR σ (flip 2)),
    ("af", "R.flags.af", s, modR σ (flip 4)), ("zf", "R.flags.zf", s, modR σ (flip 6)),
    ("sf", "R.flags.sf", s, modR σ (flip 7)), ("of", "R.flags.of", s, modR σ (flip 11)),
    ("df", "R.flags.df", s, modR σ (flip 10)),
    ("rip+1", "R.pc.rip", s, modR σ (do let v ← readReg Register.rip; writeReg Register.rip (v + 1))),
    ("dmem byte changed", "R.dmem", s, { σ with mem := σ.mem.insert (memKey a0) ((σ.mem.get? (memKey a0)).getD 0 + 1) }),
    ("dmem byte missing", "R.dmem", s, { σ with mem := σ.mem.erase (memKey a0) }),
    ("code byte changed", "R.code", s, { σ with mem := σ.mem.insert (memKey i0) (BitVec.ofNat 8 ((c.instrBytes[0]!).2 + 1)) }),
    ("code byte in dmem", "R.disj", setDm s (s.data.dmem.insert (BitVec.ofNat 64 i0) 0), σ),
    ("noncanonical pc", "R.pc.canonical", { s with pc := Int64.ofNat (2 ^ 47) }, modR σ (writeReg Register.rip (BitVec.ofNat 64 (2 ^ 47)))),
    ("noncanonical dmem address", "R.dmem.canonical", setDm s (s.data.dmem.insert (BitVec.ofNat 64 (2 ^ 47)) 0),
      { σ with mem := σ.mem.insert (memKey (2 ^ 47)) 0 }),
    -- UserMode64 (round 1: exact pin to userInit)
    ("app_view off", "UserMode64.pinned.app_view", s, modR σ (writeReg Register.app_view false)),
    ("ms_reg set", "UserMode64.pinned.ms_reg", s, modR σ (writeReg Register.ms_reg true)),
    ("fault_reg set", "UserMode64.pinned.fault_reg", s, modR σ (writeReg Register.fault_reg true)),
    ("handle_exceptions on", "UserMode64.pinned.handle_exceptions", s, modR σ (writeReg Register.handle_exceptions true)),
    ("implicit_supervisor_access on", "UserMode64.pinned.implicit_supervisor_access", s, modR σ (writeReg Register.implicit_supervisor_access true)),
    ("marking_view on", "UserMode64.pinned.marking_view", s, modR σ (writeReg Register.marking_view true)),
    ("log_register_writes on", "UserMode64.pinned.log_register_writes", s, modR σ (writeReg Register.log_register_writes true)),
    ("CR0.AM cleared", "UserMode64.pinned.ctrs", s, modR σ (setCtr 0 (0x80050033 ^^^ 0x40000))),
    ("CR4 = 0x600 (round-0 value)", "UserMode64.pinned.ctrs", s, modR σ (setCtr 4 0x600)),
    ("CR3 nonzero", "UserMode64.pinned.ctrs", s, modR σ (setCtr 3 0x1000)),
    ("EFER = LMA only", "UserMode64.EFER", s, modR σ (setMsr 0 0x400)),
    ("other MSR changed (free in R)", "", s, modR σ (setMsr 3 0x1234)),
    ("CS selector RPL 0 (CPL 0)", "UserMode64.pinned.seg_visibles", s, modR σ (do
        let x ← readReg Register.seg_visibles; writeReg Register.seg_visibles (x.set! 1 0x30))),
    ("CS.L cleared", "UserMode64.pinned.seg_hidden_attrs", s, modR σ (do
        let x ← readReg Register.seg_hidden_attrs; writeReg Register.seg_hidden_attrs (x.set! 1 (x[1]! ^^^ 0x200)))),
    ("DS base nonzero", "UserMode64.seg_hidden_bases", s, modR σ (do
        let x ← readReg Register.seg_hidden_bases; writeReg Register.seg_hidden_bases (x.set! 3 0x1000))),
    ("FS base nonzero (free in R)", "", s, modR σ (do
        let x ← readReg Register.seg_hidden_bases; writeReg Register.seg_hidden_bases (x.set! 4 0x1000))),
    ("CS limit changed", "UserMode64.pinned.seg_hidden_limits", s, modR σ (do
        let x ← readReg Register.seg_hidden_limits; writeReg Register.seg_hidden_limits (x.set! 1 0xffffffff))),
    ("haltAddrReg changed", "UserMode64.pinned.haltAddrReg", s, modR σ (writeReg Register.haltAddrReg 1)),
    ("strs changed", "UserMode64.pinned.strs", s, modR σ (writeReg Register.strs (Vector.replicate 2 1))),
    ("register missing (strs)", "UserMode64.present.strs", s, { σ with regs := σ.regs.erase Register.strs }),
    ("TF set", "UserMode64.rflags.TF", s, modR σ (flip 8)),
    ("AC set", "UserMode64.rflags.AC", s, modR σ (flip 18)),
    ("rflags bit1 clear", "UserMode64.rflags.bit1", s, modR σ (flip 1))]
  let r := rcases.map fun (name, want, s', σ') =>
    -- `dom` lists dom s'.dmem: the canonicity mutation adds an address to it
    let dom' := if want == "R.dmem.canonical" then dom.push (2 ^ 47) else dom
    let v := checkR c u dom' s' σ'
    (name, want, v)
  -- Frame, SameDom, CanonSucc: mutate the successor of the unchanged pair (s, σ) ↦ (s, σ)
  let fcases : List (String × String × XSt) := [
    ("identity (must be clean)", "", σ),
    ("non-dmem byte changed", "Frame.mem", match nonDom with
      | some k => { σ with mem := σ.mem.insert k ((σ.mem.get? k).getD 0 + 1) } | none => σ),
    ("non-dmem byte dropped", "Frame.mem", match nonDom with
      | some k => { σ with mem := σ.mem.erase k } | none => σ),
    ("new key outside dmem", "Frame.mem.keys", { σ with mem := σ.mem.insert (memKey 0x100) 0 }),
    ("dmem byte changed (allowed)", "", { σ with mem := σ.mem.insert (memKey a0) ((σ.mem.get? (memKey a0)).getD 0 + 1) }),
    ("CR3 changed", "Frame.regs.ctrs", modR σ (setCtr 3 0x1000)),
    ("other MSR changed", "Frame.regs.msrs", modR σ (setMsr 3 0x1234)),
    ("FS base changed", "Frame.regs.seg_hidden_bases", modR σ (do
        let x ← readReg Register.seg_hidden_bases; writeReg Register.seg_hidden_bases (x.set! 4 0x1000))),
    ("rflags IF cleared", "Frame.rflags", modR σ (flip 9)),
    ("rflags bit 5 set", "Frame.rflags", modR σ (flip 5)),
    ("rflags CF flipped (tracked, allowed)", "", modR σ (flip 0)),
    ("rax changed (tracked, allowed)", "", modR σ (writeReg Register.rax 0))]
  let dkeys : Std.HashSet Nat := dom.foldl (fun h a => h.insert (memKey a)) {}
  let f := fcases.map fun (name, want, σ') => (name, want, checkFrame dkeys univ σ σ')
  let scases : List (String × String × MachineState) := [
    ("identity (must be clean)", "", s),
    ("dmem address added", "SameDom", setDm s (s.data.dmem.insert (BitVec.ofNat 64 (heap - 8)) 0)),
    ("dmem address removed", "SameDom", setDm s (s.data.dmem.erase (BitVec.ofNat 64 a0)))]
  let sd := scases.map fun (name, want, s') => (name, want, checkSameDom dom s s')
  let ccases : List (String × String × MachineState) := [
    ("identity (must be clean)", "", s),
    ("pc = 2^47", "CanonSucc.pc", { s with pc := Int64.ofNat (2 ^ 47) }),
    ("pc = 0xffff7fffffffffff", "CanonSucc.pc", { s with pc := Int64.ofNat 0xffff7fffffffffff }),
    ("pc = 0xffff800000000000 (canonical)", "", { s with pc := Int64.ofNat 0xffff800000000000 }),
    ("rsp = 2^47", "CanonSucc.rsp", { s with data := { s.data with regs := s.data.regs.set64 .rsp (BitVec.ofNat 64 (2 ^ 47)) } })]
  let cs := ccases.map fun (name, want, s') => (name, want, checkCanonSucc s')
  -- CodeFits: the same layout moved so that its last instruction ends exactly at 2^47 (all
  -- bytes canonical, one-past-end not), and so that its first byte is 2^47.
  let total := c.sizes.foldl (· + ·) 0
  let shift (st : Nat) : Code := { c with addrs := (c.addrs.map fun a => (a + st - c.start) % 2 ^ 64) }
  let lastInstrEnd := (List.range c.sizes.size).foldl (fun acc k =>
    if c.kinds[k]! == "i" then c.addrs[k]! + c.sizes[k]! - c.start else acc) total
  let kf := [("layout as run (must be clean)", "", checkCodeFits c),
             ("last instruction ends at 2^47", "CodeFits.one-past-end", checkCodeFits (shift (2 ^ 47 - lastInstrEnd))),
             ("first byte at 2^47", "CodeFits", checkCodeFits (shift (2 ^ 47)))]
  r ++ f.map (fun (n, w, v) => ("Frame: " ++ n, w, v)) ++ sd.map (fun (n, w, v) => ("SameDom: " ++ n, w, v)) ++
    cs.map (fun (n, w, v) => ("CanonSucc: " ++ n, w, v)) ++ kf.map (fun (n, w, v) => ("CodeFits: " ++ n, w, v))

def negOk (want : String) (v : List String) : Bool :=
  if want == "" then v.isEmpty else v.any (·.startsWith want)

/-- One lockstep run from Kraken state `s0` under the current choice source. -/
def lockstep (cx : Ctx) (s0 : MachineState) (dom : Array Nat) (ch : SailChoice.src.α)
    (km : Option KMut) (trace : Option IO.FS.Handle) (withNeg : Bool) (maxSteps : Nat := 50000) : IO Json := do
  let u : XSt := userInit ch
  let σ0 := build cx.code dom s0 ch
  -- the key universe of σ₀: code, data-directive and dmem bytes
  let univ : Array Nat := ((cx.code.instrBytes ++ cx.code.dataBytes).map (memKey ·.1) ++ dom.map memKey).toList.eraseDups.toArray
  let r0 := checkR cx.code u dom s0 σ0
  let dkeys : Std.HashSet Nat := dom.foldl (fun h a => h.insert (memKey a)) {}
  let neg := if withNeg then negTests cx u dom univ s0 σ0 else []
  let negFailed := neg.filter fun (_, w, v) => !negOk w v
  let mut s := s0
  let mut σ := σ0
  let mut steps := 0
  let mut xsteps := 0
  let mut viol : Array Json := #[]
  let mut stop := "max_steps"
  let mut kerr : Json := Json.null
  let mut xerr : Json := Json.null
  let mut undefSteps := 0
  let mut undefTotal := 0
  let mut searched := 0
  let mut i1 := false
  let mut wild : Std.HashMap String Nat := {}
  while steps < maxSteps do
    let ds := cx.exe.directivesAtAddress s.pc
    if ds.all (·.size == 0) then
      stop := "kraken pc has no directive of positive size (left the program)"; break
    let text := ds.filterMap fun d => if d.size > 0 then some (asmDirective d.directive) else none
    let eff := Executable.step cx.exe s .done cx.labels
    let fixed := km.map (·.pre) == some "@fix-undef"
    let probe := leaves probeCands fixed eff
    let errs := probe.filterMap fun (r, _) => match r with | .error e => some e | .ok _ => none
    if !errs.isEmpty then
      -- for information: what one model step does from the related state
      let xone := match (x86_fetch_decode_execute ()).run σ with
        | .ok _ σ' => s!"ok, rip {ostr (xrip σ')}, mode clause {if (checkMode u σ').isEmpty then "holds" else "fails"}"
        | .error e _ => s!"error: {showErr e}"
      kerr := Json.mkObj [("step", steps), ("pc", hex (pcN s)), ("instr", toJson text), ("errors", toJson errs.eraseDups),
        ("x86_one_step", xone)]
      stop := "kraken error (step1 is False here: Effects.All fails)"; break
    let oks := probe.filterMap fun (r, _) => match r with | .ok s' => some (applyKMut km text s') | .error _ => none
    let target := pcN oks[0]!
    let pcsAgree := oks.all fun s' => pcN s' == target
    let nU := countUndef eff
    if nU > 0 then undefSteps := undefSteps + 1; undefTotal := undefTotal + nU
    let (σ', n, err) := advance σ target
    steps := steps + 1
    xsteps := xsteps + n
    if let some e := err then
      let cs := checkCanonSucc oks[0]!
      i1 := !cs.isEmpty
      xerr := Json.mkObj [("step", steps), ("pc", hex (pcN s)), ("instr", toJson text), ("error", e),
        ("kraken_successor_pc", hex target), ("kraken_successor_rsp", hex (rspN oks[0]!)),
        ("CanonSucc_of_kraken_successor", toJson cs)]
      stop := if i1 then "x86 fault where Kraken steps, and CanonSucc fails (excluded by step1C; issue I-1)"
              else "x86 error (soundness mismatch)"
      if let some h := trace then
        h.putStrLn (Json.mkObj [("step", steps), ("instr", toJson text), ("x86_error", e), ("CanonSucc", toJson cs)]).compress
      break
    -- search: Bool/StatusFlags enumerated, words from the model's values
    let regVals : List Nat := (reg64s.filterMap (xgpr σ' ·)) ++ ((xzmms σ').map (fun z => z.toList.map (·.toNat))).getD []
    let cands : Cands := fun w => [0, 2 ^ w - 1] ++ regVals.map (· % 2 ^ w)
    -- cheap acceptance first (registers, zmms, flags, pc), then the full R; a leaf found by
    -- the cheap test that fails the full R triggers a full-R search
    let rOf (s' : MachineState) : List String := checkR cx.code u dom (applyKMut km text s') σ'
    let full (s' : MachineState) : Bool := (rOf s').isEmpty
    let cheap (s' : MachineState) : Bool := (checkCore (applyKMut km text s') σ').isEmpty
    let leaf0 := (probe.filterMap fun (r, _) => match r with | .ok s' => some s' | .error _ => none)[0]!
    -- `found` carries R(s', σ') for the leaf, so R is computed once on the accepted leaf
    let found : Option (MachineState × List String × List String) :=
      if nU == 0 then (let v := rOf leaf0; if v.isEmpty then some (leaf0, [], v) else none)
      else match findLeaf cands cheap fixed eff with
        | some (s', ch) => let v := rOf s'; if v.isEmpty then some (s', ch, v) else
            (findLeaf cands full fixed eff).map fun (s', ch) => (s', ch, [])
        | none => none
    let (s', how, rv) := match found with
      | some (s', ch, v) => (applyKMut km text s', ch, some v)
      | none =>
        -- no resolution matches: report the probe leaf with the fewest violations
        let best := oks.foldl (fun (b : Option (MachineState × Nat)) x =>
          let k := (checkR cx.code u dom x σ').length
          match b with | some (_, kb) => if k < kb then some (x, k) else b | none => some (x, k)) none
        ((best.map (fun (p : MachineState × Nat) => p.1)).getD oks[0]!, ["NO-MATCH"], none)
    if nU > 0 then searched := searched + 1
    let v := rv.getD (checkR cx.code u dom s' σ') ++ checkFrame dkeys univ σ σ' ++ checkSameDom dom s s' ++
      checkCanonSucc s' ++ (if pcsAgree then [] else ["harness: Kraken successors disagree on pc"])
    if nU > 0 then
      for t in text do wild := wild.insert t (wild.getD t 0 + 1)
    if let some h := trace then
      h.putStrLn (Json.mkObj [("step", steps), ("pc", hex (pcN s)), ("instr", toJson text), ("x86_n", n),
        ("undef", nU), ("resolved", toJson how), ("violations", toJson v)]).compress
    if !v.isEmpty then
      viol := viol.push (Json.mkObj [("step", steps), ("pc", hex (pcN s)), ("instr", toJson text), ("violations", toJson (v.take 8))])
      if viol.size ≥ 5 then stop := "too many violations"; break
    s := s'
    σ := σ'
  return Json.mkObj [
    ("R0", toJson r0.isEmpty), ("R0_violations", toJson r0),
    ("sigma0_mode", toJson [s!"n64_bit_modep = {peek σ0 (n64_bit_modep ())}",
       s!"CPL = {(peek σ0 (readReg Register.seg_visibles)).map fun v => (v[1]!.toNat % 4)}",
       s!"alignment_checking_enabled_p = {peek σ0 (alignment_checking_enabled_p ())}"]),
    ("neg_total", neg.length), ("neg_failed", toJson (negFailed.map fun (n, w, v) =>
      Json.mkObj [("mutation", n), ("want", w), ("got", toJson (v.take 3))])),
    ("kraken_steps", steps), ("x86_steps", xsteps), ("stop", stop), ("violations", Json.arr viol),
    ("kraken_error", kerr), ("x86_error", xerr), ("i1", i1),
    ("undef_steps", undefSteps), ("undef_total", undefTotal),
    ("undef_instrs", toJson (wild.toList.map (·.1))),
    ("dmem_bytes", dom.size), ("sigma_mem_keys", σ0.mem.size), ("univ", univ.size),
    ("init", stateJson dom s0), ("final", stateJson dom s)]

end X

def runChoice {β} (name : String) (seed : UInt64) (k : ∀ [SailChoice], SailChoice.src.α → IO β) : IO β :=
  match name with
  | "trivial" => letI : SailChoice := ⟨trivialChoiceSource⟩; k ()
  | "ones" => letI : SailChoice := ⟨onesChoice⟩; k ()
  | _ => letI : SailChoice := ⟨randChoice⟩; k seed

/-- What the harness evaluates is `step1` under `Host`: for any `Host`, `step1 Host.exe Host.gotSlot s P` is
`Effects.All P` of `Executable.step Host.exe s .done` under `Executable.labels Host.exe Host.gotSlot`
(checked by `rfl` when this file is elaborated). `run` builds exactly these three from the
assembled layout and the GOT table. -/
example [Host] (s : MachineState) (P : MachineState → Prop) :
    step1 Host.exe Host.gotSlot s P =
      (Executable.step Host.exe s .done (Kraken.Executable.labels Host.exe Host.gotSlot)).All P := rfl

@[instance_reducible] def mkLayout (prog : Program) (start : Nat) (sizes : Array Nat) :
    Kraken.Layout prog where
  start := Int64.ofNat start
  instrSize i := max 1 (sizes.getD i 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

def run (spec : Spec) (layoutPath binPath outDir : String) (nRand : Nat) (seed : Nat)
    (patch : List (Nat × Nat)) (km : Option KMut) (choices : List String) (only : Option Nat) : IO Unit := do
  unless checkAllRegs do throw (IO.userError "register list is not complete")
  let (start, sizes) ← readLayout layoutPath
  let kindsTxt ← IO.FS.readFile (layoutPath ++ ".kinds")
  let kinds := (kindsTxt.splitOn "\n" |>.filter (· ≠ "")).toArray
  let bin ← IO.FS.readBinFile binPath
  let code ← IO.ofExcept (mkCode start sizes kinds bin patch)
  let prog ← spec.prog
  -- Host: prog, layout, gotSlot. `step1 Host.exe Host.gotSlot` unfolds to `Executable.step` on
  -- `Host.layout.apply Host.prog` under `Executable.labels Host.exe Host.gotSlot` (WP/Host.lean).
  let layout := mkLayout prog start sizes
  let exe : Executable := layout.apply prog
  let gotAddr (l : String) : Nat := match spec.gots.idxOf? l with
    | some i => gotBase + 8 * i
    | none => 0xdead0000   -- never read: only the listed slots occur in the program
  let labels : Labels := Kraken.Executable.labels exe (fun l => some (Int64.ofNat (gotAddr l)))
  let lbl (l : String) : Nat := (labels.label! l).toUInt64.toNat
  -- Kraken's WellFormedLayout: the image is shorter than 2^64 and no label is defined twice;
  -- check that, and the data sizes.
  let total := sizes.foldl (· + ·) 0
  unless total < 2 ^ 64 do throw (IO.userError "image too large")
  unless (Kraken.Program.labels prog).Nodup do throw (IO.userError "a label is defined twice")
  for i in List.range prog.length do
    match prog[i]? with
    | some (.instr _) => unless sizes.getD i 0 > 0 do throw (IO.userError s!"instr {i} has size 0")
    | some _ => unless layout.size i == sizes.getD i 0 do
        throw (IO.userError s!"directive {i}: Kraken size {layout.size i} ≠ assembled {sizes.getD i 0}")
    | none => pure ()
  for i in List.range (prog.length + 1) do
    unless (exe.addrOf i).toUInt64.toNat == (start + (sizes.toList.take i).foldl (· + ·) 0) % 2 ^ 64 do
      throw (IO.userError s!"addrOf {i} disagrees with the assembled layout")
  let pc0 := match spec.entry with | some l => lbl l | none => start
  let cx : Ctx := { spec, prog, code, exe, labels, pc0, lbl, gotAddr }
  let codeFits := checkCodeFits code
  IO.FS.createDirAll outDir
  let mut results : Array Json := #[]
  -- base state × every choice source, then random states, cycling through the choice sources
  let mut runs : List (Bool × Nat × String) := choices.map fun c => (false, 0, c)
  for i in List.range nRand do runs := runs ++ [(true, i + 1, choices[i % choices.length]!)]
  let sel := match only with
    | some k => (runs.drop k).take 1
    | none => runs
  for (rand, idx, chName) in sel do
    let rseed : UInt64 := mix (seed.toUInt64 * 1000003 + idx.toUInt64)
    let (d, _) := (spec.init lbl rand).run rseed
    -- the loader's image of data directives and GOT slots joins dmem (rodata in dmem, GOT
    -- slots holding the callee's label address, as the witness guard G2 requires)
    let dm := code.dataBytes.foldl (fun m (a, b) => m.insert (BitVec.ofNat 64 a) b.toUInt8) d.dmem
    let dm := spec.gots.foldl (fun m g => put m (gotAddr g) (le 8 (lbl g))) dm
    let s0 : MachineState := ⟨{ d with dmem := dm }, Int64.ofNat pc0⟩
    let regions := [(stackLo, stackSize), (heap, heapSize), (gotBase, 8 * spec.gots.length), (start, total)] ++ spec.extra
    let dom := (regions.flatMap fun (a, n) => (List.range n).map (a + ·)).eraseDups.filter
      (fun a => s0.data.dmem.contains (BitVec.ofNat 64 a))
    unless dom.length == s0.data.dmem.size do
      throw (IO.userError s!"dmem has {s0.data.dmem.size} bytes, {dom.length} found in the regions")
    let tag := if rand then s!"rand{idx}-{chName}" else s!"base-{chName}"
    let trace ← if !rand || idx ≤ 1 then some <$> IO.FS.Handle.mk s!"{outDir}/{spec.name}.{tag}.trace.jsonl" .write else pure none
    let t0 ← IO.monoMsNow
    let res ← runChoice chName rseed fun ch => lockstep cx s0 dom.toArray ch km trace (!rand)
    let t1 ← IO.monoMsNow
    results := results.push (Json.mkObj [("run", tag), ("choice", chName), ("random_state", rand),
      ("seed", toString rseed), ("ms", t1 - t0), ("result", res)])
    let r := res
    IO.println s!"{spec.name} {tag}: R0={r.getObjValD "R0"} neg_failed={(r.getObjValD "neg_failed").getArr?.toOption.map (·.size)} ksteps={r.getObjValD "kraken_steps"} xsteps={r.getObjValD "x86_steps"} viol={(r.getObjValD "violations").getArr?.toOption.map (·.size)} stop={r.getObjValD "stop"} ({t1 - t0} ms)"
  let summary := Json.mkObj [("prog", spec.name), ("expect", spec.expect), ("start", hex start),
    ("sizes", toJson sizes), ("entry", hex pc0), ("CodeFits", toJson codeFits),
    ("gots", toJson (spec.gots.map fun g => (g, hex (gotAddr g), hex (lbl g)))),
    ("instr_bytes", code.instrBytes.size), ("data_bytes", code.dataBytes.size),
    ("patch", toJson patch), ("kmut", toJson (km.map (·.pre))), ("runs", Json.arr results)]
  let suffix := match only with | some k => s!".part{k}" | none => ""
  IO.FS.writeFile s!"{outDir}/{spec.name}.summary{suffix}.json" summary.pretty

end L2

def main (args : List String) : IO Unit := do
  match args with
  | ["list"] => for s in L2.specs do IO.println s!"{s.name} {s.nRandom} {s.expect}"
  | ["att", n, out] => L2.att (← L2.findSpec n) out
  | "run" :: n :: lay :: bin :: out :: nr :: seed :: opts =>
    let patch := opts.filterMap fun o =>
      if o.startsWith "patch=" then
        match ((o.drop 6).toString.splitOn ":") with
        | [a, b] => match L2.parseHex a, L2.parseHex b with
          | .ok x, .ok y => some (x, y) | _, _ => none
        | _ => none
      else none
    let km := (opts.find? (·.startsWith "kmut=")).map fun o => ⟨(o.drop 5).toString⟩
    let choices := ((opts.find? (·.startsWith "choices=")).map fun o =>
      ((o.drop 8).toString.splitOn ",")).getD ["trivial", "ones", "random"]
    let only := (opts.find? (·.startsWith "only=")).map fun o => (o.drop 5).toString.toNat!
    L2.run (← L2.findSpec n) lay bin out nr.toNat! seed.toNat! patch km choices only
  | _ => throw (IO.userError "usage: list | att <prog> <out.s> | run <prog> <layout> <bin> <outdir> <nrandom> <seed> [patch=OFF:BYTE] [kmut=PREFIX] [choices=a,b]")
