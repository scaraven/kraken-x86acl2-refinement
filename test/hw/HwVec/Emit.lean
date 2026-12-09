import Lockstep3.Core

/-!
# Hardware test vectors from lockstep3 states (`test/hw`, `doc/evidence/hw-model.md`)

`hook` is installed as `Lockstep3.Opts.onStep`. At every step lockstep3 executes, it writes one
JSON line: the Kraken pre-state `s` (16 GPRs, rip, rflags, the bytes of `L` as contiguous
regions), the instruction bytes at rip (from `codeList Enc.enc hints`, i.e. `Enc.enc`), the
x86isa model's result of `runN n` from `buildσ cl L s c` under four choice sources (trivial,
all-ones, two seeded random), the bits on which those results differ (the model's undefined
bits on this input), and Kraken's `step1` outcome set (`Check.leafList` with lockstep3's word
candidates, `Check.anyFail`, and whether the tree has a word-valued `undefined`, for which the
listed leaves are only a sample).

Post-states are written as differences from the pre-state (changed GPRs, changed bytes of `L`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Check KrakenRefinement.Exec Lockstep3
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace HwVec

def regName : Reg64 → String
  | .rax => "rax" | .rbx => "rbx" | .rcx => "rcx" | .rdx => "rdx" | .rsi => "rsi" | .rdi => "rdi"
  | .rsp => "rsp" | .rbp => "rbp" | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

def hexByte (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[(b >>> 4).toNat]!, d[(b &&& 15).toNat]!]

def hexBytes (bs : List UInt8) : String := String.join (bs.map hexByte)

/-- Contiguous runs of the sorted addresses `as`, with the bytes `get a`. -/
def regions (as : List Nat) (get : Nat → UInt8) : List (Nat × List UInt8) :=
  let rec go : List Nat → Option (Nat × Nat × Array UInt8) → Array (Nat × List UInt8) →
      Array (Nat × List UInt8)
    | [], none, acc => acc
    | [], some (st, _, bs), acc => acc.push (st, bs.toList)
    | a :: rest, none, acc => go rest (some (a, a, #[get a])) acc
    | a :: rest, some (st, last, bs), acc =>
      if a == last + 1 then go rest (some (st, a, bs.push (get a))) acc
      else go rest (some (a, a, #[get a])) (acc.push (st, bs.toList))
  (go as none #[]).toList

def regionsJson (rs : List (Nat × List UInt8)) : Json :=
  Json.arr (rs.toArray.map fun (a, bs) => Json.arr #[toJson (hex a), toJson (hexBytes bs)])

/-- A word-valued `undefined` somewhere in the tree (Booleans and flags enumerated). If there is
one, `leafList` lists only the leaves for the candidate words. -/
partial def hasWordUndef : Effects → Bool
  | @Effects.undefined _ t k => match t, k with
    | .bool, k => hasWordUndef (k false) || hasWordUndef (k true)
    | .statusFlags, k => (List.range 64).any fun i => hasWordUndef (k (flagsOfNat i))
    | .bitvec _, _ => true
    | .avx_bitvec _, _ => true
  | .require_read_access _ k => hasWordUndef (k ())
  | .require_write_access _ k => hasWordUndef (k ())
  | .require_exec_access _ k => hasWordUndef (k ())
  | _ => false

/-- A Kraken state as a difference from the pre-state `s`. -/
def kDiff (L : List Nat) (s x : MachineState) : Json :=
  let regs := allReg64.filterMap fun r =>
    let v := x.data.regs.get64 r
    if v == s.data.regs.get64 r then none else some (regName r, toJson (hex v.toNat))
  let mem := L.filterMap fun a =>
    let k := BitVec.ofNat 64 a
    match x.data.dmem[k]?, s.data.dmem[k]? with
    | some b, some b0 => if b == b0 then none else some (Json.arr #[toJson (hex a), toJson b.toNat])
    | some b, none => some (Json.arr #[toJson (hex a), toJson b.toNat])
    | none, some _ => some (Json.arr #[toJson (hex a), Json.null])
    | none, none => none
  let zmm := if x.data.zmms == s.data.zmms then [] else [("zmm_changed", toJson true)]
  Json.mkObj ([("regs", Json.mkObj regs), ("rip", toJson (hex x.pc.toBitVec.toNat)),
    ("rflags", toJson (hex (rflagsOf x.data).toNat)), ("mem", Json.arr mem.toArray)] ++ zmm)

section X
variable [SailChoice]

/-- The model's result as a difference from the pre-state; `frame` is lockstep3's `frameB`. -/
def xDiff (L : List Nat) (s : MachineState) (σ : XState) (r : Except String XState) : Json :=
  match r with
  | .error e => Json.mkObj [("ok", toJson false), ("err", toJson e)]
  | .ok σ' =>
    let regs := allReg64.filterMap fun r =>
      match xgpr σ' r with
      | some v => if v == s.data.regs.get64 r then none else some (regName r, toJson (hex v.toNat))
      | none => some (regName r, Json.null)
    let mem := L.filterMap fun a =>
      let k := BitVec.ofNat 64 a
      let pre := s.data.dmem[k]?
      match (σ'.mem[memKey k]? : Option (BitVec 8)) with
      | some b => if pre.map (·.toNat) == some b.toNat then none else some (Json.arr #[toJson (hex a), toJson b.toNat])
      | none => if pre.isSome then some (Json.arr #[toJson (hex a), Json.null]) else none
    let zmm := if decide (σ'.regs.get? .zmms = σ.regs.get? .zmms) then [] else [("zmm_changed", toJson true)]
    Json.mkObj ([("ok", toJson true), ("regs", Json.mkObj regs), ("rip", toJson ((xrip σ').map hex)),
      ("rflags", toJson ((xflags σ').map (hex ·.toNat))), ("mem", Json.arr mem.toArray),
      ("frame", toJson (frameB (L.map (BitVec.ofNat 64)) s σ σ'))] ++ zmm)

/-- The trivial-source model successor's GPR values (lockstep3's word candidates). -/
def postWords (σ' : XState) : List Nat := allReg64.filterMap fun r => (xgpr σ' r).map (·.toNat)

end X

/-- The four choice sources: name for `runChoice`, seed, label. -/
def sources : List (String × UInt64 × String) :=
  [("trivial", 0, "trivial"), ("ones", 0, "ones"), ("random", 0x1234567, "random1"), ("random", 0xfeedface, "random2")]

def parseHexStr (h : String) : Nat :=
  (h.drop 2).toString.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

/-- The changed bytes of a model result, as (address, value) strings. -/
def memPairs (j : Json) : List (String × String) :=
  match (j.getObjValD "mem").getArr? with
  | .ok a => a.toList.filterMap fun e => match e.getArrVal? 0, e.getArrVal? 1 with
    | .ok x, .ok y => some (x.compress, y.compress)
    | _, _ => none
  | .error _ => []

/-- Bits of the model results that differ between choice sources: rflags bits (as a mask),
GPR names (and `rip`), memory addresses; `faults` lists the sources whose model run failed. -/
def undefOf (rs : List (String × Json)) : Json := Id.run do
  let oks := rs.filter fun (_, j) => j.getObjValD "ok" == toJson true
  let flagsOf (j : Json) : Nat := match (j.getObjValD "rflags").getStr? with
    | .ok h => parseHexStr h | .error _ => 0
  let mut flagMask : Nat := 0
  let mut regs : List String := []
  let mut mem : List String := []
  if let some (_, j0) := oks.head? then
    let m0 := memPairs j0
    for (_, j) in oks.drop 1 do
      flagMask := flagMask ||| (flagsOf j0 ^^^ flagsOf j)
      for r in allReg64 do
        if ((j0.getObjValD "regs").getObjValD (regName r)) != ((j.getObjValD "regs").getObjValD (regName r)) then
          regs := regs ++ [regName r]
      if (j.getObjValD "rip") != (j0.getObjValD "rip") then regs := regs ++ ["rip"]
      let m := memPairs j
      for (a, _) in m0 ++ m do
        if m0.lookup a != m.lookup a then mem := mem ++ [a]
  let faults := rs.filterMap fun (n, j) => if j.getObjValD "ok" == toJson true then none else some n
  return Json.mkObj [("flags_mask", toJson (hex flagMask)), ("regs", toJson regs.eraseDups),
    ("mem", toJson mem.eraseDups), ("faults", toJson faults)]

/-- Per-run metadata and a step counter, set by the driver before each lockstep run. -/
structure Ctx where
  out : IO.FS.Handle
  info : IO.Ref Json
  step : IO.Ref Nat
  /-- Emit every `stride`-th step of a run (1 = every step). -/
  stride : Nat := 1
  count : IO.Ref Nat

/-- The `onStep` hook. -/
def hook (cx : Ctx) : ∀ [Host], (Nat → Enc.Hint) → List (BitVec 64 × UInt8) → List (BitVec 64) →
    MachineState → Nat → Nat → IO Unit := fun _hints cl L s k n => do
  let i ← cx.step.modifyGet fun i => (i, i + 1)
  if i % cx.stride != 0 then return
  let labels : Labels := inferInstance
  let some c := Host.exe.program[k]? | return
  let d := c.directive
  let lo := (Host.addrOf k).toBitVec.toNat
  let size := c.size
  let code := (cl.filter fun (a, _) => lo ≤ a.toNat && a.toNat < lo + size).map (·.2)
  let Ln := (L.map (·.toNat)).mergeSort (· ≤ ·)
  let get (a : Nat) : UInt8 := (s.data.dmem[BitVec.ofNat 64 a]?).getD 0
  let pre := Json.mkObj [
    ("regs", Json.mkObj (allReg64.map fun r => (regName r, toJson (hex (s.data.regs.get64 r).toNat)))),
    ("rip", toJson (hex lo)), ("rflags", toJson (hex (rflagsOf s.data).toNat)),
    ("mem", regionsJson (regions Ln get))]
  -- the model under each source
  let mut models : List (String × Json) := []
  let mut words : List Nat := []
  for (nm, seed, lab) in sources do
    let (j, w) ← runChoice nm seed fun ch => do
      let σ := buildσ cl L s ch
      let r := runModel n σ
      pure (xDiff Ln s σ r, match r with | .ok σ' => postWords σ' | .error _ => [])
    models := models ++ [(lab, j)]
    if lab == "trivial" then words := w
  -- Kraken's step1 tree
  let es := Executable.step Host.exe s .done labels
  let ws := [0, 2 ^ 64 - 1] ++ words
  let fails := anyFail ws es
  let leaves := ((leafList ws es).map fun x => (kDiff Ln s x).compress).eraseDups
  let kj := Json.mkObj [("fails", toJson fails), ("word_undef", toJson (hasWordUndef es)),
    ("leaves", Json.arr (leaves.toArray.filterMap fun t => (Json.parse t).toOption))]
  let info ← cx.info.get
  let id ← cx.count.modifyGet fun c => (c, c + 1)
  let v := info.mergeObj (Json.mkObj [("id", toJson id), ("run_step", toJson i),
    ("form", toJson (directiveForm d)), ("text", toJson (Kraken.X64.ATT.directive d)),
    ("code", Json.arr #[toJson (hex lo), toJson (hexBytes code)]), ("n", toJson n), ("pre", pre),
    ("model", Json.mkObj models), ("model_undef", undefOf models), ("kraken", kj)])
  cx.out.putStrLn v.compress

end HwVec
