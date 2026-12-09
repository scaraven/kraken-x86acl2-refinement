import Lockstep3.Core

/-!
Stage E14: the x86isa model executed on the `paddd`/`pshufd` cases of `EmitArith.lean` (the
same bytes and start registers the CPU ran in `run_arith.sh`). For each line of `cases.tsv` the
model starts with zmm0..zmm15 := `EmitArith.lean`'s `seed` (restated here as `seedVal`), the bytes
at `pc0`, and runs one step under the trivial choice source. It must reach the line's Kraken
result in all 512 bits of zmm0..zmm15, leave rflags unchanged and set rip to `pc0 + length`.
CPU = Kraken is `check_arith.py`'s check, so together the three agree on these cases. Run from the repository
root, after `lake build Lockstep3.Core`:

  HW_CASES=WORKDIR/cases.tsv timeout 900 lake env lean test/hw/sse/arith/ModelArith.lean

With `HW_MUTATE=1` (self-test) the expected registers are the start registers, as if the step
changed nothing: every case whose Kraken result differs from its start must then differ.
-/

open Lean KrakenRefinement KrakenRefinement.Check Lockstep3
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

def regs : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10,
  .mm11, .mm12, .mm13, .mm14, .mm15]

def pc0 : Nat := 0x401000

def seedByte (k j : Nat) : Nat := (k * 53 + j * 7 + 1) % 256

def seedVal (k : Nat) : Nat := (List.range 64).foldr (fun j acc => acc * 256 + seedByte k j) 0

def hexv (v : String) : Nat :=
  String.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0 v

def bytesOf (s : String) : List Nat :=
  let cs := s.toList
  (List.range (cs.length / 2)).map fun j =>
    hexv (String.ofList [cs.getD (2 * j) '0', cs.getD (2 * j + 1) '0'])

/-- The value whose little-endian bytes are `bs`. -/
def leVal (bs : List Nat) : Nat := bs.foldr (fun b acc => acc * 256 + b) 0

/-- `none` when the model reaches the line's Kraken result, else the first difference. -/
def checkLine [SailChoice] (c : SailChoice.src.α) (mutate : Bool) (l : String) :
    Option String := Id.run do
  let f := (l.splitOn "\t").filter (· != "")
  let name := f.getD 0 "?"
  let bs := bytesOf (f.getD 1 "")
  let after := (f.drop 5).take 16 |>.map fun z => leVal (bytesOf z)
  if after.length != 16 then return some s!"{name}: bad line"
  let want (k : Nat) := if mutate then seedVal k else after.getD k 0
  let z : RegZmms :=
    (List.range 16).foldl (fun z k => z.set512 (regs.getD k .mm0) (BitVec.ofNat 512 (seedVal k)))
      {}
  let (cf, zf) := (false, false)
  let status : StatusFlags := { cf, pf := false, af := false, zf, sf := false, of := false }
  let s0 : MachineState := ⟨{ regs := {}, zmms := z, status, df := false, dmem := ∅ },
    Int64.ofNat pc0⟩
  let cl := (List.range bs.length).map fun j => (BitVec.ofNat 64 (pc0 + j), (bs.getD j 0).toUInt8)
  let σ := buildσ cl [] s0 c
  match runModel 1 σ with
  | .error e => return some s!"{name}: {e}"
  | .ok τ =>
    let some (zs : Vector (BitVec 512) 32) := τ.regs.get? .zmms | return some s!"{name}: no zmms"
    for k in List.range 16 do
      if (zs.toList.getD k 0).toNat != want k then return some s!"{name}: zmm{k}"
    if xrip τ != some (pc0 + bs.length) then return some s!"{name}: rip"
    if xflags τ != xflags σ then return some s!"{name}: rflags"
    return none

def modelMain : IO Unit := do
  let some path ← IO.getEnv "HW_CASES" | throw (IO.userError "HW_CASES not set")
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (· != "")
  let mutate := (← IO.getEnv "HW_MUTATE").isSome
  runChoice "trivial" (mix 7) fun c => do
    let mut ok := 0
    let mut bad := 0
    for l in lines do
      match checkLine c mutate l with
      | none => ok := ok + 1
      | some e => bad := bad + 1; if !mutate then IO.println e
    IO.println s!"model = Kraken: {ok} agree, {bad} differ"

#eval modelMain
