import Lockstep3.Core

/-!
Stage E13a: the x86isa model executed on the `mulx` cases of `EmitMulx.lean` (the same bytes and
start registers the CPU ran in `run_mulx.sh`). For each line of `cases.tsv` the model starts with
the line's sixteen GPRs (rsp := lockstep3's `rsp0`, never an operand of these cases), the bytes at
`pc0`, and runs one step under the trivial choice source. It must reach the line's Kraken result
in the fifteen GPRs other than rsp, leave rsp and rflags unchanged and set rip to `pc0 + length`.
CPU = Kraken is `check_mulx.py`'s check, so together the three agree on these cases. Run from the
repository root, after `lake build Lockstep3`:

  HW_CASES=WORKDIR/cases.tsv timeout 900 lake env lean test/hw/vex/ModelMulx.lean

With `HW_MUTATE=1` (self-test) the expected registers are the start registers, as if the step
changed nothing: every case whose Kraken result differs from its start must then differ.
-/

open Lean KrakenRefinement KrakenRefinement.Check Lockstep3
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

def gprs : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11,
  .r12, .r13, .r14, .r15]

def pc0 : Nat := 0x401000

/-- lockstep3's `rsp0` (`Lockstep3/Forms.lean`). -/
def rsp0 : Nat := 0x7ffecafee1f8

def hexv (v : String) : Nat :=
  String.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0 v

def bytesOf (s : String) : List UInt8 :=
  let cs := s.toList
  (List.range (cs.length / 2)).map fun j =>
    (hexv (String.ofList [cs.getD (2 * j) '0', cs.getD (2 * j + 1) '0'])).toUInt8

/-- `none` when the model reaches the line's Kraken result, else the first difference. -/
def checkLine [SailChoice] (c : SailChoice.src.α) (mutate : Bool) (l : String) :
    Option String := Id.run do
  let f := (l.splitOn "\t").filter (· != "")
  let name := f.getD 0 "?"
  let bs := bytesOf (f.getD 1 "")
  let before := (f.drop 2).take 16 |>.map hexv
  let after := (f.drop (if mutate then 2 else 18)).take 16 |>.map hexv
  if before.length != 16 || after.length != 16 then return some s!"{name}: bad line"
  let mut rg : Reg64s := {}
  for k in List.range 16 do
    rg := rg.set64 (gprs.getD k .rax)
      (BitVec.ofNat 64 (if k = 4 then rsp0 else before.getD k 0))
  let (cf, af, sf) := (true, true, true)
  let status : StatusFlags := { cf, pf := false, af, zf := false, sf, of := false }
  let s0 : MachineState := ⟨{ regs := rg, zmms := {}, status, df := false, dmem := ∅ },
    Int64.ofNat pc0⟩
  let cl := (List.range bs.length).map fun j => (BitVec.ofNat 64 (pc0 + j), bs.getD j 0)
  let σ := buildσ cl [] s0 c
  match runModel 1 σ with
  | .error e => return some s!"{name}: {e}"
  | .ok τ =>
    for k in List.range 16 do
      let want := if k = 4 then rsp0 else after.getD k 0
      if (xgpr τ (gprs.getD k .rax)).map (·.toNat) != some want then
        return some s!"{name}: register {k}"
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
