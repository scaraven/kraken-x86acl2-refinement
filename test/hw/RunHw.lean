import Lockstep3.Directed
import HwVec.Emit

/-!
Hardware vectors (`HwVec.Emit`) from lockstep3 runs of generated programs. Run from the
repository root (interpreted, as lockstep3: `KrakenRunnerX64` declares `main`):

  HW_MODE=forms|directed|sweep HW_OUT=v.jsonl [HW_SHARD=i/N] [HW_NSTATES=12] [HW_K=10]
    [HW_PERCLASS=2] timeout 3000 lake env lean test/hw/RunHw.lean

* `forms`: lockstep3's random programs per census form (`Forms.runForm`, `HW_NSTATES` start
  states of `HW_K` instances; seeds as `RunForms.lean`, L3_SEED 1).
* `directed`: lockstep3's directed programs per (flag form, target class)
  (`Directed.runFormD`, `HW_PERCLASS` start states per reachable class).
* `sweep`: one-instruction programs: shifts and rotates (`shl shr sar rol ror` at 8/16/32/64
  bits, `shrd` at 64) over counts 0, 1, width-1, width, > width and masked counts, by `%cl` and
  by immediate, on edge values, with all-clear and all-set start flags; and the census's five
  `imm8:int` shift forms by immediates that are 0 modulo the count mask, under all 16 start
  classes of CF, ZF, SF, OF (the 28 zero-count cells lockstep3 did not observe).
Every run walks under the trivial choice source only; each vector carries the model under four.
-/

open Lean KrakenRefinement KrakenRefinement.Check Lockstep3 Lockstep3.Forms

namespace HwRun

def shardOf {α} (xs : List α) (si sn : Nat) : List α :=
  (xs.zip (List.range xs.length)).filterMap fun (x, i) => if i % sn == si then some x else none

/-- Parse, lay out and run one program through lockstep3 with the hook (as `Forms.runForm`). -/
def runSrc (src : String) (needs : Needs) (seed : UInt64) (opts : Opts) : IO (Option String) := do
  let prog ← try Kraken.X64.Parser.parse src catch e => return some s!"parse: {e}"
  let hintF : Nat → Enc.Hint := fun _ => {}
  let got : Label → Option Int64 := fun _ => some (Int64.ofNat gotAddr)
  match fixSizes prog codeStart hintF got (prog.toArray.map fun _ => 4) with
  | .error e => return some s!"layout: {e}"
  | .ok sizes =>
    match mkHost prog codeStart sizes got with
    | .error e => return some s!"host: {e}"
    | .ok h =>
      let _ ← @runWith h "sweep" hintF needs seed ["trivial"] opts
      return none

def mask (w : Nat) : Nat := 2 ^ w - 1

/-- Destination values at width `w`: 0, 1, the sign bit, all-ones, alternating bits, sign bit
plus 1, and a random value. -/
def values (w : Nat) : Rng (List Nat) := do
  pure [0, 1, 2 ^ (w - 1), mask w, mask w / 3, 2 ^ (w - 1) + 1, ← bits w]

/-- A 64-bit register value whose low `w` bits are `v` (the rest random). -/
def place (w v : Nat) : Rng Nat := do
  if w == 64 then pure v else pure (((← bits 64) >>> w <<< w) ||| v)

def dests : List String := ["rax", "rbx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

structure Case where
  tags : Json
  src : String
  needs : Needs

def prog1 (line : String) : String := s!"start:\n  {line}\nend:\n  nop\nF:\n  ret\n"

/-- The shift/rotate count sweep. -/
def countSweep : Rng (List Case) := do
  let mut out : Array Case := #[]
  for mn in ["shl", "shr", "sar", "rol", "ror"] do
    for w in [8, 16, 32, 64] do
      let clCounts := [0, 1, 2, w - 1, w, w + 1, 31, 32, 33, 63, 64, 65, 127, 128, 255, 0x101, 0x140]
      let immCounts := [1, 0, 2, w - 1, w, w + 1, 9, 17, 31, 32, 33, 63, 64, 65, 127, 128, 192, 255]
      for (kind, cnts) in [("cl", clCounts), ("imm", immCounts)] do
        for c in cnts.eraseDups do
          for v in ← values w do
            for fl in [false, true] do
              let d ← pickL dests
              let dv ← place w v
              let line := if kind == "cl" then s!"{mn}{suffix w} %cl, %{regAt w d}"
                else s!"{mn}{suffix w} ${c}, %{regAt w d}"
              let rv := [(d, dv)] ++ (if kind == "cl" then [("rcx", c)] else [])
              let tags := Json.mkObj [("suite", toJson "sweep"), ("sweep", toJson "count"),
                ("mn", toJson mn), ("w", toJson w), ("kind", toJson kind), ("count", toJson c),
                ("value", toJson (hex v)), ("flags_in", toJson (if fl then "set" else "clear"))]
              let needs : Needs := { regVals := rv, flags := some (fl, fl, fl, fl) }
              out := out.push ⟨tags, prog1 line, needs⟩
  -- shrd r64, r64, cl (the census's double shift)
  for c in [0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 255, 0x101, 0x140] do
    for v in ← values 64 do
      for fl in [false, true] do
        let d ← pickL dests
        let s ← pickL (dests.erase d)
        let sv ← pickL (← values 64)
        let tags := Json.mkObj [("suite", toJson "sweep"), ("sweep", toJson "count"),
          ("mn", toJson "shrd"), ("w", toJson 64), ("kind", toJson "cl"), ("count", toJson c),
          ("value", toJson (hex v)), ("flags_in", toJson (if fl then "set" else "clear"))]
        let needs : Needs := { regVals := [(d, v), (s, sv), ("rcx", c)], flags := some (fl, fl, fl, fl) }
        out := out.push ⟨tags, prog1 s!"shrdq %cl, %{s}, %{d}", needs⟩
  return out.toList

/-- The census's five `imm8:int` shift forms by immediates that are 0 modulo the count mask
(the flags are kept), under all 16 start classes. -/
def zeroCountCells : Rng (List Case) := do
  let mut out : Array Case := #[]
  for (mn, w) in [("shl", 64), ("shr", 64), ("shr", 32), ("shl", 32), ("shl", 8)] do
    let imms := if w == 64 then [0, 64, 128, 192] else [0, 32, 64, 96, 128, 160, 192, 224]
    for c in imms do
      for i in List.range 16 do
        let t := Directed.Cls.ofNat i
        let d ← pickL dests
        let dv ← place w (← bits w)
        let tags := Json.mkObj [("suite", toJson "sweep"), ("sweep", toJson "zerocount"),
          ("mn", toJson mn), ("w", toJson w), ("kind", toJson "imm"), ("count", toJson c),
          ("target", toJson (Directed.Cls.name t))]
        let needs : Needs := { regVals := [(d, dv)], flags := some t }
        out := out.push ⟨tags, prog1 s!"{mn}{suffix w} ${c}, %{regAt w d}", needs⟩
  return out.toList

end HwRun

open HwRun in
def hwMain : IO Unit := do
  let mode := (← IO.getEnv "HW_MODE").getD "forms"
  let outF := (← IO.getEnv "HW_OUT").getD "hw.jsonl"
  let (si, sn) := match ((← IO.getEnv "HW_SHARD").getD "0/1").splitOn "/" with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 1)
  let nStates := ((← IO.getEnv "HW_NSTATES").getD "12").toNat!
  let K := ((← IO.getEnv "HW_K").getD "10").toNat!
  let perClass := ((← IO.getEnv "HW_PERCLASS").getD "2").toNat!
  let only ← IO.getEnv "HW_ONLY"
  let out ← IO.FS.Handle.mk outF .write
  let info ← IO.mkRef (Json.mkObj [])
  let cx : HwVec.Ctx := { out, info, step := ← IO.mkRef 0, count := ← IO.mkRef 0 }
  let opts : Opts := { blockEval := false, onStep := some (HwVec.hook cx) }
  let tsv ← IO.FS.readFile "test/census/results/forms-llvm.tsv"
  let forms := ((tsv.splitOn "\n").drop 1).filterMap fun l =>
    match l.splitOn "\t" with
    | f :: _ => if f == "" then none else some f
    | [] => none
  let forms := match only with | some f => forms.filter (· == f) | none => forms
  let errs ← IO.mkRef (0 : Nat)
  match mode with
  | "forms" =>
    for f in shardOf forms si sn do
      info.set (Json.mkObj [("suite", toJson "forms"), ("census_form", toJson f), ("shard", toJson s!"{si}/{sn}")])
      let rs ← runForm f nStates K 1 ["trivial"] opts
      for r in rs do if (r.getObjVal? "error").isOk then errs.modify (· + 1); IO.eprintln s!"error {f}: {r.compress}"
      IO.eprintln s!"done {f}: {rs.size} runs"
  | "directed" =>
    let fl := forms.filter fun f => flagWriters.contains ((f.splitOn " ").headD "")
    for f in shardOf fl si sn do
      info.set (Json.mkObj [("suite", toJson "directed"), ("census_form", toJson f), ("shard", toJson s!"{si}/{sn}")])
      let rs ← Directed.runFormD f perClass K 1 ["trivial"] opts
      for r in rs do if (r.getObjVal? "error").isOk then errs.modify (· + 1); IO.eprintln s!"error {f}: {r.compress}"
      IO.eprintln s!"done {f}: {rs.size} runs"
  | _ =>
    let (cases, _) := (do pure ((← countSweep) ++ (← zeroCountCells))).run (mix 4242)
    let mine := shardOf (cases.zip (List.range cases.length)) si sn
    for (c, i) in mine do
      info.set (c.tags.setObjVal! "case" (toJson i))
      if let some e ← runSrc c.src c.needs (mix (i.toUInt64 + 99)) opts then
        errs.modify (· + 1)
        IO.eprintln s!"error case {i} {c.tags.compress}: {e}"
    IO.eprintln s!"sweep shard {si}/{sn}: {mine.length} cases"
  IO.eprintln s!"errors: {← errs.get}, vectors: {← cx.count.get}"

#eval hwMain
