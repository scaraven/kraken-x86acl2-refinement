import Lockstep3.Forms

/-!
Random short programs per census form, through the three-way lockstep check. Run from the
repository root (environment variables, since `KrakenRunnerX64` declares `main`):

  L3_OUT=out.jsonl [L3_SHARD=i/N] [L3_NSTATES=12] [L3_K=10] [L3_KMUT=flag:add] [L3_ONLY=<form>] \
    timeout 3000 lake env lean test/lockstep3/RunForms.lean

Forms come from `test/census/results/forms-llvm.tsv` (column 1). One JSON line per run.
-/

open Lean Lockstep3 Lockstep3.Forms

def parseKMut (s : String) : Option KMut :=
  match s.splitOn ":" with
  | ["flag", p] => some (.flag p)
  | ["store", p] => some (.store p)
  | ["jump", p] => some (.jump p)
  | ["succ", p] => some (.succ p)
  | _ => none

def formsMain : IO Unit := do
  let out := (← IO.getEnv "L3_OUT").getD "test/lockstep3/forms.jsonl"
  let (si, sn) := match ((← IO.getEnv "L3_SHARD").getD "0/1").splitOn "/" with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 1)
  let nStates := ((← IO.getEnv "L3_NSTATES").getD "12").toNat!
  let K := ((← IO.getEnv "L3_K").getD "10").toNat!
  let seed0 := ((← IO.getEnv "L3_SEED").getD "1").toNat!
  let kmut := (← IO.getEnv "L3_KMUT").bind parseKMut
  let only ← IO.getEnv "L3_ONLY"
  let tsv ← IO.FS.readFile "test/census/results/forms-llvm.tsv"
  let forms := ((tsv.splitOn "\n").drop 1).filterMap fun l =>
    match l.splitOn "\t" with
    | f :: _ => if f == "" then none else some f
    | [] => none
  let forms := match only with | some f => forms.filter (· == f) | none => forms
  let mine := (forms.zip (List.range forms.length)).filterMap fun (f, i) => if i % sn == si then some f else none
  let h ← IO.FS.Handle.mk out .write
  for f in mine do
    let rs ← runForm f nStates K seed0 ["trivial", "ones", "random"] { kmut, blockEval := kmut.isNone }
    for r in rs do h.putStrLn r.compress
    h.flush
    IO.eprintln s!"done {f}: {rs.size} runs"

#eval formsMain
