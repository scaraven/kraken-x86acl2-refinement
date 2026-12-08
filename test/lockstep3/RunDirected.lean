import Lockstep3.Directed

/-!
Directed (form × flag class) runs (`Lockstep3/Directed.lean`), through the three-way lockstep
check. Run from the repository root:

  L3_OUT=out.jsonl [L3_SHARD=i/N] [L3_PERCLASS=10] [L3_K=10] [L3_ONLY=<form>] \
    timeout 3000 lake env lean test/lockstep3/RunDirected.lean

Only the census forms whose mnemonic writes or reads flags (`Core.flagWriters`) are run.
L3_LIST=1 prints each such form with the classes the generator's search reaches.
-/

open Lean Lockstep3 Lockstep3.Directed

def directedMain : IO Unit := do
  let out := (← IO.getEnv "L3_OUT").getD "test/lockstep3/directed.jsonl"
  let (si, sn) := match ((← IO.getEnv "L3_SHARD").getD "0/1").splitOn "/" with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 1)
  let perClass := ((← IO.getEnv "L3_PERCLASS").getD "10").toNat!
  let K := ((← IO.getEnv "L3_K").getD "10").toNat!
  let seed0 := ((← IO.getEnv "L3_SEED").getD "1").toNat!
  let only ← IO.getEnv "L3_ONLY"
  let tsv ← IO.FS.readFile "test/census/results/forms-llvm.tsv"
  let forms := ((tsv.splitOn "\n").drop 1).filterMap fun l =>
    match l.splitOn "\t" with
    | f :: _ => if f == "" || !flagWriters.contains ((f.splitOn " ").headD "") then none else some f
    | [] => none
  let forms := match only with | some f => forms.filter (· == f) | none => forms
  if (← IO.getEnv "L3_LIST").isSome then
    for f in forms do IO.println s!"{f}\t{(reachable f).map Cls.name}"
    return
  let mine := (forms.zip (List.range forms.length)).filterMap fun (f, i) => if i % sn == si then some f else none
  let h ← IO.FS.Handle.mk out .write
  for f in mine do
    let rs ← runFormD f perClass K seed0 ["trivial", "ones", "random"] { blockEval := true }
    for r in rs do h.putStrLn r.compress
    h.flush
    IO.eprintln s!"done {f}: {rs.size} runs"

#eval directedMain
