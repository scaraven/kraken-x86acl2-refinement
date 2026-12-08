import Lockstep3.Directed

/-!
Directed (form × flag class) runs (`Lockstep3/Directed.lean`), through the three-way lockstep
check. Run from the repository root:

  L3_OUT=out.jsonl [L3_SHARD=i/N] [L3_PERCLASS=10] [L3_K=10] [L3_ONLY=<form>] \
    timeout 3000 lake env lean test/lockstep3/RunDirected.lean

Only the census forms whose mnemonic writes or reads flags (`Core.flagWriters`) are run.
L3_LIST=1 prints each such form with the classes the generator's search reaches.

L3_CELLS=<file> (pass 3) runs only the (form, class) cells listed in the file, one
`form<TAB>class` line each (class as `C1Z0S0O1`), in `ext` mode (`Directed.pickValX`, counts 0
and 64 for `cl` forms, 4000 search tries), with its own seed range. Shards split the forms.
L3_CNT0=1 (pass 4, with L3_CELLS) draws every `cl` count as 0 or 64 (flags kept), for the
classes only a zero count reaches; the rows carry `"cnt0": true`. Use L3_SEED=2 for its seeds.
-/

open Lean Lockstep3 Lockstep3.Directed

/-- `C1Z0S0O1` → `(true, false, false, true)`. -/
def Cls.parse (n : String) : Cls :=
  let d (i : Nat) := (n.toList.getD i '0') == '1'
  (d 1, d 3, d 5, d 7)

def directedMain : IO Unit := do
  let out := (← IO.getEnv "L3_OUT").getD "test/lockstep3/directed.jsonl"
  let (si, sn) := match ((← IO.getEnv "L3_SHARD").getD "0/1").splitOn "/" with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 1)
  let perClass := ((← IO.getEnv "L3_PERCLASS").getD "10").toNat!
  let K := ((← IO.getEnv "L3_K").getD "10").toNat!
  let seed0 := ((← IO.getEnv "L3_SEED").getD "1").toNat!
  let only ← IO.getEnv "L3_ONLY"
  let cnt0 := (← IO.getEnv "L3_CNT0").isSome
  let tsv ← IO.FS.readFile "test/census/results/forms-llvm.tsv"
  let forms := ((tsv.splitOn "\n").drop 1).filterMap fun l =>
    match l.splitOn "\t" with
    | f :: _ => if f == "" || !flagWriters.contains ((f.splitOn " ").headD "") then none else some f
    | [] => none
  let forms := match only with | some f => forms.filter (· == f) | none => forms
  if (← IO.getEnv "L3_LIST").isSome then
    for f in forms do IO.println s!"{f}\t{(reachable f).map Cls.name}"
    return
  let cells : Option (List (String × Cls)) ← match ← IO.getEnv "L3_CELLS" with
    | none => pure none
    | some f => do
      let ls := (← IO.FS.readFile f).splitOn "\n" |>.filter (· ≠ "")
      pure (some (ls.filterMap fun l => match l.splitOn "\t" with
        | [k, c] => some (k, Cls.parse c)
        | _ => none))
  let forms := match cells with
    | some cs => forms.filter fun f => cs.any (·.1 == f)
    | none => forms
  let mine := (forms.zip (List.range forms.length)).filterMap fun (f, i) => if i % sn == si then some f else none
  let h ← IO.FS.Handle.mk out .write
  for f in mine do
    let targets := cells.map fun cs => cs.filterMap fun (k, c) => if k == f then some c else none
    let rs ← runFormD f perClass K seed0 ["trivial", "ones", "random"] { blockEval := true } targets cnt0
    for r in rs do h.putStrLn r.compress
    h.flush
    IO.eprintln s!"done {f}: {rs.size} runs"

#eval directedMain
