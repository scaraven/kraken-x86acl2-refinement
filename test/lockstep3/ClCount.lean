import Lockstep3.Directed

/-!
Recomputes the `cl` count and source text of ext-mode (`L3_CELLS`) programs from their seeds
(results/cells.md, count split). Input `L3_SEEDS`: lines `form<TAB>target<TAB>seed` (from the
rows of results/cells.jsonl.gz); output `L3_OUT`: lines `form<TAB>seed<TAB>count<TAB>src` with
newlines in `src` written as `|`.

  L3_SEEDS=seeds.tsv L3_OUT=counts.tsv timeout 900 lake env lean test/lockstep3/ClCount.lean
-/

open Lockstep3 Lockstep3.Forms Lockstep3.Directed

def parseCls (n : String) : Cls :=
  let d (i : Nat) := (n.toList.getD i '0') == '1'
  (d 1, d 3, d 5, d 7)

def clCountMain : IO Unit := do
  let some inp ← IO.getEnv "L3_SEEDS" | throw (IO.userError "L3_SEEDS not set")
  let some outp ← IO.getEnv "L3_OUT" | throw (IO.userError "L3_OUT not set")
  let ls := (← IO.FS.readFile inp).splitOn "\n" |>.filter (· ≠ "")
  let mut out := ""
  for l in ls do
    match l.splitOn "\t" with
    | [k, c, s] =>
      let r := (genDirected k 10 (parseCls c) true).run s.toNat!.toUInt64
      let src := r.1.1
      let needs : Needs := r.1.2.1
      let cnt : Nat := match needs.regVals.find? (fun (p : String × Nat) => p.1 == "rcx") with
        | some p => p.2
        | none => 999
      out := out ++ s!"{k}\t{s}\t{cnt}\t{src.replace "\n" "|"}\n"
    | _ => pure ()
  IO.FS.writeFile outp out

#eval clCountMain
