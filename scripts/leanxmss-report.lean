import KrakenRefinement.Programs.Census
import Kraken.X64.PrintATT

/-!
# Report (a script, not part of any Lake target): the batch instructions by mnemonic

Run, after `lake build KrakenRefinement.Programs`:
`timeout 600 lake env lean scripts/leanxmss-report.lean`.

For each batch classifier B1..B6 of `Programs/Census.lean` (`batchBs` after `pilotB`, `lib7B`):
every instruction of the eight programs that `nowB` does not accept and the classifier does,
grouped by its AT&T mnemonic, with the count and the programs it occurs in.
-/

open KrakenRefinement.Programs

def names : List String :=
  ["memcpy", "memset", "xmss_verify", "keccak_f", "update", "finalize", "layer_read", "wots_leaf"]

def mnemonic (i : Instr) : String :=
  ((Kraken.X64.ATT.instr i).trimAscii.toString.splitOn " ").head!

#eval show IO Unit from do
  for (b, k) in (batchBs.drop 2).zipIdx do
    let mut rows : List (String × Nat × List String) := []
    for (p, n) in programs.zip names do
      for d in p do
        let .instr i := d | continue
        if !nowB i && b i then
          let m := mnemonic i
          rows := match rows.find? (·.1 == m) with
            | some _ => rows.map fun r =>
                if r.1 == m then (r.1, r.2.1 + 1, if r.2.2.contains n then r.2.2 else r.2.2 ++ [n])
                else r
            | none => rows ++ [(m, 1, [n])]
    IO.println s!"B{k + 1}: {(rows.map (·.2.1)).sum}"
    for (m, c, ps) in rows do
      IO.println s!"  {m} {c} ({", ".intercalate ps})"
