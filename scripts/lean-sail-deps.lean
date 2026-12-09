import Out
open Lean Elab Command

/-! Lists the lean-sail (`Sail.*`) constants that the vendored model (`Out.*`) reaches through
types and values, transitively, and names those touched by lean-sail v6 -> main (round 2, S3).
Usage (repository root): `DUMP=1 timeout 1200 lake env lean scripts/lean-sail-deps.lean`; with
`DUMP` set it writes `sail-deps.txt` (moved to `issues/8-model-bts/sail-deps.txt`). -/

/-- Reachable `Sail.*` constants from the module set `Out.*`. -/
elab "#sail_deps" : command => do
  let env ← getEnv
  let roots := env.constants.toList.filterMap fun (n, _) =>
    match env.getModuleIdxFor? n with
    | some idx => if (env.header.moduleNames[idx.toNat]!).toString.startsWith "Out" then some n else none
    | none => none
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
      let used := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
      for u in used do
        if !seen.contains u then todo := u :: todo
    | none => pure ()
  let sail := seen.toList.filter fun n => n.toString.startsWith "Sail."
  logInfo m!"roots {roots.length}, reachable {seen.size}, Sail.* {sail.length}"
  let watch := ["set_slice_int", "parse_hex_bits", "parse_dec_bits", "valid_hex_bits",
    "valid_dec_bits", "charToHex", "charToNat", "parse_hex_bits_digits", "round4", "assert",
    "sail_assert", "sailTryCatchE", "interpretSailEffects", "prerr_effect", "prerr_int_effect",
    "prerr_bits_effect", "prerr_endline_effect", "instMonadExcept", "instInhabitedSigma"]
  for n in sail do
    let s := n.toString
    if watch.any (fun w => (s.splitOn ".").getLast! == w || (s.splitOn w).length > 1) then
      logInfo m!"uses {n}"
  if (← IO.getEnv "DUMP").isSome then
    IO.FS.writeFile "sail-deps.txt" (String.intercalate "\n" ((sail.map toString).toArray.qsort (· < ·)).toList)

#sail_deps
