import Out
open Lean Elab Command

/-! Lists the lean-sail constants (every constant defined in a `Sail*` module, whatever its
namespace: `Sail.*`, `IntRange.*`, `inst*_sail`) that the vendored model (`Out.*`) reaches
through types and values (opaque values included), transitively, and names those touched by
lean-sail v6 -> main (round 2, S3).
Usage (repository root): `DUMP=1 timeout 1200 lake env lean scripts/lean-sail-deps.lean`; with
`DUMP` set it writes `sail-deps.txt` (moved to `issues/8-model-bts/sail-deps.txt`). -/

/-- Reachable constants of the `Sail*` modules from the module set `Out.*`. -/
elab "#sail_deps" : command => do
  let env ← getEnv
  let modOf (n : Name) : String := match env.getModuleIdxFor? n with
    | some idx => (env.header.moduleNames[idx.toNat]!).toString
    | none => ""
  let roots := env.constants.toList.filterMap fun (n, _) =>
    if (modOf n).startsWith "Out" then some n else none
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
      let used := ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants)).getD #[]
      for u in used do
        if !seen.contains u then todo := u :: todo
    | none => pure ()
  let sail := seen.toList.filter fun n => (modOf n).startsWith "Sail"
  let mods := (sail.map modOf).eraseDups.map fun m => (m, (sail.filter (modOf · == m)).length)
  logInfo m!"roots {roots.length}, reachable {seen.size}, lean-sail {sail.length}, by module {mods}"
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
