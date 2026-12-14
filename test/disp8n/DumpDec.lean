import KrakenRefinement.Manual.DecodeMem

/-!
# `decodeMemM` over byte strings, for `refdec.py`

Reads the file named by the environment variable `D8_IN` (one byte string per line, hex, no
spaces) and prints one line per string: `hex|none`, or
`hex|op|enc|KL|reg|rex|modrm|sib|M|immLen|vvvv|N` with the fields of the `MemDec` that
`decodeMemM` returns (numbers in decimal) and `N = 4·KL` for an EVEX form, 0 otherwise. N is
computed here from the decoded `KL`, not read from `evexEA`, so it repeats the `KL` comparison.
-/

open KrakenRefinement.Manual

private def opName : MOp → String
  | .pshufb => "pshufb" | .palignr => "palignr" | .pblendw => "pblendw"
  | .sha256rnds2 => "sha256rnds2" | .sha256msg1 => "sha256msg1" | .sha256msg2 => "sha256msg2"
  | .vmovToXmm w => s!"vmovToXmm{if w then 1 else 0}"
  | .vmovFromXmm w => s!"vmovFromXmm{if w then 1 else 0}"
  | .vmovqXmm => "vmovqXmm" | .vpsrld => "vpsrld"
  | .vmovdqu32 s => s!"vmovdqu32{if s then 1 else 0}"
  | .vmovdqa32 s => s!"vmovdqa32{if s then 1 else 0}"
  | .vprord => "vprord" | .vpternlogd => "vpternlogd"

private def encName : MEnc → String
  | .legacy => "legacy" | .vex => "vex" | .evex => "evex"

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

private def parse (s : String) : List Nat :=
  let cs := s.toList
  (List.range (cs.length / 2)).map fun i => 16 * hexVal (cs.getD (2 * i) '0') + hexVal (cs.getD (2 * i + 1) '0')

def main : IO Unit := do
  let some path ← IO.getEnv "D8_IN" | throw (IO.userError "D8_IN unset")
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  for l in lines do
    let bs := parse l
    let b : Nat → Option (BitVec 8) := fun i => (bs[i]?).map (BitVec.ofNat 8)
    match decodeMemM b with
    | none => IO.println s!"{l}|none"
    | some m =>
      let N := if m.enc == .evex then 4 * m.KL else 0
      IO.println s!"{l}|{opName m.op}|{encName m.enc}|{m.KL}|{m.reg.toNat}|{m.rex.toNat}|{m.modrm.toNat}|{m.sib.toNat}|{m.M}|{m.immLen}|{m.vvvv.toNat}|{N}"

