import Lean
open Lean Elab Command

-- copied verbatim from AeneasVerif/kraken main (2d43729d) Kraken/Parser.lean
def getAsmNat (n : TSyntax `num) : Nat :=
  match (n.raw.isLit? numLitKind).map String.toList with
  | some ('0' :: digits@(_ :: _)) =>
    if digits.all (fun c => '0' ≤ c && c ≤ '7') then
      digits.foldl (fun acc c => 8 * acc + (c.toNat - '0'.toNat)) 0
    else n.getNat
  | _ => n.getNat

elab "#asmnat " n:num : command => logInfo m!"{n.raw.isLit? numLitKind} ↦ {getAsmNat n}"
#asmnat 010
#asmnat 08
#asmnat 09
#asmnat 0o17
#asmnat 0b101
#asmnat 1_000
