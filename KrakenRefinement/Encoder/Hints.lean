import KrakenRefinement.Encoder.Core

/-!
# Hint lists and hex helpers shared by the encoder tests

`test/encoder-vs-elf/Check.lean` and `test/genc/Gen.lean` both try the same hints in the same
order and print bytes the same way. Nothing here is used by `Enc.enc` itself.
-/

namespace KrakenRefinement.Enc

/-- Hints in the order they are tried: the default first, then single changes, then pairs. -/
def hintsToTry (style : NopStyle) : List Hint :=
  let base : Hint := { nops := style }
  let singles : List Hint :=
    [{ base with rel := .long }, { base with disp := .long }, { base with imm := .long },
     { base with swap := true }, { base with noAcc := true }, { base with disp := .short },
     { base with imm := .short }, { base with repFirst := true }]
  let pairs : List Hint := singles.flatMap fun a => singles.map fun b =>
    { a with rel := if b.rel != .auto then b.rel else a.rel,
             disp := if b.disp != .auto then b.disp else a.disp,
             imm := if b.imm != .auto then b.imm else a.imm,
             swap := a.swap || b.swap, noAcc := a.noAcc || b.noAcc,
             repFirst := a.repFirst || b.repFirst }
  base :: singles ++ pairs

def choiceName : Choice → String
  | .auto => "auto" | .short => "short" | .long => "long"

/-- A hint's name: its fields that differ from the default (the NOP style is not named). -/
def hintName (h : Hint) : String :=
  let parts := (if h.rel != .auto then [s!"rel={choiceName h.rel}"] else []) ++
    (if h.disp != .auto then [s!"disp={choiceName h.disp}"] else []) ++
    (if h.imm != .auto then [s!"imm={choiceName h.imm}"] else []) ++
    (if h.swap then ["swap"] else []) ++ (if h.noAcc then ["noAcc"] else []) ++
    (if h.repFirst then ["repFirst"] else [])
  if parts.isEmpty then "default" else ",".intercalate parts

def hexByte (b : UInt8) : String :=
  let s := Nat.toDigits 16 b.toNat
  String.ofList (if s.length = 1 then '0' :: s else s)

def hex (bs : List UInt8) : String := " ".intercalate (bs.map hexByte)

/-- Bytes from lower-case hex digits (two per byte); any other character or an odd number of
digits is an error. -/
def parseHex (s : String) : Except String (List UInt8) :=
  let v (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - 48)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 87)
    else throw s!"parseHex: bad digit {repr c} in {repr s}"
  let rec go : List Char → Except String (List UInt8)
    | [] => pure []
    | [_] => throw s!"parseHex: odd number of digits in {repr s}"
    | a :: b :: rest => do pure (UInt8.ofNat ((← v a) * 16 + (← v b)) :: (← go rest))
  go s.toList

end KrakenRefinement.Enc
