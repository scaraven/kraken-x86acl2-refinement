module

public import Kraken.X64.Semantics

/-!
# A hash-independent bound on `Program.fakeLayout` sizes

`Program.fakeLayout` (`Kraken/X64/Semantics.lean:1168-1180`) gives an instruction the size
`1 + hash (h, i) % 15` (or the `nop` size), which depends on the program hash `h`. `fakeSizeBound`
bounds every directive's size for every hash; `FakeLayout.lean` proves that a program whose bounds
sum to less than `2^16` keeps the program under `2^16` bytes (`fakeLayout_size_lt`). It is a `module` so that
the differential test (`test/exec-diff/ExecDiff.lean`, itself a `module`) can check the bound on
every program it runs.
-/

@[expose] public section

namespace KrakenRefinement.Exec

/-- An upper bound on `Instr.fakeSize h i` for every hash `h`. -/
def instrFakeSizeBound (i : Instr) : Nat :=
  match i with
  | .regular _ _ (.nop sz) => max 1 sz
  | _ => 15

/-- An upper bound on a directive's size in `Program.fakeLayout`, for every program hash. -/
def fakeSizeBound : Directive → Nat
  | .instr i => instrFakeSizeBound i
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word bytes _ => bytes

end KrakenRefinement.Exec
