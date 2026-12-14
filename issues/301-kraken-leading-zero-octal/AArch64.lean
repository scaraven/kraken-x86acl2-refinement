import Kraken.AArch64.Parser
-- Kraken's AArch64 parser on numeric literals (issue 301). Run: lake env lean AArch64.lean
def showA (s : String) : IO Unit := do
  try IO.println s!"aarch64 {s}  =>  {repr (← Kraken.AArch64.Parser.parse s)}"
  catch e => IO.println s!"aarch64 {s}  =>  error: {e}"
#eval showA "add x0, x1, #010"
#eval showA "mov x0, #010"
#eval showA "add x0, x1, #1_000"
#eval showA "add x0, x1, #0o17"
#eval showA "cmp x0, #-4"
#eval showA "cmn x0, #4"
