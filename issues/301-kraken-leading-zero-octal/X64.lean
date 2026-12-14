import Kraken.X64.Parser
-- Kraken's x86-64 parser on numeric literals (issue 301). Run: lake env lean X64.lean
def showX (s : String) : IO Unit := do
  try IO.println s!"x86-64  {s}  =>  {repr (← Kraken.X64.Parser.parse s)}"
  catch e => IO.println s!"x86-64  {s}  =>  error: {e}"
#eval showX "movq $010, %rax"
#eval showX "movq $8, %rax"
#eval showX "movq $1_000, %rax"
#eval showX "movq $0o17, %rax"
