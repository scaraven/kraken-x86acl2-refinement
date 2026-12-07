import Kraken.X64.Parser

/-- Parse each line of a file with Kraken's x86-64 parser, on its own; print the status and, for one
instruction, its `Instr` term on one line. -/
def main (args : List String) : IO Unit := do
  let ls ← IO.FS.lines args[0]!
  let out ← IO.FS.Handle.mk args[1]! .write
  for l in ls do
    try
      let p ← Kraken.X64.Parser.parse l
      let r := match p with
        | [.instr i] => (toString (repr i)).replace "\n" " "
        | _ => s!"{p.length} directives"
      out.putStrLn s!"OK\t{r}\t{l}"
    catch e =>
      out.putStrLn s!"ERR\t{(toString e).replace "\n" " "}\t{l}"
    out.flush
