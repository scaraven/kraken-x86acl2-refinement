-- F5 reproducer (doc/evidence/genc.md). Run inside the Lake project from setup.sh: timeout 600 lake env lean repro-f5.lean
import Kraken.X64.PrintATT
import Kraken.X64.Parser
def k : Instr := .regular .W64 .W64 (.shl (.reg .rbx) (.imm8 (.label "L")))
#eval Kraken.X64.ATT.instr k
#eval toString k
#eval do let p ← Kraken.X64.Parser.parse (Kraken.X64.ATT.instr k); pure (p == [Kraken.Directive.instr k])
def m : Instr := .regular .W64 .W64 (.mov (.reg .rbx) (.imm (.label "L")))
#eval toString m
