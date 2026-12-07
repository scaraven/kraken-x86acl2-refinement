-- F5: the Intel printer gives a symbolic shift count without OFFSET.
-- Works against the fork (kraken-refinement) and upstream main 120924f9: `timeout 600 lake env lean Repro.lean`
import Kraken.X64.PrintATT
import Kraken.X64.Parser

def k : Instr := .regular .W64 .W64 (.shl (.reg .rbx) (.imm8 (.label "L")))
#eval Kraken.X64.ATT.instr k   -- "shlq $L, %rbx"
#eval toString k               -- "shl rbx, L"   (Intel: L is a memory operand)
#eval do let p ← Kraken.X64.Parser.parse (Kraken.X64.ATT.instr k); pure (p == [Kraken.Directive.instr k])  -- true
-- a symbolic immediate elsewhere gets OFFSET
def m : Instr := .regular .W64 .W64 (.mov (.reg .rbx) (.imm (.label "L")))
#eval toString m               -- "mov rbx, OFFSET L"
-- other counts
def sh (c : ShiftCountExpr) : Instr := .regular .W64 .W64 (.shl (.reg .rbx) c)
#eval toString (sh (.imm8 (.int64 3)))
#eval toString (sh (.imm8 (.int64 (-1))))
#eval toString (sh .cl)
#eval toString (sh (.imm8 (.sub (.label "b") (.label "a"))))
