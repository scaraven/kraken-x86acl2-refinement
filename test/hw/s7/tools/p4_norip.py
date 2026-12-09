"""Pass 4: restate the `…AAny` predicates over a base `Option Reg64` (a register or none; never rip),
and generalise the operand back to `mA` in the proofs. Usage: python3 p4_norip.py FILE..."""
import re, sys
for p in sys.argv[1:]:
    s = open(p).read()
    def fixdef(m):
        d = m.group(0)
        d = re.sub(r"\bmA\b", "⟨Option.map RegOrRip.reg bo, ix, e⟩", d.split(",", 1)[1])
        d = m.group(0).split(",", 1)[0].replace(" mA", " bo ix e") + "," + d
        return d
    s = re.sub(r"^def \w+AAny \(i : Instr\) : Prop :=.*\n(?:  .*\n)*", fixdef, s, flags=re.M)
    s = re.sub(r"obtain ⟨((?:\w+, )*?)mA, ((?:\w+, )*?)rfl⟩ := hS\n(\s*)",
               r"obtain ⟨\1bo, ix, e, \2rfl⟩ := hS\n\3generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *\n\3", s)
    s = s.replace("`m` a base register with an optional index", "`m` not rip-relative")
    s = s.replace("`m` a base register or none, with an optional index", "`m` not rip-relative")
    open(p, "w").write(s)
