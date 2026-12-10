"""Pass 2: add the no-rip conjunct `mA.base ≠ some .rip` to the address-size-32 predicates
(Sim/Forms/RmwAny32/*.lean) and the matching `-` to the `obtain … := hS` patterns."""
import re
for n in ["Alu", "Carry", "Unary", "Shift", "ShiftN", "Shxd"]:
    p = f"KrakenRefinement/Sim/Forms/RmwAny32/{n}.lean"
    t = open(p).read()
    t = re.sub(r"(  ∃ [\w ]*?mA[\w ]*?), i = \.regular \.W32", r"\1, mA.base ≠ some .rip ∧ i = .regular .W32", t)
    t = re.sub(r"obtain ⟨([\w, ]*?), rfl(, hnc)?⟩ := hS", r"obtain ⟨\1, -, rfl\2⟩ := hS", t)
    t = t.replace("address size 32, any operand `mA`.", "address size 32, any operand `mA` but a `rip` base.")
    open(p, "w").write(t)
