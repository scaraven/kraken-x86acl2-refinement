"""Pass 4: wrap the long predicate lines of the …AAny files at 100 columns."""
import re, sys
for p in sys.argv[1:]:
    out = []
    for l in open(p).read().split("\n"):
        m = re.match(r"^(def \w+ \(i : Instr\) : Prop :=) (∃.*)$", l)
        if m and len(l) > 100:
            out.append(m.group(1)); l = "  " + m.group(2)
        while len(l) > 100 and not l.lstrip().startswith(("/--", "--")):
            ind = len(l) - len(l.lstrip())
            cut = max(l.rfind(" (", 0, 99), l.rfind(" ⟨", 0, 99))
            if cut <= ind + 4: break
            out.append(l[:cut]); l = " " * (ind + (2 if l.lstrip().startswith("∃") else 2)) + l[cut + 1:]
        out.append(l)
    open(p, "w").write("\n".join(out))
