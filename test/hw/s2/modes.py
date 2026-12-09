# Lists every `def X (i : Instr) : Prop` whose body has a memory operand, with its <base, idx> pattern.
import re, glob
for f in sorted(glob.glob('KrakenRefinement/**/*.lean', recursive=True)):
    s = open(f).read()
    for m in re.finditer(r'^def ([A-Z]\w*) (?:\{[^}]*\} )?\(i : Instr\) : Prop :=\n((?:  .*\n)+)', s, re.M):
        body = m.group(2)
        if '.mem' in body or '⟨some' in body:
            modes = re.findall(r'⟨(some [^,]*|none), ([^,]*), [^⟩]*⟩', body)
            print(f.replace('KrakenRefinement/', ''), m.group(1), modes)
