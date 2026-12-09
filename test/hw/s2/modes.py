# Lists every `def X (i : Instr) : Prop` whose body (on the `:=` line or indented below it) writes
# a memory operand inline, with its <base, idx> pattern. Predicates that take the operand through
# a helper definition (SseMovLoad/SseMovStore, SsePadddM/SsePshufdM, VexMovLoad/VexMovStore) are
# not printed.
import re, glob
for f in sorted(glob.glob('KrakenRefinement/**/*.lean', recursive=True)):
    s = open(f).read()
    for m in re.finditer(r'^def ([A-Z]\w*) (?:\{[^}]*\} )?\(i : Instr\) : Prop :=(?: |\n)((?:.*\n)(?:  .*\n)*)', s, re.M):
        body = m.group(2)
        if '.mem' in body or '⟨some' in body:
            modes = re.findall(r'⟨(some [^,]*|none), ([^,]*), [^⟩]*⟩', body)
            print(f.replace('KrakenRefinement/', ''), m.group(1), modes)
