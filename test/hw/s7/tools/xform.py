"""Transform an existing base(+index) memory form file into its any-address version.
Usage: python3 xform.py SRC NAMES... > out  (NAMES: predicate names to keep; their instrEffect
lemmas and instrSim theorems are taken along)."""
import re, sys
src = open(sys.argv[1]).read()
names = [a for a in sys.argv[2:] if not a.startswith('+')]
extra = [a[1:] for a in sys.argv[2:] if a.startswith('+')]
# instrEffect lemmas inside `section Kraken`: keep those with a memory operand
sec = ''
m = re.search(r'section Kraken\n(.*?)\nend Kraken', src, re.S)
if m:
    chunks = re.split(r'\n(?=theorem |/--)', m.group(1))
    kept = [c for c in chunks[1:] if '⟨some (.reg b), ix, e⟩' in c]
    for c in kept:
        extra += re.findall(r'theorem (\w+_instrEffect)', c)
    if kept:
        sec = 'section Kraken\n' + chunks[0] + '\n' + '\n'.join(kept) + '\nend Kraken\n'
    src = src[:m.start()] + src[m.end():]
# split into top-level declarations
parts = re.split(r'\n(?=(?:theorem|def|/--|set_option|@\[)\b)', src)
out = []
if sec:
    secq = sec
def keep(p):
    for x in extra:
        if re.search(rf'theorem {x}\b', p):
            return True
    for n in names:
        if re.search(rf'\b(def {n}\b|theorem {n[0].lower()+n[1:]}_instrEffect\b|theorem instrSim_{n[0].lower()+n[1:]}\b)', p):
            return True
    return False
for p in parts + ([sec] if sec else []):
    if p is not sec and not keep(p):
        continue
    q = p
    for n in names:
        ln = n[0].lower() + n[1:]
        nn = n[:-2] if n.endswith('Ix') else n
        lnn = nn[0].lower() + nn[1:]
        q = re.sub(rf'\b{n}\b', nn + 'Any', q)
        q = re.sub(rf'\b{ln}_instrEffect\b', lnn + 'Any_instrEffect', q)
        q = re.sub(rf'\binstrSim_{ln}\b', f'instrSim_{lnn}Any', q)
    for x in extra:
        q = re.sub(rf'\b{x}\b', x.replace('_instrEffect', 'Any_instrEffect'), q)
    q = q.replace('⟨some (.reg b), ix, e⟩', 'mA').replace('[b + ix + e]', '[m]')
    q = re.sub(r'∃ ((?:\w+ )*?)b ix e,', r'∃ \1mA,', q)
    q = q.replace('(mA : AddrExpr) (dat : MachineData)', '(mA : AddrExpr)\n    (dat : MachineData)')
    q = q.replace('(b : Reg64) (ix : Option AddrIndex)\n    (e : ConstExpr)', '(mA : AddrExpr)')
    q = q.replace('(b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)', '(mA : AddrExpr)')
    q = re.sub(r'\((\w+) b : Reg64\) \(ix : Option AddrIndex\)\s*\(e : ConstExpr\)', r'(\1 : Reg64) (mA : AddrExpr)', q)
    q = re.sub(r'\((\w+) b : Reg64\) \(ix : Option AddrIndex\)', r'(\1 : Reg64) (mA : AddrExpr)', q)
    q = q.replace('krAddrIx dat.regs b ix e', 'krAddrAny dat.regs mA')
    q = re.sub(r'obtain ⟨((?:\w+, )*?)b, ix, e, rfl⟩ := hS', r'obtain ⟨\1mA, rfl⟩ := hS', q)
    q = q.replace('enc_ashape_ix rfl hbs', 'enc_gshape rfl hbs')
    q = q.replace(' (b := b) (ix := ix) (e := e)', '')
    q = q.replace('enc_ashape_ix (', 'enc_gshape (A := mA) (')
    q = q.replace('simp only [krAddrIx', 'simp only [krAddrAny')
    q = re.sub(r'krAddrIx (\S+) b ix e\b', r'krAddrAny \1 mA', q)
    q = re.sub(r'@krAddrIx _ (\S+) b ix e\b', r'@krAddrAny _ \1 mA', q)
    q = re.sub(r'change AShape (.*?) b ix e T bs at hsh', r'change GShape \1 mA T bs at hsh', q, flags=re.S)
    q = q.replace('hmod3, hnr, hreg', 'hmod3, hreg')
    q = q.replace('operand_ix hm hrip hsh', 'operand_any hm hrip (by rw [hpc]; rfl) hsh')
    q = q.replace('(hea M (by simp; omega))', '(hea M 0#3 (by simp; omega) rfl)')
    q = q.replace('cshape_split hsh', 'gshape_split hsh')
    out.append(q)
defs = [q for q in out if re.match(r'(/--.*?-/\s*)?def ', q, re.S)]
rest = [q for q in out if q not in defs]
rest = [q for q in rest if q.startswith('section Kraken')] + [q for q in rest if not q.startswith('section Kraken')]
out = defs + rest
out = [re.sub(r"\nend KrakenRefinement[A-Za-z.]*\s*$", "\n", q) for q in out]
print(re.sub(r"\nend [A-Za-z.]+\s*$", "\n", "\n".join(out).rstrip() + "\n"))
