"""whole.py OLD NEW 'doc' [-helper ...]: transform a whole memory-form file (every predicate,
instrEffect lemma and instrSim theorem gets the Any suffix; helpers named -x are dropped and used
from the old namespace)."""
import re, sys
old, new, doc = sys.argv[1:4]
drop = [a[1:] for a in sys.argv[4:] if a.startswith('-')]
src = open(old).read()
mod = old.replace('/', '.').removesuffix('.lean')
ns = re.search(r'^namespace (\S+)', src, re.M).group(1)
opens = [l for l in src.splitlines() if l.startswith('open ')]
body = src[src.index(f'namespace {ns}') + len(f'namespace {ns}'):src.rindex(f'end {ns}')]
for h in drop:
    m = re.search(rf'\n(/--(?:(?!-/).)*-/\n)?theorem {h}\b.*?(?=\n\n)', body, re.S)
    body = body[:m.start()] + body[m.end():]
preds = re.findall(r'^def (\w+) \(i : Instr\) : Prop', body, re.M)
lemmas = re.findall(r'^theorem (\w+_instrEffect)\b', body, re.M)
for n in preds:
    ln = n[0].lower() + n[1:]
    nn = n[:-2] if n.endswith('Ix') else n
    lnn = nn[0].lower() + nn[1:]
    body = re.sub(rf'\b{n}\b', nn + 'Any', body)
    body = re.sub(rf'\binstrSim_{ln}\b', f'instrSim_{lnn}Any', body)
    body = re.sub(rf'\b{ln}_instrEffect\b', f'{lnn}Any_instrEffect', body)
for x in lemmas:
    body = re.sub(rf'\b{x}\b', x.replace('_instrEffect', 'Any_instrEffect'), body)
q = body
q = q.replace('⟨some (.reg b), ix, e⟩', 'mA').replace('[b + ix + e]', '[m]')
q = re.sub(r'∃ ((?:\w+ )*?)b ix e((?: \w+)*),', r'∃ \1mA\2,', q)
q = re.sub(r'\(b : Reg64\) \(ix : Option AddrIndex\)\s*\(e (\w+) : ConstExpr\)', r'(mA : AddrExpr) (\1 : ConstExpr)', q)
q = re.sub(r'obtain ⟨((?:\w+, )*?)b, ix, e, ((?:\w+, )*)rfl⟩ := hS', r'obtain ⟨\1mA, \2rfl⟩ := hS', q)
q = re.sub(r'\((\w+) b : Reg64\) \(ix : Option AddrIndex\)\s*\(e : ConstExpr\)', r'(\1 : Reg64) (mA : AddrExpr)', q)
q = re.sub(r'\(b : Reg64\) \(ix : Option AddrIndex\)\s*\(e : ConstExpr\)', '(mA : AddrExpr)', q)
q = re.sub(r'krAddrIx (\S+) b ix e\b', r'krAddrAny \1 mA', q)
q = re.sub(r'obtain ⟨((?:\w+, )*?)b, ix, e, rfl⟩ := hS', r'obtain ⟨\1mA, rfl⟩ := hS', q)
q = q.replace('enc_ashape_ix rfl hbs', 'enc_gshape rfl hbs').replace('enc_ashape_ix (', 'enc_gshape (A := mA) (')
q = re.sub(r'change AShape (.*?) b ix e\s+T bs at hsh', r'change GShape \1 mA T bs at hsh', q, flags=re.S)
q = q.replace('simp only [addrM, nextPc]', 'simp only [addrMA, nextPc]').replace('memR b ix e', '(.mem mA)').replace('addrM k b ix e dat', 'addrMA k mA dat')
q = q.replace('hmod3, hnr, hreg', 'hmod3, hreg')
q = q.replace('operand_ix hm hrip hsh', 'operand_any hm hrip (by rw [hpc]; rfl) hsh')
q = re.sub(r'\(hea M \(by (simp[^)]*?); omega\)\)', r'(hea M 0#3 (by \1; omega) rfl)', q)
q = q.replace('cshape_split hsh', 'gshape_split hsh').replace('rmB b ix', 'rmG mA')
hdr = f"import {mod}\nimport KrakenRefinement.Sim.Lib.AddrAny\n\n/-!\n{doc}\n-/\n\n"
hdr += "\n".join(opens) + f"\nopen {ns} KrakenRefinement.Sim.NarrowMem\n\nnamespace KrakenRefinement.Sim.AddrAny\n"
open(new, 'w').write(hdr + q.rstrip() + "\n\nend KrakenRefinement.Sim.AddrAny\n")
