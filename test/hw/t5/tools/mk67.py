"""Pass 2: address-size-32 (`67`) twins of the read-modify-write model runs.
Usage: python3 mk67.py FILE:thm[,thm...] ... > BODY. Extracts each named theorem (with its
docstring) and applies: hadr = 0 -> hadr = 0x67#8; x86_effective_addr ... false -> true;
select_segment_register_pf -> select_segment_register_pf67; name -> name_67."""
import re, sys

def extract(text, name):
    m = re.search(rf"(/--(?:(?!-/).)*?-/\n)?theorem {re.escape(name)}\b", text, re.S)
    assert m, name
    start = m.start()
    nxt = re.search(r"\n(?=(?:/--|theorem |omit |set_option |end |private |def |@\[))", text[m.end():])
    end = m.end() + (nxt.start() if nxt else len(text) - m.end())
    return text[start:end].rstrip() + "\n"

def xform(t, names):
    for n in names:
        t = re.sub(rf"\b{n}\b", n + "_67", t)
    t = t.replace("(hadr : _get_prefixes_adr pf = 0)", "(hadr : _get_prefixes_adr pf = 0x67#8)")
    t = t.replace("x86_effective_addr .Mode_64bit false", "x86_effective_addr .Mode_64bit true")
    t = t.replace("select_segment_register_pf hseg hadr", "select_segment_register_pf67 hseg hadr")
    return t

out = []
allnames = []
for arg in sys.argv[1:]:
    f, ns = arg.split(":")
    allnames += ns.split(",")
for arg in sys.argv[1:]:
    f, ns = arg.split(":")
    text = open(f).read()
    for n in ns.split(","):
        out.append(xform(extract(text, n), allnames))
print("\n".join(out))
