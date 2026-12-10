#!/usr/bin/env python3
"""Stage T5: the encoder-lemma step after anyify.py (S7's recipe, step 2, for the encoder):
`ff_ashape_ix` -> `ff_gshape`, `IxOk ix` -> `AOk mA`, the REX index/base bits and `AShape` ->
`GShape` over `mA`, and references to the renamed lemmas. Rewrites FILE in place."""
import re, sys
p = sys.argv[1]; t = open(p).read()
t = t.replace("ff_ashape_ix hff", "ff_gshape hff").replace("IxOk ix ∧", "AOk mA ∧")
t = re.sub(r"\(ixX ix\)\s*\(decide \(8 ≤ Enc\.regNum b\)\)", "(ixX mA.idx) (baseB mA)", t)
t = re.sub(r"AShape L a ((?:(?!AShape).)*?) b ix e", r"GShape L a \1 mA", t, flags=re.S)
for n in ["forms_mi", "enc_bop_mi_ff", "forms_miC", "enc_cop_mi_ff", "forms_sop", "enc_sop_ff"]:
    t = re.sub(rf"\b{n} o w b ix e c\b", f"{n}Any o w mA c", t)
    t = re.sub(rf"\b{n}\b(?!Any)", f"{n}Any", t)
open(p, "w").write(t)
