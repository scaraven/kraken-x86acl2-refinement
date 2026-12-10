"""Pass 2: the batch S_rmwAny32, its classifier and soundness, from the T5 pass-1 files
(run from the repository root)."""
import re
R = "KrakenRefinement/Sim/Forms/"
# batch
t = open(R + "RmwAny.lean").read()
t = re.sub(r"\b(\w+)Any\b", r"\1Any32", t)
t = t.replace("import KrakenRefinement.Sim.Forms.RmwAny32.Shxd", "import KrakenRefinement.Sim.Forms.RmwAny32.Shxd")
t = t.replace("import KrakenRefinement.Sim.Forms.RmwAny.Shxd", "import KrakenRefinement.Sim.Forms.RmwAny32.Shxd\nimport KrakenRefinement.Sim.Forms.RmwAny")
t = t.replace("instrSim_rmwAny\b", "instrSim_rmwAny32")
t = re.sub(r"\binstrSim_rmwAny\b", "instrSim_rmwAny32", t)
t = re.sub(r"\bS_rmwAny\b", "S_rmwAny32", t)
doc_old = t[t.index("/-!"):t.index("-/") + 2]
t = t.replace(doc_old, '''/-!
# Stage T5 (pass 2): the batch `S_rmwAny32` (read-modify-write forms at address size 32)

The read-modify-write cells of stages S4 and S4b at address size 32 (`Instr.regular .W32 w`,
encoded with the `67` prefix), with the memory operand any `mA : AddrExpr` but a `rip` base
(eip-relative has no Kraken encoding): a base register with an optional index, absolute
`[disp32]` and index-only `[x*s + disp32]`. The sub-batches have the parameters of
`S_rmwAny` (`Sim/Forms/RmwAny.lean`); the narrow rotates keep the count side condition
(`NCount`, I-6). `instrSim_rmwAny32` is the one-step simulation; the batch enters `S_ext`
through `S_A` (`KR/Ext/Set.lean`).
-/''')
t = t.replace("any operand.", "address size 32, any operand but `rip`.")
t = t.replace("any operand. -/", "address size 32, any operand but `rip`. -/")
t = t.replace("at any address-size-64 operand", "at address size 32, any operand but `rip`")
open(R + "RmwAny32.lean", "w").write(t)
# classifier
t = open(R + "RmwAny/Classify.lean").read()
t = re.sub(r"\b(\w+)AnyB\b", r"\1Any32B", t)
t = t.replace(".regular .W64 ", ".regular .W32 ")
out = []
for l in t.split("\n"):
    if l.startswith("  | .regular .W32") and ".mem _" in l:
        out.append(l.replace(".mem _", ".mem ⟨none, _, _⟩"))
        out.append(l.replace(".mem _", ".mem ⟨some (.reg _), _, _⟩"))
    elif l.startswith("      decide") and out and out[-1].startswith("  | .regular"):
        # a pattern line followed by its decide body: duplicate the body too
        out.insert(len(out) - 1, l)
        out.append(l)
    else:
        out.append(l)
t = "\n".join(out)
t = t.replace("address size 64", "address size 32 (a base register or none; never `rip`)")
doc_old = t[t.index("/-!"):t.index("-/") + 2]
t = t.replace(doc_old, '''/-!
# Stage T5 (pass 2): Boolean classifier of `S_rmwAny32` (light: imports only Kraken and the
Kraken-only `Rot816/Classify.lean` for `rotCount`)

`rmwAny32B` mirrors `S_rmwAny32` (`Sim/Forms/RmwAny32.lean`): the patterns of `rmwAnyB`
(`RmwAny/Classify.lean`) at address size 32, each memory pattern split into a base-less operand
(`⟨none, _, _⟩`) and a base register (`⟨some (.reg _), _, _⟩`), so a `rip` base is rejected.
Soundness: `Sim/Forms/RmwAny32/Sound.lean`.
-/''')
open(R + "RmwAny32/Classify.lean", "w").write(t)
# soundness
t = open(R + "RmwAny/Sound.lean").read()
t = re.sub(r"\b(\w+)AnyB_sound\b", r"\1Any32B_sound", t)
t = re.sub(r"\b(\w+)AnyB\b", r"\1Any32B", t)
t = re.sub(r"\bS_(\w+)Any\b", r"S_\1Any32", t)
t = t.replace("import KrakenRefinement.Sim.Forms.RmwAny\n", "import KrakenRefinement.Sim.Forms.RmwAny32\n")
t = t.replace("import KrakenRefinement.Sim.Forms.RmwAny.Classify", "import KrakenRefinement.Sim.Forms.RmwAny32.Classify")
t = "\n".join(" exact ".join(re.sub(r"_, rfl", "_, by simp, rfl", s, count=1) if k else s
                              for k, s in enumerate(l.split(" exact "))) if "exact ⟨" in l else l
              for l in t.split("\n"))
doc_old = t[t.index("/-!"):t.index("-/") + 2]
t = t.replace(doc_old, '''/-!
# Stage T5 (pass 2): soundness of `rmwAny32B`

`rmwAny32B_sound`: an instruction `rmwAny32B` accepts is in `S_rmwAny32`; one lemma per
sub-classifier (the proofs of `RmwAny/Sound.lean`, with the no-rip conjunct by `simp` on the
matched base).
-/''')
open(R + "RmwAny32/Sound.lean", "w").write(t)
