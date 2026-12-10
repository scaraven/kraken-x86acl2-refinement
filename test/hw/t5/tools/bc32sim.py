"""Pass 3: the bit-count memory forms at address size 32 (`Sim/Forms/BitCount32/Forms.lean`) from
the address-size-64 any-operand file `Sim/Forms/AddrAny/BitCount.lean`. Usage:
python3 bc32sim.py AddrAny/BitCount.lean > BODY (the part from the predicates to the end of the
proofs; the header and the macro are written by hand). Substitutions: predicate `…Any` ->
`…Any32` with the conjunct `mA.base ≠ some .rip` and address size `.W32`; `krAddrAny` ->
`krAddrAny32` in the Kraken effect lemmas; `bcm_sim_pre` -> `bcm_sim_pre32`; the model runs
`*_exec_run` -> `*_exec_run_67`."""
import re, sys
text = open(sys.argv[1]).read()
a = text.index("/-! ## The predicates -/")
b = text.index("/-! ## Values -/")
c = text.index("theorem instrSim_tzcntRM64Any")
e = text.index("end KrakenRefinement.Sim.AddrAny")
t = text[a:b] + "/-! ## The forms -/\n\n" + text[c:e]
t = re.sub(r"def (\w+)Any \(i : Instr\) : Prop :=\n  ∃ d mA, i = \.regular \.W64",
           r"def \1Any32 (i : Instr) : Prop :=\n  ∃ d mA, mA.base ≠ some .rip ∧ i = .regular .W32", t)
t = re.sub(r"\(instrEffect k \(\.regular \.W64 ", "(instrEffect k (.regular .W32 ", t)
t = t.replace("krAddrAny dat.regs", "krAddrAny32 dat.regs")
t = re.sub(r"\b(\w+)Any_instrEffect\b", r"\1Any32_instrEffect", t)
t = re.sub(r"\binstrSim_(\w+)Any\b", r"instrSim_\1Any32", t)
t = re.sub(r"InstrSimFor Enc\.enc (\w+)Any\b", r"InstrSimFor Enc.enc \1Any32", t)
t = re.sub(r"\bbcm_sim_pre\b", "bcm_sim_pre32", t)
t = re.sub(r"\b(\w+_m(?:64|32|16)_exec_run)\b", r"\1_67", t)
t = re.sub(r"/-- `(\w+) (r\d+), \[m\]`\. -/", r"/-- `\1 \2, [m]` at address size 32, `m` not rip-relative. -/", t)
print(t.rstrip())
