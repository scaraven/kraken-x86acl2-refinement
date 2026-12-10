#!/usr/bin/env python3
"""Stage T5: S7's recipe step 2 on an S4/S4b `instrSim_…` proof (copied by anyify.py): the
operand bridge `enc_gshape`/`mem_decode_any`/`kAny` in place of `enc_ashape_ix`/`mem_decode`/`kA`,
and `hea 0#3 rfl` for the forms without an immediate. Rewrites FILE in place; the forms with an
immediate (`hea'`, `_k` runs) and the shift/shxd forms were finished by hand."""
import re, sys
p = sys.argv[1]; t = open(p).read()
t = re.sub(r"obtain ⟨b, ix, e, (\w+), rfl⟩ := hS", r"obtain ⟨mA, \1, rfl⟩ := hS", t)
t = re.sub(r"obtain ⟨(\w+), b, ix, e, rfl⟩ := hS", r"obtain ⟨\1, mA, rfl⟩ := hS", t)
t = re.sub(r"obtain ⟨b, ix, e, rfl⟩ := hS", r"obtain ⟨mA, rfl⟩ := hS", t)
t = re.sub(r"obtain ⟨b, ix, e, (\w+), (\w+), rfl⟩ := hS", r"obtain ⟨mA, \1, \2, rfl⟩ := hS", t)
t = re.sub(r"enc_ashape_ix \((\w+) (\w+) (\w+) b ix e (\w+)\) hbs", r"enc_gshape (\1Any \2 \3 mA \4) hbs", t)
t = re.sub(r"enc_ashape_ix \((\w+) (\w+) (\w+) (\w+) b ix e\) hbs", r"enc_gshape (\1Any \2 \3 \4 mA) hbs", t)
t = re.sub(r"enc_ashape_ix \((\w+) (\w+) (\w+) b ix e\) hbs", r"enc_gshape (\1Any \2 \3 mA) hbs", t)
t = re.sub(r"mem_decode hm hrip hfa", "mem_decode_any hm hrip hfa (by rw [hpc]; rfl)", t)
t = re.sub(r"hmod3, (?:-|hnr), hreg", "hmod3, hreg", t)
t = re.sub(r"(\w+)_all k (\w+) b ix e", r"\1_any k \2 mA", t)
t = re.sub(r"(\w+)_all k (\w+) (\w+) b ix e", r"\1_any k \2 \3 mA", t)
t = re.sub(r"  have hA' : kAny k s\.data\.regs mA = @krAddrIx _ s\.data\.regs b ix e\n.*\n.*\n", "", t)
t = re.sub(r"(enc_\w+_mi) o w b ix e c hbs", r"\1Any o w mA c hbs", t)
t = t.replace("rw [hA'] at", "rw [kAny_ctx (hints := hints) k _ mA hlen] at")
t = re.sub(r"\bhea hcw\b", "(hea 0#3 rfl) hcw", t)
open(p, "w").write(t)
