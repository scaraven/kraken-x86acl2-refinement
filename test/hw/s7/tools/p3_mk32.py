"""Pass 3: address-size-32 twins of AddrAny MemSrc forms. Usage: python3 p3_mk32.py SRC... > OUT"""
import re, sys

def blocks(text):
    # split into top-level blocks separated by blank lines, keep docstrings attached
    body = text.split("namespace KrakenRefinement.Sim.AddrAny", 1)[1].rsplit("end KrakenRefinement.Sim.AddrAny", 1)[0]
    return body

def xform(t):
    # predicates / effects: operand
    t = t.replace(".regular .W64 ", ".regular .W32 ")
    t = t.replace("(.mem mA)", "(.mem ⟨some (.reg b), ix, e⟩)")
    t = t.replace("(.mem mA :", "(.mem ⟨some (.reg b), ix, e⟩ :")
    t = re.sub(r"∃ (.*?)mA, i =", lambda m: f"∃ {m.group(1)}b ix e, i =", t)
    t = t.replace("(mA : AddrExpr)", "(b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)")
    t = t.replace("krAddrAny dat.regs mA", "krAddrIx32 dat.regs b ix e")
    t = t.replace("addrMA k mA dat", "addrMA32 k b ix e dat")
    t = t.replace("simp only [addrMA, nextPc]", "simp only [addrMA32, nextPc]")
    # proof
    t = re.sub(r"obtain ⟨(.*?)mA, rfl⟩ := hS", lambda m: f"obtain ⟨{m.group(1)}b, ix, e, rfl⟩ := hS", t)
    t = re.sub(r"enc_gshape \(A := mA\) \(pre := (\[[^\]]*\])\)", r"enc_ashape_ix32 (pre := \1)", t)
    t = re.sub(r"change GShape _ _ \((\[[^\]]*\]) \+\+ rx \+\+ (.*?)\) (.*?) mA T bs at hsh",
               r"change AShape _ _ ([0x67] ++ \1 ++ rx ++ \2) \3 b ix _ T bs at hsh", t)
    t = t.replace("obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=\n    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1",
                  "obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=\n    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)\n  rw [← krAddrIx32_eq] at hea")
    t = t.replace("gshape_split hsh", "cshape_split hsh")
    t = t.replace("M = rx.length + 3 + sN", "M = rx.length + 4 + sN")
    t = t.replace("M = rx.length + 2 + sN", "M = rx.length + 3 + sN")
    t = re.sub(r"decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN", "decode_two32 hm hrip hrx ⟨t, by simp [ht]⟩ hbytes sN", t)
    t = t.replace("decode_one hm hrip", "decode_one32 hm hrip")
    t = re.sub(r"\n(\s+)hmbm hsib M \(by simp; omega\)", r"\n\1(by simpa using hmbm) (by simpa using hsib) M (by simp; omega)", t)
    t = re.sub(r"\b(\w+)_exec_run'? hm", lambda m: f"{m.group(1)}_67_exec_run hm", t)
    t = t.replace("pfOf_", "pfA_")
    t = re.sub(r"operand_mem_run hm (\d) seg true _ hmod3 \(hea M 0#3 \(by simp; omega\) rfl\)",
               r"operand_mem67_run hm \1 seg true _ hmod3 (hea M (by simp; omega))", t)
    t = t.replace("dispatch_cmovcc_run o1 o2", "dispatch_cmovcc67_run o1 o2")
    t = t.replace("dispatch_imulAF_run σ", "dispatch_imulAF67_run σ")
    t = t.replace("dispatch_movzx _", "dispatch_movzx67 _")
    t = t.replace("(fun pn => (cmov_op_facts o1 o2 pn).1)", "(fun pn => cmov_modrm_pfA o1 o2 pn)")
    t = t.replace("(fun pn => AluReg.imulAF_modrm pn)", "(fun pn => by revert pn; decide)")
    t = re.sub(r"([A-Za-z0-9]+)Any(?=_|\b)", lambda m: m.group(1) + "A", t)
    return t

out = []
for f in sys.argv[1:]:
    out.append(xform(blocks(open(f).read())))
print("\n".join(out))
