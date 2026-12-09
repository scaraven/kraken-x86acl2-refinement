"""Pass 3: AluCarry32A.lean (adc/sbb r64, m at address size 32). Run from KrakenRefinement/.

A record of how the file was made: it overwrites `Sim/Forms/AddrAny/AluCarry32A.lean`, which was
edited by hand afterwards, so do not rerun it in place."""
import os, re
rm=open('Sim/Forms/AluCarry/RM64.lean').read()
def eff(name):
    m=re.search(r"theorem "+name+r"RM_instrEffect.*?Iff\.rfl\n", rm, re.S)
    t=m.group(0)
    t=t.replace(f"theorem {name}RM_instrEffect [Host] (k : Nat) (d : Reg64) (m : AddrExpr)",
                f"theorem {name}RM64A_instrEffect [Host] (k : Nat) (d : Reg64) (b : Reg64)\n    (ix : Option AddrIndex) (e : ConstExpr)")
    t=t.replace(".regular .W64 .W64",".regular .W32 .W64").replace("(.mem m)","(.mem ⟨some (.reg b), ix, e⟩)")
    t=t.replace("""(dat.load ((@AddrExpr.interp _ ⟨.W64⟩ m dat.regs
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).zeroExtend 64)""","""(dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)""")
    assert "krAddrIx32" in t
    return t
mem=open('Sim/Forms/AddrAny/Mem64.lean').read()
def prf(name):
    m=re.search(r"theorem instrSim_"+name+r"RM64Any.*?\n\n", mem, re.S)
    t=m.group(0)
    t=t.replace(f"instrSim_{name}RM64Any : InstrSimFor Enc.enc {name.capitalize()}RM64Any",f"instrSim_{name}RM64A : InstrSimFor Enc.enc {name.capitalize()}RM64A")
    t=t.replace("obtain ⟨d, mA, rfl⟩ := hS","obtain ⟨d, b, ix, e, rfl⟩ := hS")
    t=t.replace("enc_gshape rfl hbs","enc_ashape_ix32 rfl hbs")
    t=re.sub(r"change GShape _ _ \(\[\] \+\+ rx \+\+ (\[0x\w+\])\) \(Enc.regNum d\) mA T bs at hsh",
             r"change AShape _ _ ([0x67] ++ [] ++ rx ++ \1) (Enc.regNum d) b ix _ T bs at hsh", t)
    t=t.replace(f"rw [{name}RM_instrEffect] at hstep",f"rw [{name}RM64A_instrEffect] at hstep")
    t=t.replace("""obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1""","""obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea""")
    t=t.replace("gshape_split","cshape_split").replace("M = rx.length + 2 + sN","M = rx.length + 3 + sN")
    t=t.replace("obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm","obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm")
    t=t.replace("alu_ge_mem_pf_run","alu67_ge_mem_run").replace("(hea M 0#3 (by simp; omega) rfl)","(hea M (by simp; omega))")
    assert not re.search(r"\bmA\b|Any", t), t
    return t
hdr=open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p3_carry_hdr.txt')).read()
out=hdr+eff("adc")+"\n"+eff("sbb")+"\n"+prf("adc")+prf("sbb")+"end KrakenRefinement.Sim.AddrAny\n"
open('Sim/Forms/AddrAny/AluCarry32A.lean','w').write(out)
