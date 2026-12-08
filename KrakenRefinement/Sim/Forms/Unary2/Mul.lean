import KrakenRefinement.Sim.Forms.Unary2.Common
import KrakenRefinement.Model.Forms.Unary2.Mul

/-!
# Stage E2 (`Unary2`): one-operand `mul` and `imul`, at 64 and 32 bits

* `Mul64`, `Mul32`: `[REX] F7 /4` on a register; `Imul1_64`, `Imul1_32`: `[REX] F7 /5`.
Kraken (`Sem:753-786`) writes the low half of the product to `rax` and then the high half to
`rdx` (zero-extended at 32 bits), CF = OF = "the product does not fit" (unsigned for `mul`, signed
for `imul`), and leaves SF ZF AF PF undefined (`undefined`, ∀). The model writes the same two
registers in the same order and draws PF AF ZF SF; the simulated Kraken outcome takes the model's
four bits, as `instrSim_imul64` does. The bridging lemmas `krMulHi64` … `krImulCf32` rewrite
Kraken's integer forms into the model's (`mulHi64` …).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Unary2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Unary2

/-- `mul r64`. -/
def Mul64 (i : Instr) : Prop := ∃ aw r, i = .regular aw .W64 (.mul (.reg (.low r .W64)))

/-- `mul r32`. -/
def Mul32 (i : Instr) : Prop := ∃ aw r, i = .regular aw .W32 (.mul (.reg (.low r .W32)))

/-- One-operand `imul r64`. -/
def Imul1_64 (i : Instr) : Prop := ∃ aw r, i = .regular aw .W64 (.imul1 (.reg (.low r .W64)))

/-- One-operand `imul r32`. -/
def Imul1_32 (i : Instr) : Prop := ∃ aw r, i = .regular aw .W32 (.imul1 (.reg (.low r .W32)))

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (r : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem mul64_instrEffect :
    (instrEffect k (.regular aw .W64 (.mul (.reg (.low r .W64)))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
        regs := (dat.regs.set64 .rax (dat.regs.get64 .rax * dat.regs.get64 r)).set64 .rdx
          (BitVec.ofInt 64 (((dat.regs.get64 .rax).unsigned * (dat.regs.get64 r).unsigned) >>> 64))
        status := { cf := (dat.regs.get64 .rax * dat.regs.get64 r).unsigned !=
                      (dat.regs.get64 .rax).unsigned * (dat.regs.get64 r).unsigned,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get64 .rax * dat.regs.get64 r).unsigned !=
                      (dat.regs.get64 .rax).unsigned * (dat.regs.get64 r).unsigned } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem mul32_instrEffect :
    (instrEffect k (.regular aw .W32 (.mul (.reg (.low r .W32)))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
        regs := (dat.regs.set64 .rax
            ((dat.regs.get (.low .rax .W32) * dat.regs.get (.low r .W32)).zeroExtend 64)).set64 .rdx
          ((BitVec.ofInt 32 (((dat.regs.get (.low .rax .W32)).unsigned *
            (dat.regs.get (.low r .W32)).unsigned) >>> 32)).zeroExtend 64)
        status := { cf := (dat.regs.get (.low .rax .W32) * dat.regs.get (.low r .W32)).unsigned !=
                      (dat.regs.get (.low .rax .W32)).unsigned *
                        (dat.regs.get (.low r .W32)).unsigned,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W32) * dat.regs.get (.low r .W32)).unsigned !=
                      (dat.regs.get (.low .rax .W32)).unsigned *
                        (dat.regs.get (.low r .W32)).unsigned } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem imul1_64_instrEffect :
    (instrEffect k (.regular aw .W64 (.imul1 (.reg (.low r .W64)))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
        regs := (dat.regs.set64 .rax ((BitVec.ofInt 128
            ((dat.regs.get64 .rax).toInt * (dat.regs.get64 r).toInt)).take 64)).set64 .rdx
          (((BitVec.ofInt 128 ((dat.regs.get64 .rax).toInt * (dat.regs.get64 r).toInt)).drop
            64).setWidth 64)
        status := { cf := (dat.regs.get64 .rax).toInt * (dat.regs.get64 r).toInt !=
                      (BitVec.ofInt 64
                        ((dat.regs.get64 .rax).toInt * (dat.regs.get64 r).toInt)).toInt,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get64 .rax).toInt * (dat.regs.get64 r).toInt !=
                      (BitVec.ofInt 64 ((dat.regs.get64 .rax).toInt *
                        (dat.regs.get64 r).toInt)).toInt } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem imul1_32_instrEffect :
    (instrEffect k (.regular aw .W32 (.imul1 (.reg (.low r .W32)))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
        regs := (dat.regs.set64 .rax (((BitVec.ofInt 64 ((dat.regs.get (.low .rax .W32)).toInt *
            (dat.regs.get (.low r .W32)).toInt)).take 32).zeroExtend 64)).set64 .rdx
          ((((BitVec.ofInt 64 ((dat.regs.get (.low .rax .W32)).toInt *
            (dat.regs.get (.low r .W32)).toInt)).drop 32).setWidth 32).zeroExtend 64)
        status := { cf := (dat.regs.get (.low .rax .W32)).toInt *
                        (dat.regs.get (.low r .W32)).toInt !=
                      (BitVec.ofInt 32 ((dat.regs.get (.low .rax .W32)).toInt *
                        (dat.regs.get (.low r .W32)).toInt)).toInt,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W32)).toInt *
                        (dat.regs.get (.low r .W32)).toInt !=
                      (BitVec.ofInt 32 ((dat.regs.get (.low .rax .W32)).toInt *
                        (dat.regs.get (.low r .W32)).toInt)).toInt } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-! ## Kraken's integer forms against the model's closed forms -/

theorem krMulHi64 (a b : BitVec 64) :
    BitVec.ofInt 64 ((a.unsigned * b.unsigned) >>> 64) = mulHi64 a b := by
  rw [mulHi64, BitVec.unsigned, BitVec.unsigned,
    show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by push_cast; rfl,
    Int.shiftRight_eq_div_pow]
  exact BitVec.ofInt_natCast _ _

theorem krMulCf64 (a b : BitVec 64) :
    ((a * b).unsigned != a.unsigned * b.unsigned) = (mulHi64 a b != 0) := by
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, BitVec.unsigned, mulHi64, BitVec.toNat_mul, BitVec.toNat_eq,
    BitVec.toNat_ofNat, show BitVec.toNat (0 : BitVec 64) = 0 from rfl]
  rw [show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by
    push_cast; rfl]
  generalize a.toNat * b.toNat = P at hp
  omega

theorem krMulHi32 (a b : BitVec 32) :
    BitVec.ofInt 32 ((a.unsigned * b.unsigned) >>> 32) = mulHi32 a b := by
  rw [mulHi32, BitVec.unsigned, BitVec.unsigned,
    show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by push_cast; rfl,
    Int.shiftRight_eq_div_pow]
  exact BitVec.ofInt_natCast _ _

theorem krMulCf32 (a b : BitVec 32) :
    ((a * b).unsigned != a.unsigned * b.unsigned) = ((mulHi32 a b).setWidth 64 != 0) := by
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, BitVec.unsigned, mulHi32, BitVec.toNat_mul, BitVec.toNat_eq,
    BitVec.toNat_ofNat, BitVec.toNat_setWidth, show BitVec.toNat (0 : BitVec 64) = 0 from rfl]
  rw [show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by
    push_cast; rfl]
  generalize a.toNat * b.toNat = P at hp
  omega

theorem krImulLo64 (a b : BitVec 64) : (BitVec.ofInt 128 (a.toInt * b.toInt)).take 64 = a * b := by
  rw [← Model.AluReg.ofInt_mul_toInt, ← Model.AluReg.extract_ofInt128]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take, BitVec.extractLsb'_toNat, BitVec.extractLsb_toNat]

theorem krImulHi64 (a b : BitVec 64) :
    ((BitVec.ofInt 128 (a.toInt * b.toInt)).drop 64).setWidth 64 = imulHi64 a b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.drop, imulHi64, BitVec.extractLsb'_toNat]

theorem krImulCf64 (a b : BitVec 64) :
    (a.toInt * b.toInt != (BitVec.ofInt 64 (a.toInt * b.toInt)).toInt) =
      ((a * b).toInt != a.toInt * b.toInt) := by
  rw [Model.AluReg.ofInt_mul_toInt, bne_comm]

theorem ofInt_mul_toInt32 (x y : BitVec 32) : BitVec.ofInt 32 (x.toInt * y.toInt) = x * y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem krImulLo32 (a b : BitVec 32) :
    ((BitVec.ofInt 64 (a.toInt * b.toInt)).take 32).zeroExtend 64 = (a * b).setWidth 64 := by
  rw [← ofInt_mul_toInt32]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.take, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt,
    Nat.shiftRight_zero, BitVec.zeroExtend_eq_setWidth]
  omega

theorem krImulHi32 (a b : BitVec 32) :
    (((BitVec.ofInt 64 (a.toInt * b.toInt)).drop 32).setWidth 32).zeroExtend 64 =
      (imulHi32 a b).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.drop, imulHi32, BitVec.extractLsb'_toNat]

theorem krImulCf32 (a b : BitVec 32) :
    (a.toInt * b.toInt != (BitVec.ofInt 32 (a.toInt * b.toInt)).toInt) =
      ((a * b).toInt != a.toInt * b.toInt) := by
  rw [ofInt_mul_toInt32, bne_comm]

theorem setWidth64_ne_zero (x : BitVec 32) : (x.setWidth 64 != 0) = (x != 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, setWidth32_64_eq_zero]

/-! ## The four forms -/

theorem instrSim_mul64 : InstrSimFor Enc.enc Mul64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary64 (h := hints k) (aw := aw) (d := r) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k)
    (i := .regular aw .W64 (.mul (.reg (.low r .W64)))) 0xf6 0xf7 4 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [mul64_instrEffect, krMulHi64, krMulCf64] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  subst hbs'
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode 4 (by omega) r
  have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
  have hns : x86_decode_sib_p (Enc.modrm 3 4 (Enc.regNum r)).toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  obtain ⟨p, a, z, sg, cs, hexec⟩ := mul64_exec_run hm 3 (by omega)
    (fun j hj => hcan j (by simp; omega)) 1#4 (rexw_facts _ hr1 hr2) hmod hreg hf
    (hR.regs.1 .rax) (by rw [hd]; exact hR.regs.1 r)
  have hrun := (fde_rex_modrm_run hm hR.pc.1 (fun j hj => hcan j (by simp; omega)) h0 h1 h2
    (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns).trans hexec
  rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [← hlen, ← hpc]) hC.1

theorem instrSim_mul32 : InstrSimFor Enc.enc Mul32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary32 (h := hints k) (aw := aw) (d := r) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k)
    (i := .regular aw .W32 (.mul (.reg (.low r .W32)))) 0xf6 0xf7 4 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [mul32_instrEffect, get_low32, get_low32, krMulHi32, krMulCf32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hmod, hreg, -, -⟩ := rm32_decode 4 (by omega) r
  obtain ⟨rx, pn, hL, hw, hy, hfetch⟩ := unary32_fetch hm hR.pc.1 (by omega) hbs' hbytes hcan
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨p, a, z, sg, cs, hexec⟩ := mul32_exec_run hm bs.length (by omega) hcan pn hw hmod hreg
    hf (hR.regs.1 .rax) (by rw [hy]; exact hR.regs.1 r)
  have hrun := hfetch.trans hexec
  rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_imul1_64 : InstrSimFor Enc.enc Imul1_64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary64 (h := hints k) (aw := aw) (d := r) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k)
    (i := .regular aw .W64 (.imul1 (.reg (.low r .W64)))) 0xf6 0xf7 5 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [imul1_64_instrEffect, krImulLo64, krImulHi64, krImulCf64] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  subst hbs'
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode 5 (by omega) r
  have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
  have hns : x86_decode_sib_p (Enc.modrm 3 5 (Enc.regNum r)).toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul1_64_exec_run hm 3 (by omega)
    (fun j hj => hcan j (by simp; omega)) 1#4 (rexw_facts _ hr1 hr2) hmod hreg hf
    (hR.regs.1 .rax) (by rw [hd]; exact hR.regs.1 r)
  have hrun := (fde_rex_modrm_run hm hR.pc.1 (fun j hj => hcan j (by simp; omega)) h0 h1 h2
    (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns).trans hexec
  rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [← hlen, ← hpc]) hC.1

theorem instrSim_imul1_32 : InstrSimFor Enc.enc Imul1_32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary32 (h := hints k) (aw := aw) (d := r) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k)
    (i := .regular aw .W32 (.imul1 (.reg (.low r .W32)))) 0xf6 0xf7 5 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [imul1_32_instrEffect, get_low32, get_low32, krImulLo32, krImulHi32, krImulCf32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hmod, hreg, -, -⟩ := rm32_decode 5 (by omega) r
  obtain ⟨rx, pn, hL, hw, hy, hfetch⟩ := unary32_fetch hm hR.pc.1 (by omega) hbs' hbytes hcan
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul1_32_exec_run hm bs.length (by omega) hcan pn hw hmod
    hreg hf (hR.regs.1 .rax) (by rw [hy]; exact hR.regs.1 r)
  have hrun := hfetch.trans hexec
  rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Unary2
