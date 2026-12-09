import KrakenRefinement.Sim.Lib.Setcc
import KrakenRefinement.Model.Forms.AluReg.Imul
import KrakenRefinement.Sim.Lib.Post

/-!
# Batch B1 (`AluReg`): two-operand `imul r64, r64` (`Imul64`)

The encoder emits `REX.W 0F AF /r` with mod = 11 (destination `src1` in ModRM `reg`) under every
hint. Kraken writes `src1 * src2` into `src1`, sets CF = OF to "the signed product does not fit",
and leaves SF, ZF, AF, PF undefined (demonic). The model writes the same product and overflow
bit and draws PF, AF, ZF, SF from the choice source; the simulated Kraken outcome takes the
model's four bits.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Sim.AluReg

/-- Two-operand `imul r64, r64` (no explicit destination). -/
def Imul64 (i : Instr) : Prop :=
  ∃ aw d r,
    i = .regular aw .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-! ## Encoder side -/

theorem enc_imul64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))) =
        some bs) :
    bs = [rexRB d r, 0x0F, 0xAF, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.rmMod, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits] at he
  have e1 : ∀ x : Reg64,
      @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W64)).num) =
        decide (8 ≤ Enc.regNum x) := fun _ => rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_or, e1, rex_eq] at he
  simp [Enc.firstFit, Enc.resolve] at he
  exact he.2.symm

/-! ## Kraken side -/

theorem imul64_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k
        (.regular aw .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
          regs := dat.regs.set64 d (dat.regs.get64 d * dat.regs.get64 r)
          status :=
            { cf := (dat.regs.get64 d * dat.regs.get64 r).signed !=
                      (dat.regs.get64 d).signed * (dat.regs.get64 r).signed
              pf := pf, af := af, zf := zf, sf := sf
              of := (dat.regs.get64 d * dat.regs.get64 r).signed !=
                      (dat.regs.get64 d).signed * (dat.regs.get64 r).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

/-! ## The obligation -/

theorem instrSim_imul64 : InstrSimFor Enc.enc Imul64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_imul64 (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (n := (ctxAt Enc.enc hints k).size) (h := hints k) (aw := aw) (d := d) (r := r) hbs
  rw [imul64_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  subst hbs'
  obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
  have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
  have h2 := hbytes 2 (by simp); have h3 := hbytes 3 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2 h3
  rw [show UInt8.toBitVec 0x0F = 0x0F#8 from rfl] at h1
  rw [show UInt8.toBitVec 0xAF = 0xAF#8 from rfl] at h2
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 4 =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc, ← hlen]; rfl
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul_exec_run hm hrip 2 (by decide) hcan 1#4 h2 h3 hmod
    (rexw_facts _ hr1 hr2) (by rw [hrm]; exact hB) (by rw [hdg]; exact hA) hf
  rw [hdg, show 2 + 2 = 4 from rfl, hnext, BitVec.mul_comm B A] at hexec
  have hrun := (fde_rex_plain_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1
    (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((congrArg (EStateM.run · σ) (dispatch_0F _ _ _ _ _ _ _)).trans hexec)
  have hcf : ((A * B).toInt != B.toInt * A.toInt) = ((A * B).signed != A.signed * B.signed) := by
    rw [Int.mul_comm]; rfl
  rw [hcf, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl rfl hC.1

end KrakenRefinement.Sim.AluReg
