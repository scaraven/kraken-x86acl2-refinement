import KrakenRefinement.Manual.Sim.Vpsrld
import KrakenRefinement.Manual.Sim.VexDispatch

/-!
# Stage U2: VEX `vmovq xmm, xmm`, over `xstepM`

`vmovq a, b` between xmm registers under `Enc.encX`: `VEX.128.F3.0F.W0 7E /r` (destination in
ModRM.reg) or `VEX.128.66.0F.W0 D6 /r` (destination in ModRM.rm), whichever the encoder picks
(`Enc.u2Forms`), behind a `C5` or `C4` prefix. Both are SDM "VMOVQ … With XMM Register Source and
Destination": `DEST[63:0] := SRC[63:0]; DEST[MAXVL-1:64] := 0`.
* the model fails on both encodings (`dispatch_vmov_error`);
* `decodeM` intercepts both as `.vmovqXmm` with the destination recorded as `reg`, and `execM`
  writes the source's low 64 bits, zero-extended, to the destination;
* Kraken writes the source's low 64 bits, zero-extended (`setAvxReg`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse
open KrakenRefinement.Sim.Vex

namespace KrakenRefinement.Manual

/-- VEX `vmovq` between two xmm registers (any address size). -/
def VexMovqRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm), i = .avx aw .W128 (.vmovq (.xmm a) (.xmm b))

/-! ## Encoding -/

/-- The bytes of `vmovq a, b`: the `D6` form (destination in ModRM.rm) or the `F3 7E` form. -/
theorem encX_vmovq (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b : RegMm)
    (bs : List UInt8)
    (he : Enc.encX.encode L c (.avx aw .W128 (.vmovq (.xmm a) (.xmm b))) = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧
      (bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.mmNum b)) false
          (decide (8 ≤ Enc.mmNum a)) 1 false 0 false 1 ++ [0xd6, Enc.modrm 3 (Enc.mmNum b) (Enc.mmNum a)] ∨
       bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.mmNum a)) false
          (decide (8 ≤ Enc.mmNum b)) 1 false 0 false 2 ++ [0x7e, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)]) := by
  have he' := encX_avx he
  cases ha : Enc.vecNum (AvxReg.xmm a) with
  | none => simp_all [Enc.avxForms, Enc.u2Forms]
  | some na =>
    cases hb : Enc.vecNum (AvxReg.xmm b) with
    | none => simp_all [Enc.avxForms, Enc.u2Forms]
    | some nb =>
      obtain ⟨rfl, ha'⟩ := vecNum_xmm ha
      obtain ⟨rfl, hb'⟩ := vecNum_xmm hb
      refine ⟨ha', hb', ?_⟩
      simp only [Enc.avxForms, Enc.u2Forms, ha, hb, Option.bind_eq_bind, Option.bind_some] at he'
      split at he'
      · exact .inl (enc_vexForms_rr (by simpa using he'))
      · exact .inr (enc_vexForms_rr (by simpa using he'))

/-! ## Kraken side -/

theorem low64_zeroExtend (x : BitVec 512) :
    ((((x.take 128).take 64).zeroExtend 128).zeroExtend 512 : BitVec 512) =
      (x.extractLsb' 0 64).setWidth 512 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.take, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend_eq_setWidth]
  by_cases h : i < 64
  · simp [h, show i < 128 by omega]
  · simp [h]

theorem vmovq_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W128 (.vmovq (.xmm a) (.xmm b))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (((dat.zmms.get512 b).extractLsb' 0 64).setWidth 512) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← low64_zeroExtend]
  exact Iff.rfl

/-! ## One encoding -/

variable [SailChoice]

/-- The simulation of `vmovq a, b` from one of its two encodings: opcode `opc` with VEX.pp = `pp`
and ModRM (`rg`, `rmn`), which `decodeM` reads as `vmovq a, b` (`hdec`). -/
theorem vmovq_sim [Host] {hints : Nat → Enc.encX.Hint} {k : Nat} {s : MachineState} {σ : XState}
    {Q : MachineState → Prop} (hR : R Enc.encX hints s σ) (a b : RegMm) {bs : List UInt8}
    (hlen : bs.length = Host.layout.instrSize k) (hpc : s.pc = Host.addrOf k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    {vex3 : Bool} {pp rg rmn : Nat} {opc : UInt8}
    (hpp : pp = 1 ∨ pp = 2) (hopc : opc.toBitVec = 0x7E#8 ∨ opc.toBitVec = 0xD6#8)
    (hbs : bs = Enc.vexPrefix vex3 (decide (8 ≤ rg)) false (decide (8 ≤ rmn)) 1 false 0 false pp ++
      [opc, Enc.modrm 3 rg rmn])
    (hdec : ∀ (c : Nat → Option (BitVec 8)) (P : Nat), c P = some opc.toBitVec →
      c (P + 1) = some (Enc.modrm 3 rg rmn).toBitVec →
      decodeVexBody c (decide (8 ≤ rg)) (decide (8 ≤ rmn)) false false (BitVec.ofNat 4 (15 - 0))
        (BitVec.ofNat 2 pp) P = some (vexD .vmovqXmm 4 (Enc.mmNum a) (Enc.mmNum b) 0 0 (P + 2)))
    (hQ : Q ⟨{ s.data with zmms := (s.data.zmms.set512 a
        (((s.data.zmms.get512 b).extractLsb' 0 64).setWidth 512)) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
    (hC : Canonical (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec) :
    ∃ n σ' s', runNM n σ = some σ' ∧ Q s' ∧ R Enc.encX hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  have hHl : bs.length ≤ 5 := by rw [hbs, vexPrefix_eq]; split <;> simp
  -- the model fails
  obtain ⟨hmd3, -, -⟩ := modrm_fields_any 3 rg rmn (by decide)
  obtain ⟨pf, vp, dc, -, -, -, hd, hdo, hfde⟩ := decode_vex hR.mode hR.pc.1 (.inl rfl) (vvvv := 0)
    (by decide) (by omega) hbs hbytes hcan (by rw [hmd3]) (by rcases hopc with h | h <;> rw [h] <;> decide)
  have hx : xstep σ = none := by
    obtain ⟨e', σ', h'⟩ := dispatch_vmov_error .Mode_64bit (s.pc.toBitVec.setWidth 48)
      ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48) pf 0#8 vp
      (Enc.modrm 3 rg rmn).toBitVec 0#8 hd (opc := opc.toBitVec) (by rcases hopc with h | h <;> simp [h])
      (by rw [hdo.pp]; rcases hpp with rfl | rfl <;> simp) (by rw [hdo.l]; rfl) σ
    rw [ite_eq_left_of_eq_true _ _ (eq_self 1)] at hfde
    exact xstep_none_of_error (hfde.trans h')
  -- the manual semantics intercepts the bytes
  have hcb := codeByteM_eq hbytes hcan
  obtain ⟨P, hP, hPl, hdecM⟩ := decodeM_vex (b := codeByteM σ s.pc.toBitVec) (tail := [])
    (v := 0) (pp := pp) (by decide) (by omega) (by simpa using hbs) hcb
  simp only [List.length_nil, Nat.add_zero] at hPl
  have hpre : (Enc.vexPrefix vex3 (decide (8 ≤ rg)) false (decide (8 ≤ rmn)) 1 false 0 false
      pp).length = P := by
    have := congrArg List.length hbs; simp at this; omega
  have b0 : codeByteM σ s.pc.toBitVec P = some opc.toBitVec := by
    rw [hcb P (by omega)]; congr 2; simp only [hbs]
    rw [List.getElem_append_right (by omega)]
    simp [hpre]
  have b1 : codeByteM σ s.pc.toBitVec (P + 1) = some (Enc.modrm 3 rg rmn).toBitVec := by
    rw [hcb (P + 1) (by omega)]; congr 2; simp only [hbs]
    rw [List.getElem_append_right (by omega)]
    simp [hpre]
  have hdm := hdecM.trans (hdec _ P b0 b1)
  have hi := interceptM_eq hR.mode hR.pc.1 hdm (by simp only [vexD]; omega)
    (by simp only [vexD]; rw [show P + 2 = bs.length by omega]; exact hcan _ (Nat.le_refl _))
  -- the manual step
  have hrun := execM_run_vec hR.mode hR.regs.2 s.pc.toBitVec
    (vexD .vmovqXmm 4 (Enc.mmNum a) (Enc.mmNum b) 0 0 (P + 2))
    (fun _ => ⟨by simp [vexD], by simp [vexD]⟩)
  have hvr : vecResult (vexD .vmovqXmm 4 (Enc.mmNum a) (Enc.mmNum b) 0 0 (P + 2))
      (zmmVec s.data.zmms) = zmmVec (s.data.zmms.set512 a
        (((s.data.zmms.get512 b).extractLsb' 0 64).setWidth 512)) := by
    simp only [vexD, vecResult, zmmAt_zmmVec, setZero_zmmVec]
  rw [hvr] at hrun
  exact sim_zmm_ripM hR (xstepM_manual hx hi hrun) hQ rfl rfl rfl rfl rfl
    (by simp only [vexD]; rw [show P + 2 = bs.length by omega, hlen, hpc]; simp) hC

omit [SailChoice] in
/-- VEX `vmovq` between xmm registers. -/
theorem instrSimM_vexMovqRR : InstrSimForM Enc.encX VexMovqRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hb, hbs'⟩ := encX_vmovq _ _ aw a b bs hbs
  rw [vmovq_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  rcases hbs' with hbs' | hbs'
  · refine vmovq_sim hR a b hlen hpc hbytes hcan (.inl rfl) (.inr rfl) hbs' ?_ hQ hC.1
    intro c P c0 c1
    obtain ⟨m1, m2, m3, m4⟩ := modrm_dec (Enc.mmNum b) (Enc.mmNum a) hb ha
    simp only [vexD, decodeVexBody, c0, c1, Option.bind_eq_bind, Option.bind_some, m1, m3, m4]
    simp +decide [guard]
  · refine vmovq_sim hR a b hlen hpc hbytes hcan (.inr rfl) (.inl rfl) hbs' ?_ hQ hC.1
    intro c P c0 c1
    obtain ⟨m1, m2, m3, m4⟩ := modrm_dec (Enc.mmNum a) (Enc.mmNum b) ha hb
    simp only [vexD, decodeVexBody, c0, c1, Option.bind_eq_bind, Option.bind_some, m1, m3, m4]
    simp +decide [guard]

end KrakenRefinement.Manual
