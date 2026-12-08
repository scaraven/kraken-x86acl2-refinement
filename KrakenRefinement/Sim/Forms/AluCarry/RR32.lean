import KrakenRefinement.Sim.Forms.AluCarry.Status
import KrakenRefinement.Sim.Forms.AluReg.Alu32

/-!
# Batch `AluCarry` (EXTEND-ABC A-1): `adc`/`sbb` on two 32-bit registers

The encoder emits `[REX] 11 /r` / `[REX] 19 /r` (`13`/`1B` under `swap`), REX only for
r8d..r15d (`enc_alu_rr32`). The model step is `step32_eg`/`step32_ge` (`Sim/Forms/AluReg/Alu32`)
with the size-4 spec runs `gpr_adc_spec_4_run`/`gpr_sbb_spec_4_run`; Kraken computes in
`BitVec 32` and zero-extends the result into the destination.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg KrakenRefinement.Model.AluCarry
open KrakenRefinement.Sim.AluReg

namespace KrakenRefinement.Sim.AluCarry

/-- `adc r32, r32`. -/
def AdcRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.adc (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-- `sbb r32, r32`. -/
def SbbRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.sbb (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

section Kraken
variable [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem adcRR32_instrEffect :
    (instrEffect k (.regular aw .W32 (.adc (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32) +
              BitVec.ofNat 32 dat.status.cf.toNat) {
            cf := (dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32) +
                BitVec.ofNat 32 dat.status.cf.toNat).unsigned !=
              (dat.regs.get (.low r .W32)).unsigned + (dat.regs.get (.low d .W32)).unsigned +
                (dat.status.cf.toNat : Int)
            af := ((dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32) +
                BitVec.ofNat 32 dat.status.cf.toNat).take 4).unsigned !=
              ((dat.regs.get (.low r .W32)).take 4).unsigned +
                ((dat.regs.get (.low d .W32)).take 4).unsigned + (dat.status.cf.toNat : Int),
            of := (dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32) +
                BitVec.ofNat 32 dat.status.cf.toNat).signed !=
              (dat.regs.get (.low r .W32)).signed + (dat.regs.get (.low d .W32)).signed +
                (dat.status.cf.toNat : Int) }
          regs := dat.regs.set64 d ((dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32) +
              BitVec.ofNat 32 dat.status.cf.toNat).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem sbbRR32_instrEffect :
    (instrEffect k (.regular aw .W32 (.sbb (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32) -
              BitVec.ofNat 32 dat.status.cf.toNat) {
            cf := (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32) -
                BitVec.ofNat 32 dat.status.cf.toNat).unsigned !=
              (dat.regs.get (.low d .W32)).unsigned - (dat.regs.get (.low r .W32)).unsigned -
                (dat.status.cf.toNat : Int)
            af := ((dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32) -
                BitVec.ofNat 32 dat.status.cf.toNat).take 4).unsigned !=
              ((dat.regs.get (.low d .W32)).take 4).unsigned -
                ((dat.regs.get (.low r .W32)).take 4).unsigned - (dat.status.cf.toNat : Int),
            of := (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32) -
                BitVec.ofNat 32 dat.status.cf.toNat).signed !=
              (dat.regs.get (.low d .W32)).signed - (dat.regs.get (.low r .W32)).signed -
                (dat.status.cf.toNat : Int) }
          regs := dat.regs.set64 d ((dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32) -
              BitVec.ofNat 32 dat.status.cf.toNat).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-- The common tail of the 32-bit `adc`/`sbb` proofs: from the model step reduced to
`write_user_rflags; write_iptr` with `updFlags` flags, the post. -/
theorem carry32_post [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {s s' : MachineState}
    {σ : XState} {Q : MachineState → Prop} (hR : R Enc.enc hints s σ) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (d : Reg64) (v : BitVec 32) {pc : BitVec 64}
    (hc : Canonical pc) (c p a z sf o : Bool)
    (hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (updFlags f (bool_to_bits c) (bool_to_bits p) (bool_to_bits a)
            (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o)) 0#32
          write_iptr .Mode_64bit (pc.setWidth 48)).run
        { σ with regs := gprSet σ.regs d (v.setWidth 64) })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs.set64 d (v.setWidth 64))
    (hz : s'.data.zmms = s.data.zmms) (hs : s'.data.status = ⟨c, p, a, z, sf, o⟩)
    (hdf : s'.data.df = s.data.df) (hdmem : s'.data.dmem = s.data.dmem)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hfl : (gprSet σ.regs d (v.setWidth 64)).get? .rflags = some f := by
    rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (v.setWidth 64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (v.setWidth 64)).insert .rflags
          (updFlags f (bool_to_bits c) (bool_to_bits p) (bool_to_bits a)
            (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o))).insert .rip pc
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hfl, rflagsMerge_updFlags]
    exact write_iptr_run hc (by rw [get?_insert_ne (by decide)]; exact hlog1)
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ hregs hz hs hdf hdmem hpc hcan

/-- One-step simulation (`InstrSimFor Enc.enc`) for `adc r32, r32` (`AdcRR32`). -/
theorem instrSim_adcRR32 : InstrSimFor Enc.enc AdcRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_alu_rr32 (h := hints k) (aw := aw) 2 rfl hbs
  rw [adcRR32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 4 2 ((A.setWidth 32).setWidth 64)
      ((B.setWidth 32).setWidth 64) f).run σ' =
      .ok ((adcRes (A.setWidth 32) (B.setWidth 32) (cfIn f)).setWidth 64,
        adcFlags (A.setWidth 32) (B.setWidth 32) (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [gpr_adc_spec_4_run, setWidth_setWidth_32, setWidth_setWidth_32]
  have hw' : ((((adcRes (A.setWidth 32) (B.setWidth 32) (cfIn f)).setWidth 64).setWidth 32).setWidth
      64) = (adcRes (A.setWidth 32) (B.setWidth 32) (cfIn f)).setWidth 64 := by
    rw [setWidth_setWidth_32]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (adcFlags (A.setWidth 32) (B.setWidth 32) (cfIn f) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d ((adcRes (A.setWidth 32) (B.setWidth 32) (cfIn
            f)).setWidth 64) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      rw [step32_eg hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 2 (by decide)
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x11#8 pn) rx 0x11#8 m 0#8 = _
          rw [dispatch_11_raw]; simp [pfOf_lck]) hf hB hA hspec]
      simp only [aluWrite32, hw']
      rfl
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [step32_ge hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 2
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x13#8 pn) rx 0x13#8 m 0#8 = _
          rw [dispatch_13_raw]; simp [pfOf_lck]) hf hA hB hspec]
      simp only [aluWriteGE32, hw']
      rfl
  obtain ⟨hQ, hC⟩ := hstep
  rw [adcFlags, cfIn_eq h0] at hpre
  exact carry32_post hR hf d _ (hcan bs.length (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    (by rw [adc_res_comm]) rfl (adc_status32 _ _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `sbb r32, r32` (`SbbRR32`). -/
theorem instrSim_sbbRR32 : InstrSimFor Enc.enc SbbRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_alu_rr32 (h := hints k) (aw := aw) 3 rfl hbs
  rw [sbbRR32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 4 6 ((A.setWidth 32).setWidth 64)
      ((B.setWidth 32).setWidth 64) f).run σ' =
      .ok ((sbbRes (A.setWidth 32) (B.setWidth 32) (cfIn f)).setWidth 64,
        sbbFlags (A.setWidth 32) (B.setWidth 32) (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [gpr_sbb_spec_4_run, setWidth_setWidth_32, setWidth_setWidth_32]
  have hw' : ((((sbbRes (A.setWidth 32) (B.setWidth 32) (cfIn f)).setWidth 64).setWidth 32).setWidth
      64) = (sbbRes (A.setWidth 32) (B.setWidth 32) (cfIn f)).setWidth 64 := by
    rw [setWidth_setWidth_32]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (sbbFlags (A.setWidth 32) (B.setWidth 32) (cfIn f) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d ((sbbRes (A.setWidth 32) (B.setWidth 32) (cfIn
            f)).setWidth 64) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      rw [step32_eg hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 6 (by decide)
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x19#8 pn) rx 0x19#8 m 0#8 = _
          rw [dispatch_19_raw]; simp [pfOf_lck]) hf hB hA hspec]
      simp only [aluWrite32, hw']
      rfl
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [step32_ge hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 6
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x1B#8 pn) rx 0x1B#8 m 0#8 = _
          rw [dispatch_1B_raw]; simp [pfOf_lck]) hf hA hB hspec]
      simp only [aluWriteGE32, hw']
      rfl
  obtain ⟨hQ, hC⟩ := hstep
  rw [sbbFlags, cfIn_eq h0] at hpre
  exact carry32_post hR hf d _ (hcan bs.length (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    rfl rfl (sbb_status32 _ _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluCarry
