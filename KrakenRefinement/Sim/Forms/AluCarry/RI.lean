import KrakenRefinement.Sim.Forms.AluCarry.RiStart
import KrakenRefinement.Sim.Forms.AluCarry.RR32

/-!
# Batch `AluCarry` (EXTEND-ABC A-1): `adc`/`sbb` with an immediate, on a 64- or 32-bit register

The encoder emits `[REX.W] 83 /2 ib`, `[REX.W] 81 /2 id` and, for rax/eax, `[REX.W] 15 id`
(`sbb`: `/3`, `1D`), as for every ALU operation. The model steps are the common starts
`alu_ri64_startG`/`alu_ri32_startG` with the spec runs of `Model/Forms/AluCarry/Spec.lean`;
Kraken reads the immediate at the instruction's width (`immK`, `immK32`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.AluCarry
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.AluCarry

/-- `adc r64, imm`. -/
def AdcRI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.adc (.reg (.low d .W64)) (.imm e))

/-- `sbb r64, imm`. -/
def SbbRI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.sbb (.reg (.low d .W64)) (.imm e))

/-- `adc r32, imm`. -/
def AdcRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.adc (.reg (.low d .W32)) (.imm e))

/-- `sbb r32, imm`. -/
def SbbRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.sbb (.reg (.low d .W32)) (.imm e))

theorem accNumG_adc : accNumG (UInt8.ofNat (2 * 8 + 5)).toBitVec = 2 := by simp [accNumG]
theorem accNumG_sbb : accNumG (UInt8.ofNat (3 * 8 + 5)).toBitVec = 6 := by simp [accNumG]

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem adcImm64_instrEffect :
    (instrEffect k (.regular aw .W64 (.adc (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (immK k e + dat.regs.get64 d + BitVec.ofNat 64
              dat.status.cf.toNat) {
            cf := (immK k e + dat.regs.get64 d + BitVec.ofNat 64 dat.status.cf.toNat).unsigned !=
              (immK k e).unsigned + (dat.regs.get64 d).unsigned + (dat.status.cf.toNat : Int)
            af := ((immK k e + dat.regs.get64 d + BitVec.ofNat 64 dat.status.cf.toNat).take
                4).unsigned !=
              ((immK k e).take 4).unsigned + ((dat.regs.get64 d).take
                  4).unsigned + (dat.status.cf.toNat : Int),
            of := (immK k e + dat.regs.get64 d + BitVec.ofNat 64 dat.status.cf.toNat).signed !=
              (immK k e).signed + (dat.regs.get64 d).signed + (dat.status.cf.toNat : Int) }
          regs := dat.regs.set64 d (immK k e + dat.regs.get64 d + BitVec.ofNat 64
              dat.status.cf.toNat) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem sbbImm64_instrEffect :
    (instrEffect k (.regular aw .W64 (.sbb (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get64 d - immK k e - BitVec.ofNat 64
              dat.status.cf.toNat) {
            cf := (dat.regs.get64 d - immK k e - BitVec.ofNat 64 dat.status.cf.toNat).unsigned !=
              (dat.regs.get64 d).unsigned - (immK k e).unsigned - (dat.status.cf.toNat : Int)
            af := ((dat.regs.get64 d - immK k e - BitVec.ofNat 64 dat.status.cf.toNat).take
                4).unsigned !=
              ((dat.regs.get64 d).take 4).unsigned - ((immK k e).take
                  4).unsigned - (dat.status.cf.toNat : Int),
            of := (dat.regs.get64 d - immK k e - BitVec.ofNat 64 dat.status.cf.toNat).signed !=
              (dat.regs.get64 d).signed - (immK k e).signed - (dat.status.cf.toNat : Int) }
          regs := dat.regs.set64 d (dat.regs.get64 d - immK k e - BitVec.ofNat 64
              dat.status.cf.toNat) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem adcImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.adc (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (immK32 k e + dat.regs.get (.low d .W32) + BitVec.ofNat 32
              dat.status.cf.toNat) {
            cf := (immK32 k e + dat.regs.get (.low d .W32) + BitVec.ofNat 32
                dat.status.cf.toNat).unsigned !=
              (immK32 k e).unsigned + (dat.regs.get (.low d .W32)).unsigned + (dat.status.cf.toNat
                  : Int)
            af := ((immK32 k e + dat.regs.get (.low d .W32) + BitVec.ofNat 32
                dat.status.cf.toNat).take 4).unsigned !=
              ((immK32 k e).take 4).unsigned + ((dat.regs.get (.low d .W32)).take
                  4).unsigned + (dat.status.cf.toNat : Int),
            of := (immK32 k e + dat.regs.get (.low d .W32) + BitVec.ofNat 32
                dat.status.cf.toNat).signed !=
              (immK32 k e).signed + (dat.regs.get (.low d .W32)).signed + (dat.status.cf.toNat :
                  Int) }
          regs := dat.regs.set64 d ((immK32 k e + dat.regs.get (.low d .W32) + BitVec.ofNat 32
              dat.status.cf.toNat).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem sbbImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.sbb (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) - immK32 k e - BitVec.ofNat 32
              dat.status.cf.toNat) {
            cf := (dat.regs.get (.low d .W32) - immK32 k e - BitVec.ofNat 32
                dat.status.cf.toNat).unsigned !=
              (dat.regs.get (.low d .W32)).unsigned - (immK32 k e).unsigned - (dat.status.cf.toNat
                  : Int)
            af := ((dat.regs.get (.low d .W32) - immK32 k e - BitVec.ofNat 32
                dat.status.cf.toNat).take 4).unsigned !=
              ((dat.regs.get (.low d .W32)).take 4).unsigned - ((immK32 k e).take
                  4).unsigned - (dat.status.cf.toNat : Int),
            of := (dat.regs.get (.low d .W32) - immK32 k e - BitVec.ofNat 32
                dat.status.cf.toNat).signed !=
              (dat.regs.get (.low d .W32)).signed - (immK32 k e).signed - (dat.status.cf.toNat :
                  Int) }
          regs := dat.regs.set64 d ((dat.regs.get (.low d .W32) - immK32 k e - BitVec.ofNat 32
              dat.status.cf.toNat).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-- One-step simulation (`InstrSimFor Enc.enc`) for `adc r64, imm` (`AdcRI64`). -/
theorem instrSim_adcRI64 : InstrSimFor Enc.enc AdcRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [adcImm64_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hA := hR.regs.1 d
  obtain ⟨B, hB, hpre⟩ := alu_ri64_startG (aw := aw) (r := d) (e := e) 2 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
  rw [hB] at hstep
  generalize s.data.regs.get64 d = A at hstep hA hpre
  have hpre := hpre (res := adcRes A B (cfIn f)) (out := adcFlags A B (cfIn f) f) (undef := 0#32)
    (fun σ' => by rw [accNumG_adc]; exact gpr_adc_spec_8_run' A B f σ')
  have hlog := hm.log_register_writes
  have hfl : (gprSet σ.regs d (adcRes A B (cfIn f))).get? .rflags = some f := by
    rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (adcRes A B (cfIn f))).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (adcRes A B (cfIn f))).insert .rflags (adcFlags A B (cfIn f)
            f)).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hpre, accNumG_adc, run_bind]
    simp only [aluWrite, show (2 == 8 || 2 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    rw [write_user_rflags_run _ hfl, adcFlags, rflagsMerge_updFlags]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [adcFlags, cfIn_eq h0] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ (by rw [adc_res_comm]) rfl (adc_status64 A
      B _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `sbb r64, imm` (`SbbRI64`). -/
theorem instrSim_sbbRI64 : InstrSimFor Enc.enc SbbRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [sbbImm64_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hA := hR.regs.1 d
  obtain ⟨B, hB, hpre⟩ := alu_ri64_startG (aw := aw) (r := d) (e := e) 3 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
  rw [hB] at hstep
  generalize s.data.regs.get64 d = A at hstep hA hpre
  have hpre := hpre (res := sbbRes A B (cfIn f)) (out := sbbFlags A B (cfIn f) f) (undef := 0#32)
    (fun σ' => by rw [accNumG_sbb]; exact gpr_sbb_spec_8_run' A B f σ')
  have hlog := hm.log_register_writes
  have hfl : (gprSet σ.regs d (sbbRes A B (cfIn f))).get? .rflags = some f := by
    rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (sbbRes A B (cfIn f))).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (sbbRes A B (cfIn f))).insert .rflags (sbbFlags A B (cfIn f)
            f)).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hpre, accNumG_sbb, run_bind]
    simp only [aluWrite, show (6 == 8 || 6 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    rw [write_user_rflags_run _ hfl, sbbFlags, rflagsMerge_updFlags]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [sbbFlags, cfIn_eq h0] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl (sbb_status64 A B _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `adc r32, imm` (`AdcRI32`). -/
theorem instrSim_adcRI32 : InstrSimFor Enc.enc AdcRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [adcImm32_instrEffect, get_low32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre := alu_ri32_startG (aw := aw) (r := d) (e := e) 2 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
    (res := (adcRes (A.setWidth 32) (immK32 k e) (cfIn f)).setWidth 64)
    (out := adcFlags (A.setWidth 32) (immK32 k e) (cfIn f) f) (undef := 0#32) (fun σ' => by
      rw [accNumG_adc, gpr_adc_spec_4_run, setWidth_setWidth_32, setWidth_setWidth_32])
  have hw' : (((adcRes (A.setWidth 32) (immK32 k e) (cfIn f)).setWidth 64).setWidth
      32).setWidth 64 =
      (adcRes (A.setWidth 32) (immK32 k e) (cfIn f)).setWidth 64 := by rw [setWidth_setWidth_32]
  rw [accNumG_adc] at hpre
  simp only [aluWrite32, show (2 == 8 || 2 == 7) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, hw'] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  rw [adcFlags, cfIn_eq h0] at hpre
  exact carry32_post hR hf d _ (hcan bs.length (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    (by rw [adc_res_comm]) rfl (adc_status32 _ _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `sbb r32, imm` (`SbbRI32`). -/
theorem instrSim_sbbRI32 : InstrSimFor Enc.enc SbbRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [sbbImm32_instrEffect, get_low32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre := alu_ri32_startG (aw := aw) (r := d) (e := e) 3 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
    (res := (sbbRes (A.setWidth 32) (immK32 k e) (cfIn f)).setWidth 64)
    (out := sbbFlags (A.setWidth 32) (immK32 k e) (cfIn f) f) (undef := 0#32) (fun σ' => by
      rw [accNumG_sbb, gpr_sbb_spec_4_run, setWidth_setWidth_32, setWidth_setWidth_32])
  have hw' : (((sbbRes (A.setWidth 32) (immK32 k e) (cfIn f)).setWidth 64).setWidth
      32).setWidth 64 =
      (sbbRes (A.setWidth 32) (immK32 k e) (cfIn f)).setWidth 64 := by rw [setWidth_setWidth_32]
  rw [accNumG_sbb] at hpre
  simp only [aluWrite32, show (6 == 8 || 6 == 7) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, hw'] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  rw [sbbFlags, cfIn_eq h0] at hpre
  exact carry32_post hR hf d _ (hcan bs.length (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    rfl rfl (sbb_status32 _ _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluCarry
