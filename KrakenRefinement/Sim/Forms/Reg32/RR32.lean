import KrakenRefinement.Sim.Forms.AluReg.Alu32
import KrakenRefinement.Sim.Forms.AluImm.AluRI32

/-!
# Batch `Reg32` (EXTEND-ABC A-16): `sub`, `and`, `cmp` on two 32-bit registers

The encoder emits `29 /r`, `21 /r`, `39 /r` (`2B`, `23`, `3B` under `swap`), mod = 11, a REX
byte without W only for r8d..r15d, as for `add`/`or r32, r32` (`Sim/Forms/AluReg/Alu32.lean`),
whose proofs these copy: `sub` with all six flags (`subFlags32`, Kraken's status by
`cmp_status32`), `and` through the logic core (AF undefined), `cmp` writing no register.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.AluReg KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Reg32

/-- `sub r32, r32`. -/
def SubRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.sub (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-- `and r32, r32`. -/
def AndRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.and (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-- `cmp r32, r32`. -/
def CmpRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.cmp (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem sub32_instrEffect :
    (instrEffect k (.regular aw .W32 (.sub (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)) {
            cf := (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)).unsigned !=
              (dat.regs.get (.low d .W32)).unsigned - (dat.regs.get (.low r .W32)).unsigned
            af := ((dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)).take 4).unsigned !=
              ((dat.regs.get (.low d .W32)).take 4).unsigned -
                ((dat.regs.get (.low r .W32)).take 4).unsigned,
            of := (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)).signed !=
              (dat.regs.get (.low d .W32)).signed - (dat.regs.get (.low r .W32)).signed }
          regs := dat.regs.set64 d
            ((dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem and32_instrEffect :
    (instrEffect k (.regular aw .W32 (.and (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) &&& dat.regs.get (.low r .W32))
            { cf := false, of := false, af }
          regs := dat.regs.set64 d
            ((dat.regs.get (.low d .W32) &&& dat.regs.get (.low r .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem cmp32_instrEffect :
    (instrEffect k (.regular aw .W32 (.cmp (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)) {
            cf := (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)).unsigned !=
              (dat.regs.get (.low d .W32)).unsigned - (dat.regs.get (.low r .W32)).unsigned
            af := ((dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)).take 4).unsigned !=
              ((dat.regs.get (.low d .W32)).take 4).unsigned -
                ((dat.regs.get (.low r .W32)).take 4).unsigned,
            of := (dat.regs.get (.low d .W32) - dat.regs.get (.low r .W32)).signed !=
              (dat.regs.get (.low d .W32)).signed - (dat.regs.get (.low r .W32)).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-! ## The proofs -/

/-- One-step simulation (`InstrSimFor Enc.enc`) for `sub r32, r32` (`SubRR32`). -/
theorem instrSim_subRR32 : InstrSimFor Enc.enc SubRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_alu_rr32 (h := hints k) (aw := aw) 5 rfl hbs
  rw [sub32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 4 4 ((A.setWidth 32).setWidth 64)
      ((B.setWidth 32).setWidth 64) f).run σ' =
      .ok ((A.setWidth 32 - B.setWidth 32).setWidth 64,
        subFlags32 (A.setWidth 32) (B.setWidth 32) f, 0#32) σ' := fun σ' => by
    rw [gpr_sub_spec_size4_run 4 (by decide), setWidth_setWidth_32, setWidth_setWidth_32]
  have hw' : ((((A.setWidth 32 - B.setWidth 32).setWidth 64).setWidth 32).setWidth 64) =
      (A.setWidth 32 - B.setWidth 32).setWidth 64 := by rw [setWidth_setWidth_32]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (subFlags32 (A.setWidth 32) (B.setWidth 32) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d ((A.setWidth 32 - B.setWidth 32).setWidth 64) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      rw [step32_eg hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 4 (by decide)
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x29#8 pn) rx 0x29#8 m 0#8 = _
          rw [dispatch_29_raw]; simp [pfOf_lck]) hf hB hA hspec]
      simp only [aluWrite32, hw']
      rfl
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [step32_ge hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 4
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x2B#8 pn) rx 0x2B#8 m 0#8 = _
          rw [dispatch_2B_raw]; simp [pfOf_lck]) hf hA hB hspec]
      simp only [aluWriteGE32, hw']
      rfl
  have hfl : (gprSet σ.regs d ((A.setWidth 32 - B.setWidth 32).setWidth 64)).get? .rflags =
      some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d ((A.setWidth 32 - B.setWidth 32).setWidth 64)).get?
      .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d ((A.setWidth 32 - B.setWidth 32).setWidth 64)).insert .rflags
          (subFlags32 (A.setWidth 32) (B.setWidth 32) f)).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    rw [hpre, run_bind, write_user_rflags_run _ hfl, subFlags32_eq, rflagsMerge_updFlags]
    exact write_iptr_run (hcan bs.length (Nat.le_refl _))
      (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [subFlags32_eq] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ σ.choiceState hrun hQ
    rfl rfl (cmp_status32 _ _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `and r32, r32` (`AndRR32`). -/
theorem instrSim_andRR32 : InstrSimFor Enc.enc AndRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_alu_rr32 (h := hints k) (aw := aw) 4 rfl hbs
  rw [and32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 4 3 ((A.setWidth 32).setWidth 64)
      ((B.setWidth 32).setWidth 64) f).run σ' =
      .ok ((A.setWidth 32 &&& B.setWidth 32).setWidth 64,
        logicFlags32 (A.setWidth 32 &&& B.setWidth 32) f, afMask) σ' := fun σ' => by
    rw [gpr_and_spec_4_run (Or.inl rfl), setWidth_setWidth_32, setWidth_setWidth_32]
  have hw' : ((((A.setWidth 32 &&& B.setWidth 32).setWidth 64).setWidth 32).setWidth 64) =
      (A.setWidth 32 &&& B.setWidth 32).setWidth 64 := by rw [setWidth_setWidth_32]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags32 (A.setWidth 32 &&& B.setWidth 32) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with
          regs := optSet σ.regs (some (d, (A.setWidth 32 &&& B.setWidth 32).setWidth 64)) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      rw [step32_eg hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 3 (by decide)
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x21#8 pn) rx 0x21#8 m 0#8 = _
          rw [dispatch_21_raw]; simp [pfOf_lck]) hf hB hA hspec]
      simp only [aluWrite32, hw']
      rfl
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [step32_ge hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 3
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x23#8 pn) rx 0x23#8 m 0#8 = _
          rw [dispatch_23_raw]; simp [pfOf_lck]) hf hA hB hspec]
      simp only [aluWriteGE32, hw']
      rfl
  exact logic_core hR hf _ _ _ _ _ (rflagsMergeAF_logicFlags32 _ _)
    (hcan bs.length (Nat.le_refl _)) hpre _ hstep (fun _ => rfl) (fun _ => rfl)
    (fun _ => status_from_result32 _ _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by simp [hlen, ← hpc])

/-- One-step simulation (`InstrSimFor Enc.enc`) for `cmp r32, r32` (`CmpRR32`). -/
theorem instrSim_cmpRR32 : InstrSimFor Enc.enc CmpRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_alu_rr32 (h := hints k) (aw := aw) 7 rfl hbs
  rw [cmp32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 4 8 ((A.setWidth 32).setWidth 64)
      ((B.setWidth 32).setWidth 64) f).run σ' =
      .ok ((A.setWidth 32 - B.setWidth 32).setWidth 64,
        subFlags32 (A.setWidth 32) (B.setWidth 32) f, 0#32) σ' := fun σ' => by
    rw [gpr_sub_spec_size4_run 8 (by decide), setWidth_setWidth_32, setWidth_setWidth_32]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (subFlags32 (A.setWidth 32) (B.setWidth 32) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        σ := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      rw [step32_eg hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 8 (by decide)
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x39#8 pn) rx 0x39#8 m 0#8 = _
          rw [dispatch_39_raw]; simp [pfOf_lck]) hf hB hA hspec]
      rfl
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [step32_ge hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 8
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x3B#8 pn) rx 0x3B#8 m 0#8 = _
          rw [dispatch_3B_raw]; simp [pfOf_lck]) hf hA hB hspec]
      rfl
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (subFlags32 (A.setWidth 32) (B.setWidth 32) f)).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hf, subFlags32_eq, rflagsMerge_updFlags]
    exact write_iptr_run (hcan bs.length (Nat.le_refl _))
      (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [subFlags32_eq] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_flags_rip hR hf _ _ _ _ _ _ _ hrun hQ rfl rfl (cmp_status32 _ _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Reg32
