import KrakenRefinement.Sim.Forms.AluCarry.RiStart
import KrakenRefinement.Sim.Forms.AluReg.Alu32
import KrakenRefinement.Sim.Forms.AluCarry.RR32

/-!
# Batch `Reg32` (EXTEND-ABC A-16): the ALU group with an immediate, the missing digits

`or`/`xor r64, imm` (`REX.W 81/83 /1, /6`, rax: `0D`, `35`) and `add`/`sub`/`and`/`xor r32, imm`
(`81/83 /0, /5, /4, /6`, eax: `05 2D 25 35`). Each proof copies the existing proof for a
sibling digit (`and r64, imm`, `or`/`cmp r32, imm`, `Sim/Forms/AluImm`), with the common starts
`alu_ri64_startG`/`alu_ri32_startG` that accept every digit.

Shared with batch `AluCarry`: those starts live in `Sim/Forms/AluCarry/RiStart.lean`
(namespace `Sim.AluImm`), and the accumulator runs (`IsAccG`, `accNumG`) in
`Model/Forms/AluCarry/Acc.lean` (namespace `Model.AluImm`). They were written for both batches
and placed with `AluCarry` because that batch landed first; `Reg32/Test.lean` uses them too.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.AluReg
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.AluReg

namespace KrakenRefinement.Sim.Reg32

/-- `or r64, imm`. -/
def OrRI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.or (.reg (.low d .W64)) (.imm e))

/-- `xor r64, imm`. -/
def XorRI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.xor (.reg (.low d .W64)) (.imm e))

/-- `add r32, imm`. -/
def AddRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.add (.reg (.low d .W32)) (.imm e))

/-- `sub r32, imm`. -/
def SubRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.sub (.reg (.low d .W32)) (.imm e))

/-- `and r32, imm`. -/
def AndRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.and (.reg (.low d .W32)) (.imm e))

/-- `xor r32, imm`. -/
def XorRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.xor (.reg (.low d .W32)) (.imm e))

theorem accNumG_0 : accNumG (UInt8.ofNat (0 * 8 + 5)).toBitVec = 0 := by simp [accNumG]
theorem accNumG_1 : accNumG (UInt8.ofNat (1 * 8 + 5)).toBitVec = 1 := by simp [accNumG]
theorem accNumG_4 : accNumG (UInt8.ofNat (4 * 8 + 5)).toBitVec = 3 := by simp [accNumG]
theorem accNumG_5 : accNumG (UInt8.ofNat (5 * 8 + 5)).toBitVec = 4 := by simp [accNumG]
theorem accNumG_6 : accNumG (UInt8.ofNat (6 * 8 + 5)).toBitVec = 5 := by simp [accNumG]

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem orImm64_instrEffect :
    (instrEffect k (.regular aw .W64 (.or (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get64 d ||| immK k e) { cf := false, of := false, af }
          regs := dat.regs.set64 d (dat.regs.get64 d ||| immK k e) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem xorImm64_instrEffect :
    (instrEffect k (.regular aw .W64 (.xor (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get64 d ^^^ immK k e) { cf := false, of := false, af }
          regs := dat.regs.set64 d (dat.regs.get64 d ^^^ immK k e) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem andImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.and (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) &&& immK32 k e)
            { cf := false, of := false, af }
          regs := dat.regs.set64 d ((dat.regs.get (.low d .W32) &&& immK32 k e).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem xorImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.xor (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) ^^^ immK32 k e)
            { cf := false, of := false, af }
          regs := dat.regs.set64 d ((dat.regs.get (.low d .W32) ^^^ immK32 k e).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem addImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.add (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (immK32 k e + dat.regs.get (.low d .W32)) {
            cf := (immK32 k e + dat.regs.get (.low d .W32)).unsigned !=
              (immK32 k e).unsigned + (dat.regs.get (.low d .W32)).unsigned
            af := ((immK32 k e + dat.regs.get (.low d .W32)).take 4).unsigned !=
              ((immK32 k e).take 4).unsigned + ((dat.regs.get (.low d .W32)).take 4).unsigned,
            of := (immK32 k e + dat.regs.get (.low d .W32)).signed !=
              (immK32 k e).signed + (dat.regs.get (.low d .W32)).signed }
          regs := dat.regs.set64 d ((immK32 k e + dat.regs.get (.low d .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem subImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.sub (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) - immK32 k e) {
            cf := (dat.regs.get (.low d .W32) - immK32 k e).unsigned !=
              (dat.regs.get (.low d .W32)).unsigned - (immK32 k e).unsigned
            af := ((dat.regs.get (.low d .W32) - immK32 k e).take 4).unsigned !=
              ((dat.regs.get (.low d .W32)).take 4).unsigned - ((immK32 k e).take 4).unsigned,
            of := (dat.regs.get (.low d .W32) - immK32 k e).signed !=
              (dat.regs.get (.low d .W32)).signed - (immK32 k e).signed }
          regs := dat.regs.set64 d ((dat.regs.get (.low d .W32) - immK32 k e).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-! ## The proofs -/

/-- One-step simulation (`InstrSimFor Enc.enc`) for `or r64, imm` (`OrRI64`). -/
theorem instrSim_orRI64 : InstrSimFor Enc.enc OrRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [orImm64_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  obtain ⟨B, hB, hpre⟩ := alu_ri64_startG (aw := aw) (r := d) (e := e) 1 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
  rw [hB] at hstep
  generalize s.data.regs.get64 d = A at hstep hA hpre
  have hpre := hpre (res := A ||| B) (out := logicFlags (A ||| B) f) (undef := afMask)
    (fun σ' => by
      simp only [accNumG_1,
        gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_or_spec_8_run])
  have hlog := hm.log_register_writes
  have hfl : (gprSet σ.regs d (A ||| B)).get? .rflags = some f := by
    rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A ||| B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A ||| B)).insert .rflags
          (rflagsMergeAF f (logicFlags (A ||| B) f) (undefBit σ))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, accNumG_1, run_bind]
    simp only [aluWrite, show (1 == 8 || 1 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    rw [write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `xor r64, imm` (`XorRI64`). -/
theorem instrSim_xorRI64 : InstrSimFor Enc.enc XorRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [xorImm64_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  obtain ⟨B, hB, hpre⟩ := alu_ri64_startG (aw := aw) (r := d) (e := e) 6 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
  rw [hB] at hstep
  generalize s.data.regs.get64 d = A at hstep hA hpre
  have hpre := hpre (res := A ^^^ B) (out := logicFlags (A ^^^ B) f) (undef := afMask)
    (fun σ' => by
      simp only [accNumG_6,
        gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run])
  have hlog := hm.log_register_writes
  have hfl : (gprSet σ.regs d (A ^^^ B)).get? .rflags = some f := by
    rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A ^^^ B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A ^^^ B)).insert .rflags
          (rflagsMergeAF f (logicFlags (A ^^^ B) f) (undefBit σ))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, accNumG_6, run_bind]
    simp only [aluWrite, show (5 == 8 || 5 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    rw [write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `and r32, imm` (`AndRI32`). -/
theorem instrSim_andRI32 : InstrSimFor Enc.enc AndRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [andImm32_instrEffect, get_low32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre := alu_ri32_startG (aw := aw) (r := d) (e := e) 4 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
    (res := ((A.setWidth 32 &&& immK32 k e).setWidth 64))
    (out := logicFlags32 (A.setWidth 32 &&& immK32 k e) f) (undef := afMask) (fun σ' => by
      rw [accNumG_4, gpr_and_spec_4_run (Or.inl rfl), setWidth_setWidth_32, setWidth_setWidth_32])
  have hlog := hm.log_register_writes
  have hw' : (((A.setWidth 32 &&& immK32 k e).setWidth 64).setWidth 32).setWidth 64 =
      (A.setWidth 32 &&& immK32 k e).setWidth 64 := by rw [setWidth_setWidth_32]
  have hfl : (gprSet σ.regs d ((A.setWidth 32 &&& immK32 k e).setWidth 64)).get? .rflags =
      some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d ((A.setWidth 32 &&& immK32 k e).setWidth 64)).get?
      .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d ((A.setWidth 32 &&& immK32 k e).setWidth 64)).insert .rflags
          (rflagsMergeAF f (logicFlags32 (A.setWidth 32 &&& immK32 k e) f) (undefBit σ))).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, accNumG_4, run_bind]
    simp only [aluWrite32, show (3 == 8 || 3 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, hw']
    rw [write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags32] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result32 _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `xor r32, imm` (`XorRI32`). -/
theorem instrSim_xorRI32 : InstrSimFor Enc.enc XorRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [xorImm32_instrEffect, get_low32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre := alu_ri32_startG (aw := aw) (r := d) (e := e) 6 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
    (res := ((A.setWidth 32 ^^^ immK32 k e).setWidth 64))
    (out := logicFlags32 (A.setWidth 32 ^^^ immK32 k e) f) (undef := afMask) (fun σ' => by
      rw [accNumG_6, gpr_xor_spec_size4_run, setWidth_setWidth_32, setWidth_setWidth_32])
  have hlog := hm.log_register_writes
  have hw' : (((A.setWidth 32 ^^^ immK32 k e).setWidth 64).setWidth 32).setWidth 64 =
      (A.setWidth 32 ^^^ immK32 k e).setWidth 64 := by rw [setWidth_setWidth_32]
  have hfl : (gprSet σ.regs d ((A.setWidth 32 ^^^ immK32 k e).setWidth 64)).get? .rflags =
      some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d ((A.setWidth 32 ^^^ immK32 k e).setWidth 64)).get?
      .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d ((A.setWidth 32 ^^^ immK32 k e).setWidth 64)).insert .rflags
          (rflagsMergeAF f (logicFlags32 (A.setWidth 32 ^^^ immK32 k e) f) (undefBit σ))).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, accNumG_6, run_bind]
    simp only [aluWrite32, show (5 == 8 || 5 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, hw']
    rw [write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags32] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result32 _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `sub r32, imm` (`SubRI32`). -/
theorem instrSim_subRI32 : InstrSimFor Enc.enc SubRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [subImm32_instrEffect, get_low32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre := alu_ri32_startG (aw := aw) (r := d) (e := e) 5 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
    (res := (A.setWidth 32 - immK32 k e).setWidth 64)
    (out := subFlags32 (A.setWidth 32) (immK32 k e) f) (undef := 0#32) (fun σ' => by
      rw [accNumG_5, gpr_sub_spec_size4_run 4 (by decide), setWidth_setWidth_32,
        setWidth_setWidth_32])
  have hw' : (((A.setWidth 32 - immK32 k e).setWidth 64).setWidth 32).setWidth 64 =
      (A.setWidth 32 - immK32 k e).setWidth 64 := by rw [setWidth_setWidth_32]
  rw [accNumG_5] at hpre
  simp only [aluWrite32, show (4 == 8 || 4 == 7) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, hw'] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  rw [subFlags32_eq] at hpre
  exact AluCarry.carry32_post hR hf d _ (hcan bs.length (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    rfl rfl (cmp_status32 _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `add r32, imm` (`AddRI32`). -/
theorem instrSim_addRI32 : InstrSimFor Enc.enc AddRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [addImm32_instrEffect, get_low32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre := alu_ri32_startG (aw := aw) (r := d) (e := e) 0 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
    (res := (A.setWidth 32 + immK32 k e).setWidth 64)
    (out := addFlags32 (A.setWidth 32) (immK32 k e) f) (undef := 0#32) (fun σ' => by
      rw [accNumG_0, gpr_add_spec_4_run, setWidth_setWidth_32, setWidth_setWidth_32])
  have hw' : (((A.setWidth 32 + immK32 k e).setWidth 64).setWidth 32).setWidth 64 =
      (A.setWidth 32 + immK32 k e).setWidth 64 := by rw [setWidth_setWidth_32]
  rw [accNumG_0] at hpre
  simp only [aluWrite32, show (0 == 8 || 0 == 7) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, hw'] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  rw [addFlags32] at hpre
  exact AluCarry.carry32_post hR hf d _ (hcan bs.length (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    (by rw [BitVec.add_comm]) rfl (add32_status _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Reg32
