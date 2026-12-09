import KrakenRefinement.Sim.Forms.AluImm.Ri64
import KrakenRefinement.Sim.Lib.AluRR64
import KrakenRefinement.Model.Forms.AddFlags

/-!
# Stage C2 (B2 `AluImm`): `add`/`sub`/`and r64, imm` and `cmp rax, imm`

* `AddRI64`, `SubRI64`, `AndRI64` (`AluRI64 op` of the plan): `op r64, imm` for every register
  (rax included, with its accumulator encoding `REX.W 05/2D/25 id`);
* `CmpRaxImm`: `cmp rax, imm` (`REX.W 83 /7 ib`, `REX.W 81 /7 id`, `REX.W 3D id`); the other
  registers are C1's `CmpRImm`.
All four go through `alu_ri64_pre`. Kraken's immediate is the 64-bit truncation of the value, the
model's the sign extension of the encoded imm8/imm32; they agree because the encoder only emits a
field when the value fits it (`signExtend_ofInt8/32`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `add r64, imm`. -/
def AddRI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.add (.reg (.low d .W64)) (.imm e))

/-- `sub r64, imm`. -/
def SubRI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.sub (.reg (.low d .W64)) (.imm e))

/-- `and r64, imm`. -/
def AndRI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.and (.reg (.low d .W64)) (.imm e))

/-- `cmp rax, imm`. -/
def CmpRaxImm (i : Instr) : Prop :=
  ∃ aw e, i = .regular aw .W64 (.cmp (.reg (.low .rax .W64)) (.imm e))

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's immediate operand of instruction `k`. -/
abbrev immK (e : ConstExpr) : BitVec 64 :=
  (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64

theorem addImm_instrEffect :
    (instrEffect k (.regular aw .W64 (.add (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (immK k e + dat.regs.get64 d) {
            cf := (immK k e + dat.regs.get64 d).unsigned !=
              (immK k e).unsigned + (dat.regs.get64 d).unsigned
            af := ((immK k e + dat.regs.get64 d).take 4).unsigned !=
              ((immK k e).take 4).unsigned + ((dat.regs.get64 d).take 4).unsigned,
            of := (immK k e + dat.regs.get64 d).signed !=
              (immK k e).signed + (dat.regs.get64 d).signed }
          regs := dat.regs.set64 d (immK k e + dat.regs.get64 d) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem subImm_instrEffect :
    (instrEffect k (.regular aw .W64 (.sub (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get64 d - immK k e) {
            cf := (dat.regs.get64 d - immK k e).unsigned !=
              (dat.regs.get64 d).unsigned - (immK k e).unsigned
            af := ((dat.regs.get64 d - immK k e).take 4).unsigned !=
              ((dat.regs.get64 d).take 4).unsigned - ((immK k e).take 4).unsigned,
            of := (dat.regs.get64 d - immK k e).signed !=
              (dat.regs.get64 d).signed - (immK k e).signed }
          regs := dat.regs.set64 d (dat.regs.get64 d - immK k e) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem andImm_instrEffect :
    (instrEffect k (.regular aw .W64 (.and (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get64 d &&& immK k e) { cf := false, of := false, af }
          regs := dat.regs.set64 d (dat.regs.get64 d &&& immK k e) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

end Kraken

/-- Kraken's `add` status with source `y` and destination `x`, in the shape of `addFlags x y`. -/
theorem add_status (x y : BitVec 64) :
    StatusFlags.from_result (y + x) {
      cf := (y + x).unsigned != y.unsigned + x.unsigned
      af := ((y + x).take 4).unsigned != (y.take 4).unsigned + (x.take 4).unsigned,
      of := (y + x).signed != y.signed + x.signed } =
    ⟨(x + y).toNat != x.toNat + y.toNat, bitCount ((x + y).toNat % 256) % 2 == 0,
      (x + y).toNat % 16 != x.toNat % 16 + y.toNat % 16, x + y == 0, (x + y).msb,
      (x + y).toInt != x.toInt + y.toInt⟩ := by
  rw [BitVec.add_comm y x, status_from_result]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, StatusFlags.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Int.add_comm y.toInt]

/-- `addFlags` in the `updFlags` shape. -/
theorem addFlags_eq (a b : BitVec 64) (f : BitVec 32) : addFlags a b f = updFlags f
    (bool_to_bits ((a + b).toNat != a.toNat + b.toNat))
    (bool_to_bits (bitCount ((a + b).toNat % 256) % 2 == 0))
    (bool_to_bits ((a + b).toNat % 16 != a.toNat % 16 + b.toNat % 16))
    (bool_to_bits (a + b == 0)) (bool_to_bits (a + b).msb)
    (bool_to_bits ((a + b).toInt != a.toInt + b.toInt)) := rfl

/-! ## The common start of the four proofs -/

/-- From the fetched bytes of `aluOp k` on `r` and `e` (`k` one of add/and/sub/cmp): the
immediate as Kraken reads it, and the model step up to the last two actions, for a spec result
the caller supplies. -/
theorem alu_ri64_start [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {r : Reg64} {e : ConstExpr} {op : Operation .W64} (kd : Nat)
    (hkd : kd = 0 ∨ kd = 4 ∨ kd = 5 ∨ kd = 7)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W64 op) =
      Enc.aluOp kd aw h (.reg (.low r .W64)) (.imm e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W64 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs r = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ B, immK k e = B ∧ ∀ {res : BitVec 64} {out undef : BitVec 32},
      (∀ σ', (gpr_arith_logic_spec 8 (accNum (UInt8.ofNat (kd * 8 + 5)).toBitVec) A B f).run σ' =
        .ok (res, out, undef) σ') →
      (x86_fetch_decode_execute ()).run σ =
        (do write_user_rflags out undef
            write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
          { σ with
            regs := aluWrite (accNum (UInt8.ofNat (kd * 8 + 5)).toBitVec) σ.regs r res } := by
  have hkd8 : kd < 8 := by omega
  have hshape := enc_alu_ri64 (h := hints k) (aw := aw) kd hkd8 (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  refine ⟨BitVec.ofInt 64 x.toInt, ?_, fun hspec => alu_ri64_pre hm hrip hbytes hcan kd hkd
    hshape hA hf hspec⟩
  unfold immK
  rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, Int64.toInt,
    BitVec.ofInt_toInt]
  rfl

/-! ## The four forms -/

theorem accNum_add : accNum (UInt8.ofNat (0 * 8 + 5)).toBitVec = 0 := by
  simp [accNum]
theorem accNum_and : accNum (UInt8.ofNat (4 * 8 + 5)).toBitVec = 3 := by
  simp [accNum]
theorem accNum_sub : accNum (UInt8.ofNat (5 * 8 + 5)).toBitVec = 4 := by
  simp [accNum]
theorem accNum_cmp : accNum (UInt8.ofNat (7 * 8 + 5)).toBitVec = 8 := by
  simp [accNum]

theorem instrSim_addRI64 : InstrSimFor Enc.enc AddRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [addImm_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  obtain ⟨B, hB, hpre⟩ := alu_ri64_start (aw := aw) (r := d) (e := e) 0 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
  rw [hB] at hstep
  generalize s.data.regs.get64 d = A at hstep hA hpre
  have hres : addOut A B f = (A + B, addFlags A B f, 0#32) :=
    Prod.ext (addOut_fst A B f) (Prod.ext (addOut_flags A B f) (by simp only [addOut]; rfl))
  have hpre := hpre (res := A + B) (out := addFlags A B f) (undef := 0#32) (fun σ' => by
    simp only [accNum_add, gpr_arith_logic_spec,
      gpr_arith_logic_spec_8, gpr_add_spec_8_run, hres])
  have hlog := hm.log_register_writes
  have hfl : (gprSet σ.regs d (A + B)).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A + B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A + B)).insert .rflags (addFlags A B f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hpre, accNum_add, run_bind]
    simp only [aluWrite, show (0 == 8 || 0 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    rw [write_user_rflags_run _ hfl, rflagsMerge_addFlags]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [addFlags_eq] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ (by rw [BitVec.add_comm]) rfl
    (add_status A B) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_subRI64 : InstrSimFor Enc.enc SubRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [subImm_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  obtain ⟨B, hB, hpre⟩ := alu_ri64_start (aw := aw) (r := d) (e := e) 5 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
  rw [hB] at hstep
  generalize s.data.regs.get64 d = A at hstep hA hpre
  have hpre := hpre (res := A - B) (out := subFlags A B f) (undef := 0#32) (fun σ' => by
    simp only [accNum_sub, gpr_arith_logic_spec,
      gpr_arith_logic_spec_8, gpr_sub_spec_8_run])
  have hlog := hm.log_register_writes
  have hfl : (gprSet σ.regs d (A - B)).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A - B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A - B)).insert .rflags (subFlags A B f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hpre, accNum_sub, run_bind]
    simp only [aluWrite, show (4 == 8 || 4 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    rw [write_user_rflags_run _ hfl, subFlags_eq, rflagsMerge_updFlags]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [subFlags_eq] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl (cmp_status A B) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_andRI64 : InstrSimFor Enc.enc AndRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [andImm_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  obtain ⟨B, hB, hpre⟩ := alu_ri64_start (aw := aw) (r := d) (e := e) 4 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
  rw [hB] at hstep
  generalize s.data.regs.get64 d = A at hstep hA hpre
  have hpre := hpre (res := A &&& B) (out := logicFlags (A &&& B) f) (undef := afMask)
    (fun σ' => by
      simp only [accNum_and,
        gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_and_spec_8_run])
  have hlog := hm.log_register_writes
  have hfl : (gprSet σ.regs d (A &&& B)).get? .rflags = some f := by
    rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A &&& B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A &&& B)).insert .rflags
          (rflagsMergeAF f (logicFlags (A &&& B) f) (undefBit σ))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, accNum_and, run_bind]
    simp only [aluWrite, show (3 == 8 || 3 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    rw [write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_cmpRaxImm : InstrSimFor Enc.enc CmpRaxImm := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [cmpImm_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 .rax
  obtain ⟨B, hB, hpre⟩ := alu_ri64_start (aw := aw) (r := .rax) (e := e) 7 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
  obtain ⟨hQ, hC⟩ := hstep
  simp only [immK] at hB
  rw [hB] at hQ hC
  generalize s.data.regs.get64 .rax = A at hQ hC hA hpre
  have hpre := hpre (res := A - B) (out := subFlags A B f) (undef := 0#32) (fun σ' => by
    simp only [accNum_cmp, gpr_arith_logic_spec,
      gpr_arith_logic_spec_8, gpr_sub_spec_8_run])
  have hlog := hm.log_register_writes
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (subFlags A B f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hpre, accNum_cmp, run_bind]
    simp only [aluWrite, show (8 == 8 || 8 == 7) = true from rfl, ↓reduceIte]
    rw [write_user_rflags_run _ hf, subFlags_eq, rflagsMerge_updFlags]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [subFlags_eq] at hrun
  exact sim_flags_rip hR hf _ _ _ _ _ _ _ hrun hQ rfl rfl (cmp_status A B) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluImm
