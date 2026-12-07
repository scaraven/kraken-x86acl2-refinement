import KrakenRefinement.Sim.Lib.AluRR

/-!
# Layer (b), Stage C1 library use: `and`, `or`, `sub` on two 64-bit registers

The remaining 64-bit register-register ALU forms with both encodings (`REX.W 21/23`, `09/0B`,
`29/2B`), proved with the generic steps `alu_eg_rr_run`/`alu_ge_rr_run`, the dispatch lemmas
`dispatch_21/23/09/0B/29/2B` and the spec runs `gpr_and_spec_8_run`, `gpr_or_spec_8_run`,
`gpr_sub_spec_8_run`. `and`/`or` follow `instrSim_xorRR` (undefined AF), `sub` follows
`instrSim_cmpRR` with the register write.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `and r64, r64`. -/
def AndRR (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.and (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-- `or r64, r64`. -/
def OrRR (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.or (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-- `sub r64, r64`. -/
def SubRR (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.sub (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

theorem and_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.and (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get64 d &&& dat.regs.get64 r)
            { cf := false, of := false, af }
          regs := dat.regs.set64 d (dat.regs.get64 d &&& dat.regs.get64 r) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem or_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.or (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get64 d ||| dat.regs.get64 r)
            { cf := false, of := false, af }
          regs := dat.regs.set64 d (dat.regs.get64 d ||| dat.regs.get64 r) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem sub_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.sub (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get64 d - dat.regs.get64 r) {
            cf := (dat.regs.get64 d - dat.regs.get64 r).unsigned !=
              (dat.regs.get64 d).unsigned - (dat.regs.get64 r).unsigned
            af := ((dat.regs.get64 d - dat.regs.get64 r).take 4).unsigned !=
              ((dat.regs.get64 d).take 4).unsigned - ((dat.regs.get64 r).take 4).unsigned,
            of := (dat.regs.get64 d - dat.regs.get64 r).signed !=
              (dat.regs.get64 d).signed - (dat.regs.get64 r).signed }
          regs := dat.regs.set64 d (dat.regs.get64 d - dat.regs.get64 r) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

/-! ## `and r64, r64` -/

theorem instrSim_andRR : InstrSimFor Enc.enc AndRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_alu_rr (h := hints k) (aw := aw) 4 rfl hbs
  rw [and_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hfl : (gprSet σ.regs d (A &&& B)).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A &&& B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 3 A B f).run σ' =
      .ok (A &&& B, logicFlags (A &&& B) f, afMask) σ' := fun σ' => by
    simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_and_spec_8_run]
  -- the model step, in both encodings, reduced to the flag/rip tail
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A &&& B) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (A &&& B) } := by
    cases hsw : (hints k).swap
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes r d (by simp [hsw])
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      have := alu_eg_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 3 (by decide) (dispatch_21 · · _ _) hf
        (by rw [hd]; exact hA) (by rw [hr]; exact hB) hspec
      rw [this, hd]; rfl
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes d r (by simp [hsw])
      simp only [hsw, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      have := alu_ge_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 3 (dispatch_23 · · _ _) hf
        (by rw [hdg]; exact hA) (by rw [hrm]; exact hB) hspec
      rw [this, hdg]; rfl
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A &&& B)).insert .rflags
          (rflagsMergeAF f (logicFlags (A &&& B) f) (undefBit σ))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 3)
        choiceState := undefNext σ } := by
    rw [hpre, run_bind, write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hc 3 (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result _ _) rfl rfl (by simp [hsize, ← hpc]) hC.1

/-! ## `or r64, r64` -/

theorem instrSim_orRR : InstrSimFor Enc.enc OrRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_alu_rr (h := hints k) (aw := aw) 1 rfl hbs
  rw [or_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hfl : (gprSet σ.regs d (A ||| B)).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A ||| B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 1 A B f).run σ' =
      .ok (A ||| B, logicFlags (A ||| B) f, afMask) σ' := fun σ' => by
    simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_or_spec_8_run]
  -- the model step, in both encodings, reduced to the flag/rip tail
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A ||| B) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (A ||| B) } := by
    cases hsw : (hints k).swap
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes r d (by simp [hsw])
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      have := alu_eg_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 1 (by decide) (dispatch_09 · · _ _) hf
        (by rw [hd]; exact hA) (by rw [hr]; exact hB) hspec
      rw [this, hd]; rfl
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes d r (by simp [hsw])
      simp only [hsw, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      have := alu_ge_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 1 (dispatch_0B · · _ _) hf
        (by rw [hdg]; exact hA) (by rw [hrm]; exact hB) hspec
      rw [this, hdg]; rfl
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A ||| B)).insert .rflags
          (rflagsMergeAF f (logicFlags (A ||| B) f) (undefBit σ))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 3)
        choiceState := undefNext σ } := by
    rw [hpre, run_bind, write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hc 3 (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result _ _) rfl rfl (by simp [hsize, ← hpc]) hC.1

/-! ## `sub r64, r64` -/

theorem instrSim_subRR : InstrSimFor Enc.enc SubRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_alu_rr (h := hints k) (aw := aw) 5 rfl hbs
  rw [sub_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hfl : (gprSet σ.regs d (A - B)).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A - B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 4 A B f).run σ' =
      .ok (A - B, subFlags A B f, 0#32) σ' := fun σ' => by
    simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_sub_spec_8_run]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (subFlags A B f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (A - B) } := by
    cases hsw : (hints k).swap
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes r d (by simp [hsw])
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      have := alu_eg_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 4 (by decide) (dispatch_29 · · _ _) hf
        (by rw [hd]; exact hA) (by rw [hr]; exact hB) hspec
      rw [this, hd]; rfl
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes d r (by simp [hsw])
      simp only [hsw, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      have := alu_ge_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 4 (dispatch_2B · · _ _) hf
        (by rw [hdg]; exact hA) (by rw [hrm]; exact hB) hspec
      rw [this, hdg]; rfl
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A - B)).insert .rflags (subFlags A B f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 3)
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hfl, subFlags_eq, rflagsMerge_updFlags]
    exact write_iptr_run (hc 3 (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [subFlags_eq] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl (cmp_status A B) rfl rfl
    (by simp [hsize, ← hpc]) hC.1

end KrakenRefinement.Sim
