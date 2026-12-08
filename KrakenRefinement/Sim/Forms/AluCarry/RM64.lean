import KrakenRefinement.Sim.Forms.MemAlu.XorRM
import KrakenRefinement.Sim.Forms.AluCarry.Status

/-!
# Batch `AluCarry` (EXTEND-ABC A-1): `adc`/`sbb r64, [b + e]` and `[b + x*s + e]`

`REX.W 13 /r` / `REX.W 1B /r` with a memory source, address size 64, base+disp (`MemShape`) or
base+index (`MemShapeIdx`), as `XorRM64` (`Sim/Forms/MemAlu/XorRM`). Kraken loads 8 bytes, reads
the register and its carry, and writes the register; the model's G-E handler
(`alu_ge_mem_run`) with handler 2 (`adc`) or 6 (`sbb`). No flag is undefined (`carry64_post`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.MemAlu KrakenRefinement.Model.AluCarry
open KrakenRefinement.Sim.MemAlu

namespace KrakenRefinement.Sim.AluCarry

/-- `adc r64, [b + e]`, address size 64. -/
def AdcRM64BD (i : Instr) : Prop :=
  ∃ d b e, i = .regular .W64 .W64 (.adc (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))

/-- `adc r64, [b + x*s + e]`, address size 64. -/
def AdcRM64BI (i : Instr) : Prop :=
  ∃ d b x s e, i = .regular .W64 .W64 (.adc (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)))

/-- `adc r64, m64` (the plan's `adc r64,[mem]`). -/
def AdcRM64 (i : Instr) : Prop := AdcRM64BD i ∨ AdcRM64BI i

/-- `sbb r64, [b + e]`, address size 64. -/
def SbbRM64BD (i : Instr) : Prop :=
  ∃ d b e, i = .regular .W64 .W64 (.sbb (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))

/-- `sbb r64, [b + x*s + e]`, address size 64. -/
def SbbRM64BI (i : Instr) : Prop :=
  ∃ d b x s e, i = .regular .W64 .W64 (.sbb (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)))

/-- `sbb r64, m64` (the plan's `sbb r64,[mem]`). -/
def SbbRM64 (i : Instr) : Prop := SbbRM64BD i ∨ SbbRM64BI i

theorem dispatch_13_sib [SailChoice] (sr tr rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x13#8 1#4) rex 0x13#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 2 .Mode_64bit sr tr (pfOf 0x13#8 1#4) rex
        0x13#8 modrm sib := by
  rw [dispatch_13_raw]; simp [pfOf_lck]

theorem dispatch_1B_sib [SailChoice] (sr tr rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x1B#8 1#4) rex 0x1B#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 6 .Mode_64bit sr tr (pfOf 0x1B#8 1#4) rex
        0x1B#8 modrm sib := by
  rw [dispatch_1B_raw]; simp [pfOf_lck]

/-! ## Kraken side -/

theorem adcRM_instrEffect [Host] (k : Nat) (d : Reg64) (m : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.adc (.reg (.low d .W64)) (.regOrMem (.mem m)))) dat).All
        P ↔
    (dat.load ((@AddrExpr.interp _ ⟨.W64⟩ m dat.regs
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).zeroExtend 64)
      .W64
      (fun v d' => .done ⟨{ d' with
            status := .from_result (v + d'.regs.get (.low d .W64) +
                BitVec.ofNat 64 d'.status.cf.toNat) {
              cf := (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat).unsigned !=
                v.unsigned + (d'.regs.get (.low d .W64)).unsigned + (d'.status.cf.toNat : Int)
              af := ((v + d'.regs.get (.low d .W64) +
                  BitVec.ofNat 64 d'.status.cf.toNat).take 4).unsigned !=
                (v.take 4).unsigned + ((d'.regs.get (.low d .W64)).take 4).unsigned +
                  (d'.status.cf.toNat : Int),
              of := (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat).signed !=
                v.signed + (d'.regs.get (.low d .W64)).signed + (d'.status.cf.toNat : Int) }
            regs := d'.regs.set (.low d .W64)
              (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem sbbRM_instrEffect [Host] (k : Nat) (d : Reg64) (m : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.sbb (.reg (.low d .W64)) (.regOrMem (.mem m)))) dat).All
        P ↔
    (dat.load ((@AddrExpr.interp _ ⟨.W64⟩ m dat.regs
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).zeroExtend 64)
      .W64
      (fun v d' => .done ⟨{ d' with
            status := .from_result (d'.regs.get (.low d .W64) - v -
                BitVec.ofNat 64 d'.status.cf.toNat) {
              cf := (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat).unsigned !=
                (d'.regs.get (.low d .W64)).unsigned - v.unsigned - (d'.status.cf.toNat : Int)
              af := ((d'.regs.get (.low d .W64) - v -
                  BitVec.ofNat 64 d'.status.cf.toNat).take 4).unsigned !=
                ((d'.regs.get (.low d .W64)).take 4).unsigned - (v.take 4).unsigned -
                  (d'.status.cf.toNat : Int),
              of := (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat).signed !=
                (d'.regs.get (.low d .W64)).signed - v.signed - (d'.status.cf.toNat : Int) }
            regs := d'.regs.set (.low d .W64)
              (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

/-- The common tail of the 64-bit `adc`/`sbb` proofs with no undefined flag: from the model step
reduced to `write_user_rflags; write_iptr` with `updFlags` flags on GPR `d` := `v`, the post. -/
theorem carry64_post [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint}
    {s s' : MachineState} {σ : XState} {Q : MachineState → Prop} (hR : R E hints s σ)
    {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (d : Reg64) (v : BitVec 64) {pc : BitVec 64}
    (hc : Canonical pc) (c p a z sf o : Bool)
    (hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (updFlags f (bool_to_bits c) (bool_to_bits p) (bool_to_bits a)
            (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o)) 0#32
          write_iptr .Mode_64bit (pc.setWidth 48)).run
        { σ with regs := gprSet σ.regs d v })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs.set64 d v)
    (hz : s'.data.zmms = s.data.zmms) (hs : s'.data.status = ⟨c, p, a, z, sf, o⟩)
    (hdf : s'.data.df = s.data.df) (hdmem : s'.data.dmem = s.data.dmem)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hfl : (gprSet σ.regs d v).get? .rflags = some f := by
    rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d v).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d v).insert .rflags
          (updFlags f (bool_to_bits c) (bool_to_bits p) (bool_to_bits a)
            (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o))).insert .rip pc
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hfl, rflagsMerge_updFlags]
    exact write_iptr_run hc (by rw [get?_insert_ne (by decide)]; exact hlog1)
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ hregs hz hs hdf hdmem hpc hcan

/-! ## The obligations -/
theorem instrSim_adcRM64BD : InstrSimFor Enc.enc AdcRM64BD := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_memShape (o := 0x13) rfl hbs
  rw [adcRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  change Mem.loadBytes _ (krAddr _ b e _) 8 = some bs8 at hl8
  rw [krAddr_eq, ← hlen] at hl8
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShape_prefix hshape)
  obtain ⟨hr1, hr2⟩ := rex_bounds d b
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperand hm hrip hshape hbytes hcan (hR.regs.1 b)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec) (rexRB d b).toBitVec 2#2)) = some A := by
    rw [modrm_reg md hmd d b]; exact hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 2 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (adcRes A B (cfIn f), adcFlags A B (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [hv]; exact gpr_adc_spec_8_run' A B f σ'
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x13#8 := hb1
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (adcFlags A B (cfIn f) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (adcRes A B (cfIn f)) } := by
    rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
    · obtain ⟨hrm4, -, -⟩ := modrm_rm md hmd d b h4
      have hns : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false =
          false := by simp [x86_decode_sib_p, hrm4]
      have hdec := fde_rex_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns
      have := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
        hmod3 (by decide) 2 (dispatch_13_sib · · _ _ _) hea (fun j hj => hcw j hj) _
        (fun j hj => hmb j hj) hf hdst hspec
      rw [← hl, modrm_reg md hmd d b] at this
      exact this
    · obtain ⟨hrm, -, -, -, -⟩ := modrm_sib md hmd d b h4
      have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false =
          true := by
        have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec == 3#2) =
            false := by simpa using hmod3
        simp [x86_decode_sib_p, hrm, this]
      have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
        hmod3 (by decide) 2 (dispatch_13_sib · · _ _ _) hea (fun j hj => hcw j hj) _
        (fun j hj => hmb j hj) hf hdst hspec
      rw [← hl, modrm_reg md hmd d b] at this
      exact this
  rw [adcFlags, cfIn_eq h0] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  exact carry64_post hR hf d _ (hcan _ (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    (by rw [adc_res_comm]; rfl) rfl (adc_status64 A B _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for
  `adc r64, [base + index * scale]` (`AdcRM64BI`). -/
theorem instrSim_adcRM64BI : InstrSimFor Enc.enc AdcRM64BI := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, x, sc, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, -, hshape⟩ := enc_memShapeIdx (o := 0x13) rfl hbs
  rw [adcRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  change Mem.loadBytes _ (krAddrIdx _ b x sc e _) 8 = some bs8 at hl8
  rw [krAddrIdx_eq, ← hlen] at hl8
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShapeIdx_prefix hshape)
  obtain ⟨hr1, hr2⟩ : 0x48 ≤ (rexRXB d x b).toBitVec.toNat ∧
      (rexRXB d x b).toBitVec.toNat ≤ 0x4F := rexB_bounds _ _ _
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, n, hmd, hn, hl, hb2, hb3, hmod3, hea⟩ :=
    memOperandIdx hm hrip hshape hx hbytes hcan (hR.regs.1 b) (hR.regs.1 x)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  obtain ⟨-, hreg, hrm⟩ := modrm4_fields md (Enc.regNum d)
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) 4).toBitVec) (rexRXB d x b).toBitVec 2#2)) = some A := by
    rw [hreg, regIdx_r]; exact hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 2 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (adcRes A B (cfIn f), adcFlags A B (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [hv]; exact gpr_adc_spec_8_run' A B f σ'
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x13#8 := hb1
  have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) 4).toBitVec false = true := by
    have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) 4).toBitVec == 3#2) = false := by
      simpa using hmod3
    simp [x86_decode_sib_p, hrm, this]
  have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
    hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have hpre := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
    hmod3 (by decide) 2 (dispatch_13_sib · · _ _ _) hea (fun j hj => hcw j hj) _
    (fun j hj => hmb j hj) hf hdst hspec
  rw [← hl, hreg, regIdx_r] at hpre
  rw [adcFlags, cfIn_eq h0] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  exact carry64_post hR hf d _ (hcan _ (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    (by rw [adc_res_comm]; rfl) rfl (adc_status64 A B _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for
  `adc r64, m64`, both memory shapes (`AdcRM64`). -/
theorem instrSim_adcRM64 : InstrSimFor Enc.enc AdcRM64 :=
  instrSim_or instrSim_adcRM64BD instrSim_adcRM64BI

/-- One-step simulation (`InstrSimFor Enc.enc`) for `sbb r64, [base + disp]` (`SbbRM64BD`). -/
theorem instrSim_sbbRM64BD : InstrSimFor Enc.enc SbbRM64BD := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_memShape (o := 0x1B) rfl hbs
  rw [sbbRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  change Mem.loadBytes _ (krAddr _ b e _) 8 = some bs8 at hl8
  rw [krAddr_eq, ← hlen] at hl8
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShape_prefix hshape)
  obtain ⟨hr1, hr2⟩ := rex_bounds d b
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperand hm hrip hshape hbytes hcan (hR.regs.1 b)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec) (rexRB d b).toBitVec 2#2)) = some A := by
    rw [modrm_reg md hmd d b]; exact hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 6 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (sbbRes A B (cfIn f), sbbFlags A B (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [hv]; exact gpr_sbb_spec_8_run' A B f σ'
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x1B#8 := hb1
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (sbbFlags A B (cfIn f) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (sbbRes A B (cfIn f)) } := by
    rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
    · obtain ⟨hrm4, -, -⟩ := modrm_rm md hmd d b h4
      have hns : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false =
          false := by simp [x86_decode_sib_p, hrm4]
      have hdec := fde_rex_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns
      have := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
        hmod3 (by decide) 6 (dispatch_1B_sib · · _ _ _) hea (fun j hj => hcw j hj) _
        (fun j hj => hmb j hj) hf hdst hspec
      rw [← hl, modrm_reg md hmd d b] at this
      exact this
    · obtain ⟨hrm, -, -, -, -⟩ := modrm_sib md hmd d b h4
      have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false =
          true := by
        have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec == 3#2) =
            false := by simpa using hmod3
        simp [x86_decode_sib_p, hrm, this]
      have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
        hmod3 (by decide) 6 (dispatch_1B_sib · · _ _ _) hea (fun j hj => hcw j hj) _
        (fun j hj => hmb j hj) hf hdst hspec
      rw [← hl, modrm_reg md hmd d b] at this
      exact this
  rw [sbbFlags, cfIn_eq h0] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  exact carry64_post hR hf d _ (hcan _ (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ rfl rfl
    (sbb_status64 A B _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for
  `sbb r64, [base + index * scale]` (`SbbRM64BI`). -/
theorem instrSim_sbbRM64BI : InstrSimFor Enc.enc SbbRM64BI := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, x, sc, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, -, hshape⟩ := enc_memShapeIdx (o := 0x1B) rfl hbs
  rw [sbbRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  change Mem.loadBytes _ (krAddrIdx _ b x sc e _) 8 = some bs8 at hl8
  rw [krAddrIdx_eq, ← hlen] at hl8
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShapeIdx_prefix hshape)
  obtain ⟨hr1, hr2⟩ : 0x48 ≤ (rexRXB d x b).toBitVec.toNat ∧
      (rexRXB d x b).toBitVec.toNat ≤ 0x4F := rexB_bounds _ _ _
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, n, hmd, hn, hl, hb2, hb3, hmod3, hea⟩ :=
    memOperandIdx hm hrip hshape hx hbytes hcan (hR.regs.1 b) (hR.regs.1 x)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  obtain ⟨-, hreg, hrm⟩ := modrm4_fields md (Enc.regNum d)
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) 4).toBitVec) (rexRXB d x b).toBitVec 2#2)) = some A := by
    rw [hreg, regIdx_r]; exact hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 6 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (sbbRes A B (cfIn f), sbbFlags A B (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [hv]; exact gpr_sbb_spec_8_run' A B f σ'
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x1B#8 := hb1
  have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) 4).toBitVec false = true := by
    have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) 4).toBitVec == 3#2) = false := by
      simpa using hmod3
    simp [x86_decode_sib_p, hrm, this]
  have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
    hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have hpre := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
    hmod3 (by decide) 6 (dispatch_1B_sib · · _ _ _) hea (fun j hj => hcw j hj) _
    (fun j hj => hmb j hj) hf hdst hspec
  rw [← hl, hreg, regIdx_r] at hpre
  rw [sbbFlags, cfIn_eq h0] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  exact carry64_post hR hf d _ (hcan _ (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ rfl rfl
    (sbb_status64 A B _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for
  `sbb r64, m64`, both memory shapes (`SbbRM64`). -/
theorem instrSim_sbbRM64 : InstrSimFor Enc.enc SbbRM64 :=
  instrSim_or instrSim_sbbRM64BD instrSim_sbbRM64BI

end KrakenRefinement.Sim.AluCarry
