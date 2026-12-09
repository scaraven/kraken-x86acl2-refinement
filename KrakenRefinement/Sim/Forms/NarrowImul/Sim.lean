import KrakenRefinement.Sim.Forms.NarrowImul.Decode

/-!
# Stage S6 (`NarrowImul`): `imul r16, r16` and `imul r16, r16, imm` simulate

* `instrSim_imulRR16`: the encoder's `66 [REX] 0F AF /r` decodes (`decode_66_0f`) to the model's
  `x86_imul_op_en_rm` at operand size 2 (`nimul_rm16_exec_run`), which writes the destination's
  low 16 bits with `rm * reg` (Kraken: `reg * rm`, the same product) and sets CF = OF to the
  overflow bit; PF AF ZF SF are the model's draws, which instantiate Kraken's undefined flags.
* `instrSim_imulRI16`: `66 [REX] 6B /r ib` or `66 [REX] 69 /r iw` (`rri_decode`) to
  `x86_imul_op_en_rmi` (`nimul_rmi16_exec_run`); the model's immediate (the byte sign-extended, or
  the word) is Kraken's `immK` modulo `2^16` (`imm_short`, `imm_full`).
-/

open Kraken (Labels)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.AluImm KrakenRefinement.Model.NarrowMul KrakenRefinement.Model.NarrowImul
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.NarrowImul

variable [SailChoice]

theorem size16 {rex : BitVec 8} (hW : logbitp_bits 3 rex = false) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit false rex false pf false false false).run σ =
      .ok ((2 : Nat) : Int) σ := by
  simp [select_operand_size, in_64bit_mode, hW, hopr]

omit [SailChoice] in
theorem imulAF_66 (n : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit (0xAF : UInt8).toBitVec
        (NopAlign.pf66 0x0F#8 n)) (0xAF : UInt8).toBitVec = true := by
  revert n; decide

omit [SailChoice] in
theorem instrSim_imulRR16 : InstrSimFor Enc.enc ImulRR16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [imulRR16_instrEffect] at hstep
  have hm := hR.mode
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨rx, hrex, hbsq⟩ := enc_imul16_rr hbs
  simp only [rexRR] at hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨hmod, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regCode d).num (Enc.regCode r).num
    (by decide)
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : bs.length = rx.length + 4 := by rw [hbsq]; simp
  obtain ⟨pf, mp, hlck, hadr, hseg, hopr, hfde⟩ := decode_66_0f hm hR.pc.1 hrx
    (by rw [hbsq]; simp) hbytes hcan hmod imulAF_66 (by decide)
  have hcd : NCorr .W16 d (reg_index (_get_modr_m_reg
      (Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num).toBitVec) (rxv rx) 2#2) (rxv rx) := by
    rw [hreg]
    exact ncorr_enc (.inr rfl) d (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hcr : NCorr .W16 r (reg_index (_get_modr_m_r_m
      (Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num).toBitVec) (rxv rx) 0#2) (rxv rx) := by
    rw [hrm]
    exact ncorr_enc (.inr rfl) r (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hwr := hcd.write σ s.data.regs
    ((s.data.regs.get r * s.data.regs.get d).setWidth 64) hlog (hA _)
  obtain ⟨p, a, z, sg, cs, hexec⟩ := nimul_rm16_exec_run bs.length (by omega) hcan hlck hseg hadr
    (size16 hW hopr) hmod (hcr.read σ s.data.regs (hA _)) (hcd.read σ s.data.regs (hA _)) hwr
    (by rw [rflags_gprSet]; exact hf)
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  have hrun := hfde.trans hexec
  rw [hlen, BitVec.mul_comm (s.data.regs.get r), Int.mul_comm (s.data.regs.get r).toInt,
    ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr_flags_rip hR d.base hf _ _ _ _ _ _ cs hrun hQ
    (by simp only; rw [set_narrow (w := .W16) (.inr rfl), setWidth_res (w := .W16) (.inr rfl)])
    rfl rfl rfl rfl (by simp [hpc]) hC.1

omit [SailChoice] in
theorem op6B_facts : OpFacts 0x6B := ⟨by decide, by decide, by decide, by decide, by decide⟩
omit [SailChoice] in
theorem op69_facts : OpFacts 0x69 := ⟨by decide, by decide, by decide, by decide, by decide⟩

omit [SailChoice] in
theorem instrSim_imulRI16 : InstrSimFor Enc.enc ImulRI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, od, d, r, e, hd, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [imulRI16_instrEffect k aw od d r e hd] at hstep
  obtain ⟨y, hyv⟩ : ∃ y, y = immK k 16 e := ⟨_, rfl⟩
  rw [← hyv] at hstep
  have hy : y = BitVec.ofInt 16 (immV inferInstance (Host.addrOf k) bs e) := by
    rw [hyv, immK_eq (w := .W16) (.inr rfl), immV, hlen]
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hf1 : ∀ v, (gprSet σ.regs d.base v).get? .rflags = some f := fun v => by
    rw [rflags_gprSet]; exact hf
  have hlog1 : ∀ v, (gprSet σ.regs d.base v).get? .log_register_writes = some false := fun v => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  -- the common end, for the immediate size `isz` and opcode `op`
  have post : ∀ (op : UInt8) (isz : Nat) (T : List UInt8), OpFacts op →
      (op.toBitVec = 0x69#8 ∨ op.toBitVec = 0x6B#8) → T.length = isz → isz ≤ 2 →
      (if (op.toBitVec == 0x6B#8) = true then (1 : Int) else
        if (((2 : Nat) : Int) == 2) = true then 2 else 4) = (isz : Int) →
      ∀ rx, rexRR d r = some rx →
      bs = [0x66] ++ rx ++ [op, Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num] ++ T →
      ∀ {imm : BitVec 256}, (rme_size .Mode_64bit isz
        (s.pc.toBitVec + BitVec.ofNat 64 (1 + rx.length + 2)) 1 ":X" false
          { mem_ptr? := false }).run σ = .ok imm σ →
      ∀ {z : Int}, (∀ σ', (binary_logext (8 *i (isz : Int))
        (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ') →
      bits_of_int (loghead_int (8 *i ((2 : Nat) : Int)) z) 64 = y.setWidth 64 →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro op isz T hfa hop hT hi2 hisz rx hrex hbsq imm hread z hz hb
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcd, hcr, hl, hL⟩ :=
      rri_decode hm hrip (w := .W16) (.inr rfl) d r hfa hrex hbsq (by omega) hbytes hcan
    simp only [Enc.opsz, List.length_singleton] at hfde hopr hl hL
    have hwr := hcd.write σ s.data.regs ((s.data.regs.get r * y).setWidth 64) hlog (hA _)
    obtain ⟨p, a, zz, sg, cs, hexec⟩ := nimul_rmi16_exec_run (1 + rx.length + 2) isz
      (by omega) (by omega) (fun j hj => hcan j (by omega)) hlck hseg hadr hop
      (size16 hW (by simpa using hopr)) hisz hmod hread hz hb (hcr.read σ s.data.regs (hA _)) hwr
      (hf1 _) (hlog1 _)
    have hrun := hfde.trans hexec
    rw [← hT, ← hl, hlen, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
      ← bool_to_bits_getLsbD zz, ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (zz.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d.base hf _ _ _ _ _ _ cs hrun hQ
      (by simp only; rw [set_narrow (w := .W16) (.inr rfl), setWidth_res (w := .W16) (.inr rfl)])
      rfl rfl rfl rfl (by simp [hpc]) hC.1
  obtain ⟨rx, hrex, (⟨hbsq, hv⟩ | ⟨hbsq, hv⟩)⟩ := enc_imul16_ri hd hbs
  · have hrd := imm_read hm hrip (n := 1) (.inl rfl) hbsq hbytes hcan
    simp only [List.length_append, List.length_cons, List.length_nil] at hrd
    refine post 0x6B 1 _ op6B_facts (.inr rfl) (by simp [Enc.leBytes]) (by omega) rfl rx hrex hbsq
      (by rw [show 1 + rx.length + 2 = 0 + 1 + rx.length + (0 + 1 + 1) by omega]; exact hrd)
      (fun σ' => by rw [show (8 *i ((1 : Nat) : Int)) = ash_left_int ((1 : Nat) : Int) 3 from rfl];
                    exact logext8 _ σ') ?_
    rw [show (8 *i ((2 : Nat) : Int)) = ash_left_int ((2 : Nat) : Int) 3 from rfl, imm_short _ hv,
      hy]
    rfl
  · have hrd := imm_read hm hrip (n := 2) (.inr rfl) hbsq hbytes hcan
    simp only [List.length_append, List.length_cons, List.length_nil] at hrd
    obtain ⟨hz, hb⟩ := imm_full (w := .W16) (.inr rfl) (immV inferInstance (Host.addrOf k) bs e)
    refine post 0x69 2 _ op69_facts (.inl rfl) (by simp [Enc.leBytes]) (by omega) rfl rx hrex hbsq
      (by rw [show 1 + rx.length + 2 = 0 + 1 + rx.length + (0 + 1 + 1) by omega]; exact hrd) hz ?_
    rw [show (8 *i ((2 : Nat) : Int)) = ash_left_int ((2 : Nat) : Int) 3 from rfl, hy]; exact hb

end KrakenRefinement.Sim.NarrowImul
