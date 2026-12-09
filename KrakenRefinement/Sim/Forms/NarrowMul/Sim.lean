import KrakenRefinement.Sim.Forms.NarrowMul.Kraken

/-!
# Stage S6 (`NarrowMul`): `mul`/`imul r` (one operand) at widths 8 and 16

`instrSim_nmul8 o`, `instrSim_nmul16 o`: the simulation of `NarrowMul o w`, for every register
of width 8 (including `ah ch dh bh`) or 16 as the source.
* The encoder emits `[66] [REX] F6|F7 /4|/5` (`enc_mop`), E8's `unaryOp` shape; E8's `ur_decode`
  decodes it.
* The model's handler (`nmul8_exec_run` …) reads `al`/`ax` (index 0) and the source, writes
  `ax` (width 8) or `ax` then `dx` (width 16) through `write_rgfi_size`, which `NCorr` turns
  into Kraken's narrow register writes, and draws PF AF ZF SF; the simulated Kraken outcome
  takes the model's four bits.
-/

open Kraken (Labels)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NarrowMul
open KrakenRefinement.Model.Unary2 KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.Unary2

namespace KrakenRefinement.Sim.NarrowMul

theorem enc_mop {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : MOp) {w : Width}
    (hw : Narrow w) {aw : Width} {d : Reg w} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (o.mk (.reg d))) = some bs) :
    ∃ rx, Enc.rex false (decide (8 ≤ (Enc.digit o.digit).num)) false
        (decide (8 ≤ (Enc.regCode d).num))
        ((Enc.digit o.digit).needRex || (Enc.regCode d).needRex)
        ((Enc.digit o.digit).noRex || (Enc.regCode d).noRex) = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [uOpc .neg w] ++
        [Enc.modrm 3 (Enc.digit o.digit).num (Enc.regCode d).num] := by
  refine enc_rr ?_ he
  rcases hw with rfl | rfl <;> cases o <;>
    simp [Enc.encodeAt, Enc.operationForms, MOp.mk, Enc.unaryOp, Enc.opsz, Enc.rmMod, uOpc,
      MOp.digit]

theorem bits_wsz16 : bits_of_int ((wsz .W16 : Nat) : Int) 4 = 0x2#4 := by decide

variable [SailChoice]

theorem mul_size {w : Width} (hw : Narrow w) {rex : BitVec 8} (hW : logbitp_bits 3 rex = false)
    {pf : BitVec 52} (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8)
    (σ : XState) :
    (select_operand_size .Mode_64bit ((uOpc .neg w).toBitVec == 0xF6#8) rex
      false pf false false false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  have := select_size_u hw (uOpc_facts .neg hw).2.1 hW hopr σ
  rwa [show ((uOpc .neg w).toBitVec == 0xF6#8) = (0x00#8 == (0x01#8 &&& (uOpc .neg w).toBitVec))
    by rcases hw with rfl | rfl <;> decide]

theorem disp_mul {pf : BitVec 52} {rex op modrm : BitVec 8} (hop : op = 0xF6#8 ∨ op = 0xF7#8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = 4#3) (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_mul .Mode_64bit sr tr pf rex op modrm 0#8 := by
  rcases hop with rfl | rfl
  · rw [dispatch_F6_raw]; exact grp3_mul _ _ _ _ _ _ _ _ hlck hreg
  · rw [dispatch_F7_raw]; exact grp3_mul _ _ _ _ _ _ _ _ hlck hreg

theorem disp_imul {pf : BitVec 52} {rex op modrm : BitVec 8} (hop : op = 0xF6#8 ∨ op = 0xF7#8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = 5#3) (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_imul_op_en_m .Mode_64bit sr tr pf rex op modrm 0#8 := by
  rcases hop with rfl | rfl
  · rw [dispatch_F6_raw]; exact grp3_imul1 _ _ _ _ _ _ _ _ hlck hreg
  · rw [dispatch_F7_raw]; exact grp3_imul1 _ _ _ _ _ _ _ _ hlck hreg

omit [SailChoice] in
theorem instrSim_nmul8 (o : MOp) : InstrSimFor Enc.enc (NarrowMul o .W8) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hm := hR.mode
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  have hw8 : Narrow .W8 := .inl rfl
  obtain ⟨rx, hrex, hbsq⟩ := enc_mop o hw8 hbs
  obtain ⟨hfa, -, -, hnn⟩ := uOpc_facts .neg hw8
  have hop := hnn (.inr rfl)
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hreg, hce, hL⟩ :=
    ur_decode hm hR.pc.1 hw8 o.digit d hfa hrex hbsq hbytes hcan
  have hsz := mul_size hw8 hW hopr
  have hrd := hce.read σ s.data.regs (hA _)
  have hax := (ncorr_low8 .rax (idx := 0x0#4) (rex := rxv rx) rfl (.inr (by decide))).read σ
    s.data.regs (hA _)
  have hc16 := ncorr_16 .rax (idx := 0x0#4) (rex := rxv rx) rfl
  cases o
  · rw [mul8_instrEffect, krNMulRes8, krNMulCf8] at hstep
    have hwr := hc16.write σ s.data.regs
      ((BitVec.ofNat 16 ((s.data.regs.get (.low .rax .W8)).toNat *
        (s.data.regs.get d).toNat)).setWidth 64) hlog (hA _)
    rw [bits_wsz16] at hwr
    obtain ⟨p, a, z, sg, cs, hexec⟩ := nmul8_exec_run bs.length hL hcan hseg hadr hsz hmod
      (disp_mul hop hlck hreg) hax hrd hwr (by rw [rflags_gprSet]; exact hf)
      (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
    have hrun := hfde.trans hexec
    rw [hlen, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR .rax hf _ _ _ _ _ _ cs hrun hQ
      (set_narrow (w := .W16) (.inr rfl) s.data.regs (.low .rax .W16) _) rfl
      rfl rfl rfl (by simp [hpc]) hC.1
  · rw [imul8_instrEffect, krNImulRes8, krNImulCf8] at hstep
    have hwr := hc16.write σ s.data.regs
      ((BitVec.ofInt 16 ((s.data.regs.get (.low .rax .W8)).toInt *
        (s.data.regs.get d).toInt)).setWidth 64) hlog (hA _)
    rw [bits_wsz16] at hwr
    obtain ⟨p, a, z, sg, cs, hexec⟩ := nimul8_exec_run bs.length hL hcan hseg hadr hsz hmod
      (disp_imul hop hlck hreg) hax hrd hwr (by rw [rflags_gprSet]; exact hf)
      (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
    have hrun := hfde.trans hexec
    rw [hlen, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR .rax hf _ _ _ _ _ _ cs hrun hQ
      (set_narrow (w := .W16) (.inr rfl) s.data.regs (.low .rax .W16) _) rfl
      rfl rfl rfl (by simp [hpc]) hC.1

omit [SailChoice] in
/-- Kraken's two 16-bit writes (`ax`, then `dx`) as two 64-bit writes. -/
theorem set2_narrow (m : Reg64s) (u v : BitVec 16) :
    (m.set (.low .rax .W16) u).set (.low .rdx .W16) v =
      (m.set64 .rax (nmerge m (.low .rax .W16) u)).set64 .rdx (nmerge m (.low .rdx .W16) v) := by
  rw [set_narrow (w := .W16) (.inr rfl) m (.low .rax .W16) u,
    set_narrow (w := .W16) (.inr rfl) _ (.low .rdx .W16) v]
  simp only [Reg.base, nmerge_low16, get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide)]

omit [SailChoice] in
theorem instrSim_nmul16 (o : MOp) : InstrSimFor Enc.enc (NarrowMul o .W16) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hm := hR.mode
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hw16 : Narrow .W16 := .inr rfl
  obtain ⟨rx, hrex, hbsq⟩ := enc_mop o hw16 hbs
  obtain ⟨hfa, -, -, hnn⟩ := uOpc_facts .neg hw16
  have hop := hnn (.inr rfl)
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hreg, hce, hL⟩ :=
    ur_decode hm hR.pc.1 hw16 o.digit d hfa hrex hbsq hbytes hcan
  have hsz := mul_size hw16 hW hopr
  have hrd := hce.read σ s.data.regs (hA _)
  have hca := ncorr_16 .rax (idx := 0x0#4) (rex := rxv rx) rfl
  have hcd := ncorr_16 .rdx (idx := 0x2#4) (rex := rxv rx) rfl
  have hax := hca.read σ s.data.regs (hA _)
  have hlog1 : ∀ v, (gprSet σ.regs .rax v).get? .log_register_writes = some false := fun v => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  have hold1 : ∀ v, gprGet? (gprSet σ.regs .rax v) .rdx = some (s.data.regs.get64 .rdx) :=
    fun v => by rw [gprGet?_gprSet_ne _ _ (by decide)]; exact hA _
  have hf2 : ∀ v1 v2, (gprSet (gprSet σ.regs .rax v1) .rdx v2).get? .rflags = some f :=
    fun v1 v2 => by rw [rflags_gprSet, rflags_gprSet]; exact hf
  have hlog2 : ∀ v1 v2, (gprSet (gprSet σ.regs .rax v1) .rdx v2).get? .log_register_writes =
      some false := fun v1 v2 => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog1 _
  cases o
  · rw [mul16_instrEffect, krNMulCf16] at hstep
    have hwr1 := hca.write σ s.data.regs
      ((s.data.regs.get (.low .rax .W16) * s.data.regs.get d).setWidth 64) hlog (hA _)
    have hwr2 := hcd.write { σ with regs := gprSet σ.regs .rax (nmerge s.data.regs (.low .rax .W16)
        (((s.data.regs.get (.low .rax .W16) * s.data.regs.get d).setWidth 64).setWidth 16)) }
      s.data.regs ((BitVec.ofNat 16 ((s.data.regs.get (.low .rax .W16)).toNat *
        (s.data.regs.get d).toNat / 2 ^ 16)).setWidth 64) (hlog1 _) (hold1 _)
    obtain ⟨p, a, z, sg, cs, hexec⟩ := nmul16_exec_run bs.length hL hcan hseg hadr hsz hmod
      (disp_mul hop hlck hreg) hax hrd hwr1 hwr2 (hf2 _ _) (hlog2 _ _)
    have hrun := hfde.trans hexec
    rw [hlen, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ
      (by rw [set2_narrow, ← krNMulLo16, ← krNMulHi16]) rfl rfl rfl rfl (by simp [hpc]) hC.1
  · rw [imul16_instrEffect, krNImulCf16] at hstep
    have hwr1 := hca.write σ s.data.regs
      ((s.data.regs.get (.low .rax .W16) * s.data.regs.get d).setWidth 64) hlog (hA _)
    have hwr2 := hcd.write { σ with regs := gprSet σ.regs .rax (nmerge s.data.regs (.low .rax .W16)
        (((s.data.regs.get (.low .rax .W16) * s.data.regs.get d).setWidth 64).setWidth 16)) }
      s.data.regs ((imulHi16 (s.data.regs.get (.low .rax .W16)) (s.data.regs.get d)).setWidth 64)
      (hlog1 _) (hold1 _)
    obtain ⟨p, a, z, sg, cs, hexec⟩ := nimul16_exec_run bs.length hL hcan hseg hadr hsz hmod
      (disp_imul hop hlck hreg) hax hrd hwr1 hwr2 (hf2 _ _) (hlog2 _ _)
    have hrun := hfde.trans hexec
    rw [hlen, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ
      (by rw [set2_narrow, ← krNImulLo16, ← krNImulHi16]) rfl rfl rfl rfl (by simp [hpc]) hC.1

end KrakenRefinement.Sim.NarrowMul
