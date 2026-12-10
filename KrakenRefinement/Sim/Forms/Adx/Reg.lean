import KrakenRefinement.Sim.Forms.Adx.Kraken

/-!
# Stage P5 (round 4): `adcx`/`adox` with a register source, 64 and 32 bits

`66 [REX] 0F 38 F6 /r` (`adcx`) and `F3 [REX] 0F 38 F6 /r` (`adox`) with mod = 11: the
destination in ModRM `reg`, the source register in `rm`, operand size 8 (REX.W) or 4, every
destination and source register (the two may be equal) and every address-size tag (the encoder
emits no `67` for a register operand). The model's decode is `decode_adx`, its handler
`adx64_exec_run`/`adx32_exec_run` (`Model/Forms/Adx/`); the result is `adcRes dst src c` in both
(Kraken adds the source first, `adc_res_comm`), the carry-out the same Boolean (`adx_carry`),
every other flag unchanged in both (`rflagsMerge_cf`, `rflagsMerge_of`), and a 32-bit result
zero-extended in both.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluCarry KrakenRefinement.Model.Adx
open KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.AluCarry KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.BitCount

namespace KrakenRefinement.Sim.Adx

theorem setWidth_32_64_32 (a : BitVec 64) : ((a.setWidth 32).setWidth 64).setWidth 32 =
    a.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

set_option hygiene false in
/-- The register-form proof: `pre` the mandatory prefix (`hpre` which one), `W` REX.W, `w` the
width, `eff` the Kraken effect lemma, `ex` the model handler lemma, `opnd`/`sz` the model's
register-operand read, `ax` `true` for `adcx`, `disp` the dispatch lemma, `mg`/`cin` the flags
and carry-in lemmas, `bin` the `FlagsAgree` bit of the carry-in. -/
local macro "adx_rr" pre:term:max hpre:term:max W:term:max w:term:max eff:ident ex:ident
    opnd:ident sz:num ax:term:max disp:ident mg:ident cin:ident bin:ident : tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := $pre) (W := $W) (opc := [0x0f, 0x38, 0xf6])
    (rc := Enc.regCode (.low d $w)) (r := Reg.low r $w)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.opsz, Enc.rmMod]; rfl) hbs
  change bs = $pre ++ rx ++ [0x0f, 0x38, 0xf6] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)]
    at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨b0, b2, b4, b6, b7, b11⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  have hpl : ($pre ++ rx).length = rx.length + 1 := by simp
  have hL : bs.length = rx.length + 5 := by rw [hbs']; simp
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (($pre ++ rx).length + 3))]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec := by
    rw [hbytes _ (by omega)]; congr 2; simp only [hbs', hpl]; simp
  obtain ⟨pn, hfde⟩ := decode_adx hm hrip $hpre hrx ⟨[_], hbs'⟩ hbytes 0 (by rw [hpl]; omega)
    (fun j hj => hcan j (by omega)) hmb
    (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) bs.length (by rw [hpl]; omega)
  obtain ⟨hs0, ha0, hl0, -, -, -⟩ := pfAll_fields (pre := $pre) (by simp [PreOk]) pn
  have hri := regIdx_bit (k := 2#2) d hRb
  have hbi := regIdx_bit (k := 0#2) r hB
  have hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m
      (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec) (rxv rx) 0#2)) =
      some (s.data.regs.get64 r) := by
    rw [hrm, hbi.1]; exact hR.regs.1 r
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec) (rxv rx) 2#2)) =
      some (s.data.regs.get64 d) := by
    rw [hreg, hri.1]; exact hR.regs.1 d
  have hexec := $ex:ident (sib := 0#8) hm bs.length 0 (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 $ax hW hf hdst
    (fun seg _ => by rw [hmd3]; exact $opnd:ident $sz rfl _ _ _ _ _ _ _ _ _ hsrc)
  have hrun := hfde.trans (($disp:ident hl0 σ).trans hexec)
  simp only [hreg, hri.1, adxFlags, $cin:ident $bin:ident, Nat.add_zero, Bool.false_eq_true,
    ↓reduceIte, $mg:ident, setWidth_32_64_32] at hrun
  simp only [b0, b2, b4, b6, b7, b11] at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ σ.choiceState hrun hstep.1
    (by simp only [adc_res_comm]) rfl (by simp only [adx_carry]) rfl rfl
    (by simp [hlen, ← hpc]) hstep.2.1))

/-- `adcx r64, r64`. -/
def AdcxRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.adcx (.low d .W64) (.reg (.low r .W64)))

/-- `adcx r32, r32`. -/
def AdcxRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.adcx (.low d .W32) (.reg (.low r .W32)))

/-- `adox r64, r64`. -/
def AdoxRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.adox (.low d .W64) (.reg (.low r .W64)))

/-- `adox r32, r32`. -/
def AdoxRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.adox (.low d .W32) (.reg (.low r .W32)))

theorem instrSim_adcxRR64 : InstrSimFor Enc.enc AdcxRR64 := by
  adx_rr [0x66] (Or.inl rfl) true .W64 adcx64_instrEffect adx64_exec_run operand_rm_reg8_run 8
    true dispatch_adcx_run rflagsMerge_cf adxIn_cf b0

theorem instrSim_adcxRR32 : InstrSimFor Enc.enc AdcxRR32 := by
  adx_rr [0x66] (Or.inl rfl) false .W32 adcx32_instrEffect adx32_exec_run operand_rm_reg4_run 4
    true dispatch_adcx_run rflagsMerge_cf adxIn_cf b0

theorem instrSim_adoxRR64 : InstrSimFor Enc.enc AdoxRR64 := by
  adx_rr [0xF3] (Or.inr rfl) true .W64 adox64_instrEffect adx64_exec_run operand_rm_reg8_run 8
    false dispatch_adox_run rflagsMerge_of adxIn_of b11

theorem instrSim_adoxRR32 : InstrSimFor Enc.enc AdoxRR32 := by
  adx_rr [0xF3] (Or.inr rfl) false .W32 adox32_instrEffect adx32_exec_run operand_rm_reg4_run 4
    false dispatch_adox_run rflagsMerge_of adxIn_of b11

end KrakenRefinement.Sim.Adx
