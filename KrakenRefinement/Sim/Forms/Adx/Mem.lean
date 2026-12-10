import KrakenRefinement.Sim.Forms.Adx.Reg

/-!
# Stage P5 (round 4): `adcx`/`adox` with a memory source, 64 and 32 bits, every address-size-64 mode

`66 [REX] 0F 38 F6 /r` and `F3 [REX] 0F 38 F6 /r` with mod ≠ 11, every memory operand the encoder
emits at address size 64 (base, index, scale, displacement, `rip`-relative, absolute), read with
the generic operand lemmas `enc_gshape`/`operand_any` (`Sim/Lib/AddrAny.lean`) as in
`Sim/Forms/AddrAny/BitCount.lean`. The decode is `decode_adx`, the handler
`adx64_exec_run`/`adx32_exec_run` with the memory read `operand_mem_bytes`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluCarry KrakenRefinement.Model.Adx
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.AluCarry KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.BitCount KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Adx

theorem setWidth_32_64_32' (y : BitVec 32) : (y.setWidth 64).setWidth 32 = y := by
  apply BitVec.eq_of_toNat_eq; simp

set_option hygiene false in
/-- The memory-form proof: arguments as `adx_rr` (`Sim/Forms/Adx/Reg.lean`), `ld` Kraken's load
lemma, `rme` the model's read. -/
local macro "adx_rm" pre:term:max hpre:term:max W:term:max w:term:max eff:ident ld:ident
    ex:ident sz:num rme:ident ax:term:max disp:ident mg:ident cin:ident bin:ident : tactic =>
    `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := $pre) (W := $W)
    (opc := [0x0f, 0x38, 0xf6]) (rc := Enc.regCode (.low d $w)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ($pre ++ rx ++ [0x0f, 0x38, 0xf6]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := $ld:ident hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨b0, b2, b4, b6, b7, b11⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : ($pre ++ rx).length = rx.length + 1 := by simp
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 1 + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_adx hm hrip $hpre hrx ⟨t, by simpa using ht⟩
    hbytes sN (by rw [hpl]; omega) (fun j hj => hcan j (by rw [hpl] at hj; omega))
    (by simpa [hpl] using hmbm) (by simpa [hpl] using hsib) M (by rw [hpl]; omega)
  obtain ⟨hs0, ha0, hl0, -, -, -⟩ := pfAll_fields (pre := $pre) (by simp [PreOk]) pn
  have hrd := fun seg (hs : (seg == 4 || seg == 5) = false) =>
    operand_mem_bytes hm $sz seg _ hmod3 (hea M 0#3 (by simp at hM ⊢; omega) rfl) (by decide)
      ($rme:ident hm hrip (fun j hj => hcw j (by omega)) (fun j => (bs1[j]?.getD 0).toBitVec) hmb
        seg hs ..)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) (rmG mA)).toBitVec) (rxv rx) 2#2)) =
      some (s.data.regs.get64 d) := by
    rw [hreg, hri.1]; exact hR.regs.1 d
  have hexec := $ex:ident hm M n hn (by omega) (fun j hj => hcan j (by omega)) hs0 ha0 $ax hW hf
    hdst (hrd := hrd)
  have hrun := hfde.trans (($disp:ident hl0 σ).trans hexec)
  rw [← hl'] at hrun
  simp only [hreg, hri.1, adxFlags, $cin:ident $bin:ident, Nat.add_zero, Bool.false_eq_true,
    ↓reduceIte, $mg:ident, BitVec.setWidth_eq, setWidth_32_64_32'] at hrun
  simp only [b0, b2, b4, b6, b7, b11] at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ σ.choiceState hrun hstep.1
    (by simp only [adc_res_comm]) rfl (by simp only [adx_carry]) rfl rfl
    (by simp [hlen, ← hpc]) hstep.2.1))

/-- `adcx r64, [m]`. -/
def AdcxRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.adcx (.low d .W64) (.mem mA))

/-- `adcx r32, [m]`. -/
def AdcxRM32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.adcx (.low d .W32) (.mem mA))

/-- `adox r64, [m]`. -/
def AdoxRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.adox (.low d .W64) (.mem mA))

/-- `adox r32, [m]`. -/
def AdoxRM32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.adox (.low d .W32) (.mem mA))

theorem instrSim_adcxRM64Any : InstrSimFor Enc.enc AdcxRM64Any := by
  adx_rm [0x66] (Or.inl rfl) true .W64 adcxM64_instrEffect load64_all adx64_exec_run 8
    rme_size8_run true dispatch_adcx_run rflagsMerge_cf adxIn_cf b0

theorem instrSim_adcxRM32Any : InstrSimFor Enc.enc AdcxRM32Any := by
  adx_rm [0x66] (Or.inl rfl) false .W32 adcxM32_instrEffect load32_all adx32_exec_run 4
    rme_size4_run true dispatch_adcx_run rflagsMerge_cf adxIn_cf b0

theorem instrSim_adoxRM64Any : InstrSimFor Enc.enc AdoxRM64Any := by
  adx_rm [0xF3] (Or.inr rfl) true .W64 adoxM64_instrEffect load64_all adx64_exec_run 8
    rme_size8_run false dispatch_adox_run rflagsMerge_of adxIn_of b11

theorem instrSim_adoxRM32Any : InstrSimFor Enc.enc AdoxRM32Any := by
  adx_rm [0xF3] (Or.inr rfl) false .W32 adoxM32_instrEffect load32_all adx32_exec_run 4
    rme_size4_run false dispatch_adox_run rflagsMerge_of adxIn_of b11

end KrakenRefinement.Sim.Adx
