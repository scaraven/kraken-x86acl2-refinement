import KrakenRefinement.Sim.Forms.NarrowImul.Decode
import KrakenRefinement.Sim.Forms.NarrowMem.Movzx
import KrakenRefinement.Model.Forms.NarrowMovx.Exec

/-!
# Stage T3 (`NarrowMovx`): `movzx r64, r8`, `movzx r64, r16`, `movzx r16, r8`, `movsx r16, r8`

* `Movzx8R64`, `Movzx16R64`: `REX.W 0F B6 /r`, `REX.W 0F B7 /r` with a register source (the low
  byte or word of any register; `ah`..`bh` cannot be encoded with REX.W). Kraken writes the source
  zero-extended to 64 bits; the model's `x86_movzx` at operand size 8 (`movzx64_exec_run`, S5)
  writes the same.
* `Movzx8R16`, `Movsx8R16`: `66 [REX] 0F B6 /r`, `66 [REX] 0F BE /r`, destination any 16-bit
  register, source any 8-bit register (`ah`..`bh` included). Kraken replaces the low word of the
  destination with the byte zero- or sign-extended to 16 bits; the model's handlers at operand
  size 2 (`movzx16_exec_run`, `movsx16_exec_run`) write the same word through `write_rgfi_size 2`,
  which keeps bits 16..63 (`NCorr.write`, `set_narrow`).
No flag is read or written. Every address-size tag is admitted (a register operand has no
address).
-/

open Kraken (Labels)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.MemSrc KrakenRefinement.Model.ExtMisc KrakenRefinement.Model.NarrowMovx
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.NarrowImul

namespace KrakenRefinement.Sim.NarrowMovx

/-! ## The forms -/

/-- `movzx r64, r8` (a low byte). -/
def Movzx8R64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.movzx (.reg (.low d .W64)) (.reg (.low r .W8) : RegOrMem .W8))

/-- `movzx r64, r16`. -/
def Movzx16R64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.movzx (.reg (.low d .W64)) (.reg (.low r .W16) : RegOrMem .W16))

/-- `movzx r16, r8` (any byte register). -/
def Movzx8R16 (i : Instr) : Prop :=
  ∃ (aw : Width) (d : Reg .W16) (r : Reg .W8), i = .regular aw .W16 (.movzx (.reg d) (.reg r))

/-- `movsx r16, r8` (any byte register). -/
def Movsx8R16 (i : Instr) : Prop :=
  ∃ (aw : Width) (d : Reg .W16) (r : Reg .W8), i = .regular aw .W16 (.movsx (.reg d) (.reg r))

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (dat : MachineData) (P : MachineState → Prop)

theorem movzx8R64_instrEffect (d r : Reg64) :
    (instrEffect k (.regular aw .W64 (.movzx (.reg (.low d .W64))
        (.reg (.low r .W8) : RegOrMem .W8))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (((dat.regs.get64 r).setWidth 8).zeroExtend 64) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← AluImm.get_low8]; exact Iff.rfl

theorem movzx16R64_instrEffect (d r : Reg64) :
    (instrEffect k (.regular aw .W64 (.movzx (.reg (.low d .W64))
        (.reg (.low r .W16) : RegOrMem .W16))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (((dat.regs.get64 r).setWidth 16).zeroExtend 64) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← NarrowMem.get_low16]; exact Iff.rfl

theorem movzx8R16_instrEffect (d : Reg .W16) (r : Reg .W8) :
    (instrEffect k (.regular aw .W16 (.movzx (.reg d) (.reg r))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set d ((dat.regs.get r).zeroExtend 16) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem movsx8R16_instrEffect (d : Reg .W16) (r : Reg .W8) :
    (instrEffect k (.regular aw .W16 (.movsx (.reg d) (.reg r))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set d ((dat.regs.get r).signExtend 16) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-! ## Values -/

theorem zx_reg64 {m : Nat} (hm : m = 8 ∨ m = 16) (x : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((x.setWidth m).setWidth 64) 512) 64 =
      (x.setWidth m).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rcases hm with rfl | rfl <;> simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend] <;> omega

theorem zx_reg16 (x : BitVec 8) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (x.setWidth 64) 512) 64).setWidth 16 =
      x.zeroExtend 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

theorem sx_reg16 (x : BitVec 8) :
    (((Sail.BitVec.truncate (Sail.BitVec.zeroExtend (x.setWidth 64) 512) 8).signExtend 16).setWidth
      64).setWidth 16 = x.signExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]

/-! ## Simulations -/

/-- The REX byte (or none) for registers `rg` (ModRM `reg`) and `rm` (ModRM `rm`) of any widths,
no REX.W. -/
abbrev rexMx {w w' : Width} (rg : Reg w) (rm : Reg w') : Option (List UInt8) :=
  Enc.rex false (decide (8 ≤ (Enc.regCode rg).num)) false (decide (8 ≤ (Enc.regCode rm).num))
    ((Enc.regCode rg).needRex || (Enc.regCode rm).needRex)
    ((Enc.regCode rg).noRex || (Enc.regCode rm).noRex)

theorem instrSim_movzx8R64 : InstrSimFor Enc.enc Movzx8R64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (rc := Enc.regCode (.low d .W64)) (r := Reg.low r .W8)
    (pre := []) (W := true) (opc := [0x0f, 0xb6]) (by simp [Enc.encodeAt, Enc.operationForms,
      Enc.movxOp, Enc.opsz, Enc.rmMod]) hbs
  change bs = [] ++ rx ++ [0x0f, 0xb6] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movzx8R64_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M + 0 := by rw [hbs']; simp; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), 0xb6]).length)]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec := by
    have := hbytes (rx.length + 2) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨_, hbs'⟩ hbytes 0 (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hri := regIdx_bit (k := 0#2) r hB
  have hrun := movzx64_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) hW 0xB6#8 1 rfl
    (fun seg _ => operand_reg_run 1 seg true false _ (by rw [hmd3]) (by
      rw [show ((1 : Nat) : Int) = 1 from rfl, hrm,
        rgfi_size1_low_run _ _ _ (by rw [hri.2]; exact low8_okB r hB hnd), hri.1, hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, zx_reg64 (.inl rfl)] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx16R64 : InstrSimFor Enc.enc Movzx16R64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (rc := Enc.regCode (.low d .W64)) (r := Reg.low r .W16)
    (pre := []) (W := true) (opc := [0x0f, 0xb7]) (by simp [Enc.encodeAt, Enc.operationForms,
      Enc.movxOp, Enc.opsz, Enc.rmMod]) hbs
  change bs = [] ++ rx ++ [0x0f, 0xb7] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movzx16R64_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M + 0 := by rw [hbs']; simp; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), 0xb7]).length)]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec := by
    have := hbytes (rx.length + 2) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨_, hbs'⟩ hbytes 0 (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hri := regIdx_bit (k := 0#2) r hB
  have hrun := movzx64_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) hW 0xB7#8 2 rfl
    (fun seg _ => operand_reg_run 2 seg true false _ (by rw [hmd3]) (by
      rw [show ((2 : Nat) : Int) = 2 from rfl, hrm, rgfi_size2_run, hri.1, hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, zx_reg64 (.inr rfl)] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem dispatch_B6_run [SailChoice] {pm sr tr pf mp rex modrm sib}
    (hlck : _get_prefixes_lck pf = 0) (σ : XState) :
    (two_byte_opcode_execute pm sr tr pf mp rex (0xb6 : UInt8).toBitVec modrm sib).run σ =
      (x86_movzx pm sr tr pf rex 0xB6#8 modrm sib).run σ := by
  rw [show (0xb6 : UInt8).toBitVec = 0xB6#8 from rfl, dispatch_B6, hlck]; simp

theorem dispatch_BE_run [SailChoice] {pm sr tr pf mp rex modrm sib}
    (hlck : _get_prefixes_lck pf = 0) (σ : XState) :
    (two_byte_opcode_execute pm sr tr pf mp rex (0xbe : UInt8).toBitVec modrm sib).run σ =
      (x86_movsx pm sr tr pf rex 0xBE#8 modrm sib).run σ := by
  rw [show (0xbe : UInt8).toBitVec = 0xBE#8 from rfl, dispatch_BE, hlck]; simp

/-- The decode of `66 [REX] 0F op ModRM(3, d, r)` with `d` a 16-bit and `r` an 8-bit register:
the model reaches `two_byte_opcode_execute` at operand size 2, and its register numbers name `d`
(ModRM `reg`) and `r` (ModRM `rm`). -/
theorem movx16_decode [SailChoice] {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (d : Reg .W16) (r : Reg .W8) {op : UInt8}
    (hmp : ∀ n, two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
        (NopAlign.pf66 0x0F#8 n)) op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false)
    {rx bs : List UInt8} (hrex : rexMx d r = some rx)
    (hbs : bs = [0x66] ++ rx ++ [0x0f, op] ++ [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num])
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ (pf : BitVec 52) (mp : BitVec 8), _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧
      _get_prefixes_seg pf = 0 ∧ _get_prefixes_opr pf = 0x66#8 ∧
      logbitp_bits 3 (rxv rx) = false ∧
      _get_modr_m_mod (Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num).toBitVec = 3#2 ∧
      NCorr .W16 d (reg_index (_get_modr_m_reg
        (Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num).toBitVec) (rxv rx) 2#2) (rxv rx) ∧
      NCorr .W8 r (reg_index (_get_modr_m_r_m
        (Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num).toBitVec) (rxv rx) 0#2) (rxv rx) ∧
      bs.length ≤ 15 ∧
      (x86_fetch_decode_execute ()).run σ =
        (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf mp (rxv rx) op.toBitVec
          (Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num).toBitVec 0#8).run σ := by
  simp only [rexMx] at hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨hmod, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regCode d).num (Enc.regCode r).num
    (by decide)
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  obtain ⟨pf, mp, hlck, hadr, hseg, hopr, hfde⟩ := decode_66_0f hm hrip hrx
    (by rw [hbs]; simp) hbytes hcan hmod hmp hcr
  refine ⟨pf, mp, hlck, hadr, hseg, hopr, hW, hmod, ?_, ?_, by rw [hbs]; simp; omega, hfde⟩
  · rw [hreg]
    exact ncorr_enc (.inr rfl) d (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  · rw [hrm]
    exact ncorr_enc (.inl rfl) r (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))

theorem instrSim_movzx8R16 : InstrSimFor Enc.enc Movzx8R16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbsq⟩ := enc_rr (rc := Enc.regCode d) (r := r) (pre := [0x66]) (W := false)
    (opc := [0x0f, 0xb6]) (by simp [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz,
      Enc.rmMod]) hbs
  rw [movzx8R16_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, mp, hlck, hadr, hseg, hopr, hW, hmod, hcd, hcr, hL, hfde⟩ :=
    movx16_decode hm hR.pc.1 d r (op := 0xb6) (fun n => by revert n; decide) (by decide) hrex hbsq
      hbytes hcan
  have hwr := hcd.write σ s.data.regs (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
    ((s.data.regs.get r).setWidth 64) 512) 64) hlog (hA _)
  have hrun := movzx16_exec_run (sib := 0#8) hm bs.length 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) hadr hseg hopr hW
    (fun seg _ => operand_reg_run 1 seg true false _ hmod (hcr.read σ s.data.regs (hA _))) hwr
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  have hrun' := hfde.trans ((dispatch_B6_run hlck σ).trans hrun)
  exact sim_gpr_rip hR d.base hrun' hQ
    (by simp only; rw [zx_reg16, set_narrow (w := .W16) (.inr rfl)])
    rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movsx8R16 : InstrSimFor Enc.enc Movsx8R16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbsq⟩ := enc_rr (rc := Enc.regCode d) (r := r) (pre := [0x66]) (W := false)
    (opc := [0x0f, 0xbe]) (by simp [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz,
      Enc.rmMod]) hbs
  rw [movsx8R16_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨pf, mp, hlck, hadr, hseg, hopr, hW, hmod, hcd, hcr, hL, hfde⟩ :=
    movx16_decode hm hR.pc.1 d r (op := 0xbe) (fun n => by revert n; decide) (by decide) hrex hbsq
      hbytes hcan
  have hwr := hcd.write σ s.data.regs (((Sail.BitVec.truncate (Sail.BitVec.zeroExtend
    ((s.data.regs.get r).setWidth 64) 512) 8).signExtend 16).setWidth 64) hlog (hA _)
  have hrun := movsx16_exec_run (sib := 0#8) hm bs.length 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) hadr hseg hopr hW
    (fun seg _ => operand_reg_run 1 seg true false _ hmod (hcr.read σ s.data.regs (hA _))) hwr
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  have hrun' := hfde.trans ((dispatch_BE_run hlck σ).trans hrun)
  exact sim_gpr_rip hR d.base hrun' hQ
    (by simp only; rw [sx_reg16, set_narrow (w := .W16) (.inr rfl)])
    rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.NarrowMovx
