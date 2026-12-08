import KrakenRefinement.Sim.Forms.NarrowMem.Movzx
import KrakenRefinement.Sim.Lib.MovLoad32
import KrakenRefinement.Model.Forms.ExtMisc.Movsx

/-!
# E4 `ExtMisc`: `movsx` and `movsxd` (EXTEND-ABC §1.1, A-6)

`0F BE /r` and `0F BF /r` at operand size 4 (no REX.W) and 8 (REX.W), and `REX.W 63 /r`
(`movsxd`): register sources (the low byte, word or dword of any register; `ah`..`bh` are not
admitted) and memory sources `[b + e]` or `[b + x*s + e]` (address size 64) for every
destination, base, index, displacement and hint. Kraken and the model both write the source
sign-extended to the operand size, and a 32-bit result zero-extended to 64 bits.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.ExtMisc

/-- `movsx r32, r8` (low-byte source). -/
def Movsx8R32 (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W32 (.movsx (.reg (.low d .W32)) (.reg (.low r .W8) : RegOrMem .W8))

/-- `movsx r32, r16`. -/
def Movsx16R32 (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W32 (.movsx (.reg (.low d .W32)) (.reg (.low r .W16) : RegOrMem .W16))

/-- `movsx r64, r8` (low-byte source). -/
def Movsx8R64 (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W64 (.movsx (.reg (.low d .W64)) (.reg (.low r .W8) : RegOrMem .W8))

/-- `movsx r64, r16`. -/
def Movsx16R64 (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W64 (.movsx (.reg (.low d .W64)) (.reg (.low r .W16) : RegOrMem .W16))

/-- `movsxd r64, r32`. -/
def Movsxd64R (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W64 (.movsx (.reg (.low d .W64)) (.reg (.low r .W32) : RegOrMem .W32))

/-- `movsx r64, byte [b + ix + e]`. -/
def Movsx8M64 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W64 (.movsx (.reg (.low d .W64))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))

/-- `movsx r64, word [b + ix + e]`. -/
def Movsx16M64 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W64 (.movsx (.reg (.low d .W64))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))

/-- `movsxd r64, dword [b + ix + e]`. -/
def Movsxd64M (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W64 (.movsx (.reg (.low d .W64))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W32))

theorem get_lowW (m : Reg64s) (r : Reg64) (w : Width) :
    m.get (.low r w) = (m.get64 r).setWidth w.bits := by
  cases w <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]

section Kraken
variable [Host] (k : Nat) (d : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem movsxR32_instrEffect {m : Width} (r : Reg64) :
    (instrEffect k (.regular .W64 .W32 (.movsx (.reg (.low d .W32))
        (.reg (.low r m) : RegOrMem m))) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          ((((dat.regs.get64 r).setWidth m.bits).signExtend 32).zeroExtend 64)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_lowW]; exact Iff.rfl

theorem movsxR64_instrEffect {m : Width} (r : Reg64) :
    (instrEffect k (.regular .W64 .W64 (.movsx (.reg (.low d .W64))
        (.reg (.low r m) : RegOrMem m))) dat).All P ↔
    P ⟨{ dat with
        regs := (dat.regs.set64 d (((dat.regs.get64 r).setWidth m.bits).signExtend 64)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_lowW]; exact Iff.rfl

theorem movsxM64_instrEffect (m : Width) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W64 .W64 (.movsx (.reg (.low d .W64))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem m))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) m
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.signExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Values -/

theorem sx_reg8_32 (x : BitVec 64) :
    sxVal 1 false (Sail.BitVec.zeroExtend ((x.setWidth 8).setWidth 64) 512) =
      ((x.setWidth Width.W8.bits).signExtend 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [sxVal, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend, Width.bits]

theorem sx_reg16_32 (x : BitVec 64) :
    sxVal 2 false (Sail.BitVec.zeroExtend ((x.setWidth 16).setWidth 64) 512) =
      ((x.setWidth Width.W16.bits).signExtend 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [sxVal, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend, Width.bits]

theorem sx_reg8_64 (x : BitVec 64) :
    sxVal 1 true (Sail.BitVec.zeroExtend ((x.setWidth 8).setWidth 64) 512) =
      (x.setWidth Width.W8.bits).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [sxVal, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend, Width.bits]

theorem sx_reg16_64 (x : BitVec 64) :
    sxVal 2 true (Sail.BitVec.zeroExtend ((x.setWidth 16).setWidth 64) 512) =
      (x.setWidth Width.W16.bits).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [sxVal, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend, Width.bits]

theorem sxd_reg (x : BitVec 64) :
    ((Sail.BitVec.zeroExtend ((x.setWidth 32).setWidth 64) 512).setWidth 32).signExtend 64 =
      (x.setWidth Width.W32.bits).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend, Width.bits]

theorem sx_mem8 (x : BitVec (8 * 1)) :
    sxVal 1 true (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend x 256) 512) = x.signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [sxVal, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]

theorem sx_mem16 (x : BitVec (8 * 2)) :
    sxVal 2 true (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend x 256) 512) = x.signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [sxVal, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]

theorem sxd_mem (x : BitVec (8 * 4)) :
    ((Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend x 256) 512).setWidth 32).signExtend 64 =
      x.signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]

section Dispatch
variable [SailChoice]

theorem dispatch_movsx {pm sr tr pn mp rex modrm sib} (op : BitVec 8)
    (hop : op = 0xBE#8 ∨ op = 0xBF#8) (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex op modrm sib).run σ =
      (x86_movsx pm sr tr (pfOf 0x0F#8 pn) rex op modrm sib).run σ := by
  rcases hop with rfl | rfl
  · rw [dispatch_BE, pfOf_lck]; simp
  · rw [dispatch_BF, pfOf_lck]; simp

theorem dispatch_movsxd {sr tr pf rex modrm sib} (hlck : _get_prefixes_lck pf = 0) (σ : XState) :
    (one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x63#8 modrm sib).run σ =
      (x86_movsxd .Mode_64bit sr tr pf rex 0x63#8 modrm sib).run σ := by
  rw [dispatch_63, hlck]; simp

end Dispatch

/-! ## Register sources -/

theorem instrSim_movsx8R32 : InstrSimFor Enc.enc Movsx8R32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr rfl hbs
  change bs = [] ++ rx ++ [0x0f, 0xbe] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movsxR32_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M + 0 := by rw [hbs']; simp; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), 0xbe]).length)]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec := by
    have := hbytes (rx.length + 2) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨_, hbs'⟩ hbytes 0 (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hri := regIdx_bit (k := 0#2) r hB
  have hrun := movsx_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn)
    hW 0xBE#8 (.inl rfl) 1 rfl (fun seg _ =>
      operand_reg_run 1 seg true false _ (by rw [hmd3]) (by
        rw [show ((1 : Nat) : Int) = 1 from rfl, hrm,
          rgfi_size1_low_run _ _ _ (by rw [hri.2]; exact low8_okB r hB hnd), hri.1,
          hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_reg8_32] at hrun
  have hrun' := hfde.trans ((dispatch_movsx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movsx16R32 : InstrSimFor Enc.enc Movsx16R32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr rfl hbs
  change bs = [] ++ rx ++ [0x0f, 0xbf] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movsxR32_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M + 0 := by rw [hbs']; simp; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), 0xbf]).length)]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec := by
    have := hbytes (rx.length + 2) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨_, hbs'⟩ hbytes 0 (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hri := regIdx_bit (k := 0#2) r hB
  have hrun := movsx_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn)
    hW 0xBF#8 (.inr rfl) 2 rfl (fun seg _ =>
      operand_reg_run 2 seg true false _ (by rw [hmd3]) (by
        rw [show ((2 : Nat) : Int) = 2 from rfl, hrm,
          rgfi_size2_run, hri.1,
          hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_reg16_32] at hrun
  have hrun' := hfde.trans ((dispatch_movsx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movsx8R64 : InstrSimFor Enc.enc Movsx8R64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := []) (W := true) (opc := [0x0f, 0xbe])
    (rc := Enc.regCode (.low d .W64)) (r := Reg.low r .W8)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change bs = [] ++ rx ++ [0x0f, 0xbe] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movsxR64_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M + 0 := by rw [hbs']; simp; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), 0xbe]).length)]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec := by
    have := hbytes (rx.length + 2) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨_, hbs'⟩ hbytes 0 (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hri := regIdx_bit (k := 0#2) r hB
  have hrun := movsx_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn)
    hW 0xBE#8 (.inl rfl) 1 rfl (fun seg _ =>
      operand_reg_run 1 seg true false _ (by rw [hmd3]) (by
        rw [show ((1 : Nat) : Int) = 1 from rfl, hrm,
          rgfi_size1_low_run _ _ _ (by rw [hri.2]; exact low8_okB r hB hnd), hri.1,
          hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_reg8_64] at hrun
  have hrun' := hfde.trans ((dispatch_movsx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movsx16R64 : InstrSimFor Enc.enc Movsx16R64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := []) (W := true) (opc := [0x0f, 0xbf])
    (rc := Enc.regCode (.low d .W64)) (r := Reg.low r .W16)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change bs = [] ++ rx ++ [0x0f, 0xbf] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movsxR64_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M + 0 := by rw [hbs']; simp; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), 0xbf]).length)]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec := by
    have := hbytes (rx.length + 2) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨_, hbs'⟩ hbytes 0 (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hri := regIdx_bit (k := 0#2) r hB
  have hrun := movsx_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn)
    hW 0xBF#8 (.inr rfl) 2 rfl (fun seg _ =>
      operand_reg_run 2 seg true false _ (by rw [hmd3]) (by
        rw [show ((2 : Nat) : Int) = 2 from rfl, hrm,
          rgfi_size2_run, hri.1,
          hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_reg16_64] at hrun
  have hrun' := hfde.trans ((dispatch_movsx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-! ## Memory sources -/

theorem instrSim_movsx8M64 : InstrSimFor Enc.enc Movsx8M64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := []) (W := true)
    (opc := [0x0f, 0xbe]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([] ++ rx ++ [0x0f, 0xbe]) (Enc.regNum d) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsxM64_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    hmbm hsib M (by simp; omega)
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := movsx_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xBE#8 (.inl rfl) 1 rfl
    (fun seg hs => operand_mem_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_mem8, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movsx16M64 : InstrSimFor Enc.enc Movsx16M64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := []) (W := true)
    (opc := [0x0f, 0xbf]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([] ++ rx ++ [0x0f, 0xbf]) (Enc.regNum d) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsxM64_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    hmbm hsib M (by simp; omega)
  have hrun := movsx_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xBF#8 (.inr rfl) 2 rfl
    (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_mem16, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movsxd64M : InstrSimFor Enc.enc Movsxd64M := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := []) (W := true)
    (opc := [0x63]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([] ++ rx ++ [0x63]) (Enc.regNum d) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsxM64_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hrun := movsxd_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) hadr hseg hW
    (fun seg hs => operand_mem_run hm 4 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sxd_mem, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsxd hlck σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movsxd64R : InstrSimFor Enc.enc Movsxd64R := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := []) (W := true) (opc := [0x63])
    (rc := Enc.regCode (.low d .W64)) (r := Reg.low r .W32)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change bs = [] ++ rx ++ [0x63] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsxR64_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 := ⟨_, rfl⟩
  have hl' : bs.length = M + 0 := by rw [hbs']; simp; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x63 : UInt8)]).length)]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec := by
    have := hbytes (rx.length + 1) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨[Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)], by rw [hbs']; simp⟩ hbytes 0
    (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M
    (by simp; omega)
  have hri := regIdx_bit (k := 0#2) r hB
  have hrun := movsxd_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) hadr hseg hW (fun seg _ =>
      operand_reg_run 4 seg true false _ (by rw [hmd3]) (by
        rw [show ((4 : Nat) : Int) = 4 from rfl, hrm, rgfi_size4_run, hri.1, hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sxd_reg] at hrun
  have hrun' := hfde.trans ((dispatch_movsxd hlck σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.ExtMisc
