import KrakenRefinement.Sim.Forms.NarrowMem.Movzx

/-!
# Address size free: `movzx r32, r8/ah..bh/r16` (EXTEND-ABC §1.4, the `…AW` variants)

The register-only `movzx` forms of `KR/Sim/Forms/NarrowMem/Movzx.lean` with the address size
`aw` free: `Movzx8RAW`, `Movzx8HAW`, `Movzx16RAW`. The encoder ignores `aw` for a register
operand (`Enc.rmMod`'s `.reg` case: no `67`), and Kraken's effect of these forms does not read it,
so the bytes and the effect are those of `aw = .W64`. The proofs are the address-64 proofs with
`aw` generalised (the address-64 lemmas `enc_rr`, `decode_two`, `movzx_exec_run` are reused
unchanged); the predicates `Movzx8R`, `Movzx8H`, `Movzx16R` are untouched.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Addr32

/-- `movzx r32, r8` at any address size. -/
def Movzx8RAW (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.movzx (.reg (.low d .W32)) (.reg (.low r .W8) : RegOrMem .W8))

/-- `movzx r32, ah/ch/dh/bh` at any address size. -/
def Movzx8HAW (i : Instr) : Prop :=
  ∃ (aw : Width) (d : Reg64) (r : Reg .W8), (r = .ah ∨ r = .ch ∨ r = .dh ∨ r = .bh) ∧
    i = .regular aw .W32 (.movzx (.reg (.low d .W32)) (.reg r : RegOrMem .W8))

/-- `movzx r32, r16` at any address size. -/
def Movzx16RAW (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.movzx (.reg (.low d .W32)) (.reg (.low r .W16) : RegOrMem .W16))

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem movzx8RAW_instrEffect (r : Reg64) :
    (instrEffect k (.regular aw .W32 (.movzx (.reg (.low d .W32))
        (.reg (.low r .W8) : RegOrMem .W8))) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          ((((dat.regs.get64 r).setWidth 8).zeroExtend 32).zeroExtend 64)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low8]; exact Iff.rfl

theorem movzx8HAW_instrEffect (r : Reg .W8) :
    (instrEffect k (.regular aw .W32 (.movzx (.reg (.low d .W32))
        (.reg r : RegOrMem .W8))) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d (((dat.regs.get r).zeroExtend 32).zeroExtend 64)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem movzx16RAW_instrEffect (r : Reg64) :
    (instrEffect k (.regular aw .W32 (.movzx (.reg (.low d .W32))
        (.reg (.low r .W16) : RegOrMem .W16))) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          ((((dat.regs.get64 r).setWidth 16).zeroExtend 32).zeroExtend 64)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low16]; exact Iff.rfl

end Kraken

theorem instrSim_movzx8RAW : InstrSimFor Enc.enc Movzx8RAW := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr rfl hbs
  change bs = [] ++ rx ++ [0x0f, 0xb6] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movzx8RAW_instrEffect, ← hlen] at hstep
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
  have hrun := movzx_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xB6#8 1 rfl (fun seg _ =>
      operand_reg_run 1 seg true false _ (by rw [hmd3]) (by
        rw [show ((1 : Nat) : Int) = 1 from rfl, hrm,
          rgfi_size1_low_run _ _ _ (by rw [hri.2]; exact low8_okB r hB hnd), hri.1,
          hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_reg_val (by decide)] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx16RAW : InstrSimFor Enc.enc Movzx16RAW := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr rfl hbs
  change bs = [] ++ rx ++ [0x0f, 0xb7] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movzx16RAW_instrEffect, ← hlen] at hstep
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
  have hrun := movzx_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xB7#8 2 rfl (fun seg _ =>
      operand_reg_run 2 seg true false _ (by rw [hmd3]) (by
        rw [show ((2 : Nat) : Int) = 2 from rfl, hrm, rgfi_size2_run, hri.1, hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_reg_val (by decide)] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx8HAW : InstrSimFor Enc.enc Movzx8HAW := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, hr, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr rfl hbs
  have hf : 4 ≤ (reg_index (BitVec.ofNat 3 (Enc.regCode r).num) 0#8 0#2).toNat ∧
      regOfIdx (reg_index (BitVec.ofNat 3 (Enc.regCode r).num) 0#8 0#2 - 4#4) = r.base ∧
      (Enc.regCode r).noRex = true ∧ (Enc.regCode r).needRex = false ∧
      decide (8 ≤ (Enc.regCode r).num) = false := by
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hval : ∀ m : Reg64s, ((Sail.BitVec.truncate (Sail.BitVec.zeroExtend
      (((m.get64 r.base).extractLsb 15 8).setWidth 64) 512) 64).setWidth 32).setWidth 64 =
      ((m.get r).zeroExtend 32).zeroExtend 64 := by
    intro m
    apply BitVec.eq_of_toNat_eq
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Sail.BitVec.truncate,
        Sail.BitVec.zeroExtend, BitVec.extractLsb, BitVec.extractLsb'] <;> omega
  obtain ⟨hf4, hfb, hnr, hnd, hf8⟩ := hf
  rw [hnr, hnd, hf8, show (Enc.regCode (.low d .W32)).num = Enc.regNum d from rfl,
    show (Enc.regCode (.low d .W32)).needRex = false from rfl,
    show (Enc.regCode (.low d .W32)).noRex = false from rfl] at hrex
  have hd8 : Enc.regNum d < 8 ∧ rx = [] := by
    by_cases h8 : 8 ≤ Enc.regNum d
    · simp [Enc.rex, h8] at hrex
    · simp [Enc.rex, h8] at hrex
      exact ⟨by omega, hrex⟩
  obtain ⟨hd8, rfl⟩ := hd8
  change bs = [] ++ [] ++ [0x0f, 0xb6] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regCode r).num] at hbs'
  rw [movzx8HAW_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regCode r).num (by decide)
  have hl' : bs.length = 3 + 0 := by rw [hbs']; simp
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ [] ++ [(0x0f : UInt8), 0xb6]).length)]? =
      some (Enc.modrm 3 (Enc.regNum d) (Enc.regCode r).num).toBitVec := by
    have := hbytes 2 (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pn, hfde⟩ := decode_two hm hrip (rx := []) (Or.inl rfl) ⟨_, hbs'⟩ hbytes 0 (by simp)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) 3 (by simp)
  have hrun := movzx_exec_run (sib := 0#8) hm 3 0 (by decide) (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn)
    (pfOf_opr 0x0F#8 pn) (rex := rxv []) (by decide) 0xB6#8 1 rfl (fun seg _ =>
      operand_reg_run 1 seg true false _ (by rw [hmd3]) (by
        rw [show ((1 : Nat) : Int) = 1 from rfl, hrm, show rxv [] = 0#8 from rfl,
          rgfi_size1_high_run _ _ hf4, hfb, hR.regs.1 r.base]))
  rw [hreg, hval, show rxv [] = 0#8 from rfl,
    show regOfIdx (reg_index (BitVec.ofNat 3 (Enc.regNum d)) 0#8 2#2) = d by
      have := regIdx_bit (rex := 0#8) (k := 2#2) d (by
        rw [show logbitp_bits (BitVec.toNatInt 2#2) 0#8 = false by decide]; simp; omega)
      exact this.1] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Addr32
