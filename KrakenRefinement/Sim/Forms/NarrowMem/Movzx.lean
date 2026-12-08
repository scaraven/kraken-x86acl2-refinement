import KrakenRefinement.Sim.Forms.NarrowMem.TwoByte
import KrakenRefinement.Sim.Forms.NarrowMem.MovStore

/-!
# B4 `NarrowMem`: `movzx r32, r/m8` and `movzx r32, r/m16`

`0F B6 /r` and `0F B7 /r` at operand size 4 (optional REX, no REX.W): `Movzx8R` (source the low
byte of any register; `ah`..`bh` are not `.low` registers), `Movzx16R`, and `Movzx8M`/`Movzx16M`
(source `[b + e]` or `[b + x*s + e]`), for every destination, source, displacement and hint.
Kraken and the model both write the source value zero-extended to 32 and then to 64 bits.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.NarrowMem

def Movzx8R (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W32 (.movzx (.reg (.low d .W32)) (.reg (.low r .W8) : RegOrMem .W8))

/-- `movzx r32, ah/ch/dh/bh`. -/
def Movzx8H (i : Instr) : Prop :=
  ∃ (d : Reg64) (r : Reg .W8), (r = .ah ∨ r = .ch ∨ r = .dh ∨ r = .bh) ∧
    i = .regular .W64 .W32 (.movzx (.reg (.low d .W32)) (.reg r : RegOrMem .W8))

def Movzx16R (i : Instr) : Prop :=
  ∃ d r, i = .regular .W64 .W32 (.movzx (.reg (.low d .W32)) (.reg (.low r .W16) : RegOrMem .W16))

def Movzx8M (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.movzx (.reg (.low d .W32))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))

def Movzx16M (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.movzx (.reg (.low d .W32))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))

section Kraken
variable [Host] (k : Nat) (d : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem movzx8R_instrEffect (r : Reg64) :
    (instrEffect k (.regular .W64 .W32 (.movzx (.reg (.low d .W32))
        (.reg (.low r .W8) : RegOrMem .W8))) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          ((((dat.regs.get64 r).setWidth 8).zeroExtend 32).zeroExtend 64)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low8]; exact Iff.rfl

theorem movzx8H_instrEffect (r : Reg .W8) :
    (instrEffect k (.regular .W64 .W32 (.movzx (.reg (.low d .W32))
        (.reg r : RegOrMem .W8))) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d (((dat.regs.get r).zeroExtend 32).zeroExtend 64)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem movzx16R_instrEffect (r : Reg64) :
    (instrEffect k (.regular .W64 .W32 (.movzx (.reg (.low d .W32))
        (.reg (.low r .W16) : RegOrMem .W16))) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          ((((dat.regs.get64 r).setWidth 16).zeroExtend 32).zeroExtend 64)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low16]; exact Iff.rfl

theorem movzx8M_instrEffect (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W64 .W32 (.movzx (.reg (.low d .W32))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.zeroExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem movzx16M_instrEffect (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W64 .W32 (.movzx (.reg (.low d .W32))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.zeroExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

theorem movzx_val {m : Nat} (hm : m = 8 ∨ m = 16) (x : BitVec m) :
    ((Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend x 256) 512) 64).setWidth
      32).setWidth 64 = (x.zeroExtend 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rcases hm with rfl | rfl <;> simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend] <;> omega

theorem movzx_reg_val {m : Nat} (hm : m = 8 ∨ m = 16) (x : BitVec 64) :
    ((Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((x.setWidth m).setWidth 64) 512) 64).setWidth
      32).setWidth 64 = ((x.setWidth m).zeroExtend 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rcases hm with rfl | rfl <;> simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend] <;> omega

section Dispatch
variable [SailChoice]

theorem dispatch_movzx {pm sr tr pn mp rex modrm sib} (op : BitVec 8)
    (hop : op = 0xB6#8 ∨ op = 0xB7#8) (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex op modrm sib).run σ =
      (x86_movzx pm sr tr (pfOf 0x0F#8 pn) rex op modrm sib).run σ := by
  rcases hop with rfl | rfl
  · rw [dispatch_B6, pfOf_lck]; simp
  · rw [dispatch_B7, pfOf_lck]; simp

end Dispatch

theorem instrSim_movzx8M : InstrSimFor Enc.enc Movzx8M := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0x0f, 0xb6]) (Enc.regNum d) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzx8M_instrEffect] at hstep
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
  have hrun := movzx_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn)
    (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xB6#8 1 rfl (fun seg hs => operand_mem_run hm 1 seg true _
      hmod3 (hea M (by simp; omega)) (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_val (m := 8 * 1) (by decide),
    rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx16M : InstrSimFor Enc.enc Movzx16M := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0x0f, 0xb7]) (Enc.regNum d) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzx16M_instrEffect] at hstep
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
  have hrun := movzx_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn)
    (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xB7#8 2 rfl (fun seg hs => operand_mem_run hm 2 seg true _
      hmod3 (hea M (by simp; omega)) (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_val (m := 8 * 2) (by decide),
    rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx8R : InstrSimFor Enc.enc Movzx8R := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr rfl hbs
  change bs = [] ++ rx ++ [0x0f, 0xb6] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movzx8R_instrEffect, ← hlen] at hstep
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
  have hrun := movzx_exec_run (sib := 0#8) hm M 0 (by decide) (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xB6#8 1 rfl (fun seg _ =>
      operand_reg_run 1 seg true false _ (by rw [hmd3]) (by
        rw [show ((1 : Nat) : Int) = 1 from rfl, hrm, rgfi_size1_low_run _ _ _ (by rw [hri.2]; exact low8_okB r hB hnd), hri.1,
          hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_reg_val (by decide)] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx16R : InstrSimFor Enc.enc Movzx16R := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr rfl hbs
  change bs = [] ++ rx ++ [0x0f, 0xb7] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movzx16R_instrEffect, ← hlen] at hstep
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
  have hrun := movzx_exec_run (sib := 0#8) hm M 0 (by decide) (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xB7#8 2 rfl (fun seg _ =>
      operand_reg_run 2 seg true false _ (by rw [hmd3]) (by
        rw [show ((2 : Nat) : Int) = 2 from rfl, hrm, rgfi_size2_run, hri.1, hR.regs.1 r]))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_reg_val (by decide)] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx8H : InstrSimFor Enc.enc Movzx8H := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, hr, rfl⟩ := hS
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
  rw [movzx8H_instrEffect, ← hlen] at hstep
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

end KrakenRefinement.Sim.NarrowMem
