import KrakenRefinement.Sim.Forms.NarrowMem.OperandIx
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Sim.Forms.AluImm.AluRI8
import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# B4 `NarrowMem`: `mov [b + ix + e], r8` and `mov [b + ix + e], r16`

`MovStore8` (`[REX] 88 /r`) and `MovStore16` (`66 [REX] 89 /r`), for every source register
(the low byte of any of the 16 registers; `ah`..`bh` are not `.low` registers), base, index (none,
or any index register and scale; an `rsp` index has no encoding), displacement and hint.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.NarrowMem

theorem get_low16 (m : Reg64s) (r : Reg64) : m.get (.low r .W16) = (m.get64 r).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

/-- The model's condition for reading the low byte of register `r` (not `ah`..`bh`): a REX
prefix, or a register number below 4. -/
theorem low8_ok {v : BitVec 8} (r : Reg64) (hR : logbitp_bits 2 v = decide (8 ≤ Enc.regNum r))
    (hnd : decide (4 ≤ Enc.regNum r ∧ Enc.regNum r < 8) = true → v ≠ 0#8) :
    v ≠ 0#8 ∨ (BitVec.ofNat 4 (Enc.regNum r)).toNat < 4 := by
  by_cases h8 : 8 ≤ Enc.regNum r
  · left; rintro rfl
    rw [show logbitp_bits 2 (0#8) = false by decide] at hR
    simp [h8] at hR
  · by_cases h4 : 4 ≤ Enc.regNum r
    · exact Or.inl (hnd (by simp; omega))
    · right; simp; omega

def MovStore8 (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 .W8 (.mov (.mem ⟨some (.reg b), ix, e⟩)
    (.regOrMem (.reg (.low r .W8))))

def MovStore16 (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 .W16 (.mov (.mem ⟨some (.reg b), ix, e⟩)
    (.regOrMem (.reg (.low r .W16))))

theorem movStore8_instrEffect [Host] (k : Nat) (r b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.mov (.mem ⟨some (.reg b), ix, e⟩)
        (.regOrMem (.reg (.low r .W8))))) dat).All P ↔
    (dat.store (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W8) ((dat.regs.get64 r).setWidth 8) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low8]; exact Iff.rfl

theorem movStore16_instrEffect [Host] (k : Nat) (r b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W16 (.mov (.mem ⟨some (.reg b), ix, e⟩)
        (.regOrMem (.reg (.low r .W16))))) dat).All P ↔
    (dat.store (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W16) ((dat.regs.get64 r).setWidth 16) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low16]; exact Iff.rfl

theorem instrSim_movStore8 : InstrSimFor Enc.enc MovStore8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0x88]) (Enc.regNum r) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore8_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store8_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov_store8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg hmod3 (hea M (by simp; omega))
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this)
    (by rw [hreg, hri.2]; exact low8_ok r hRb hnd) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 1) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movStore16 : InstrSimFor Enc.enc MovStore16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([0x66] ++ rx ++ [0x89]) (Enc.regNum r) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movStore16_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov_store16_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 2) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.NarrowMem
