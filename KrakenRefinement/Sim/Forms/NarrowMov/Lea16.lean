import KrakenRefinement.Sim.Forms.NarrowMov.CmovMem
import KrakenRefinement.Sim.Forms.AddrAny.Lea32
import KrakenRefinement.Model.Forms.NarrowMov.Lea16

/-!
# Stage T3: `lea r16, m`

`Lea16`: `lea d, [m]`, `d` any 16-bit register, any operand at address size 64 (`enc_gshape`,
`operand_any`). The encoder emits `66 [REX] 8D /r`. Kraken (`Sem:645`) writes the low 16 bits of
the address into the low word of `d` (`setReg` at `.W16` keeps bits 63:16); the model
(`lea16_exec_run`) writes the address masked to size 2 through `write_rgfi_size` at size 2, which
keeps bits 63:16 too. No memory is read; no flag is written. The decode is `decode_one` with the
prefix `66`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.NarrowMov

/-- `lea d, [m]` with a 16-bit destination (address size 64). -/
def Lea16 (i : Instr) : Prop :=
  ∃ (d : Reg .W16) (mA : AddrExpr), i = .regular .W64 .W16 (.lea d mA)

theorem lea16_instrEffect [Host] (k : Nat) (d : Reg .W16) (mA : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W16 (.lea d mA)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set d ((krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).setWidth 16) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  simp only [krAddrAny, BitVec.zeroExtend_eq_setWidth]
  exact Iff.rfl

theorem instrSim_lea16 : InstrSimFor Enc.enc Lea16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([0x66] ++ rx ++ [0x8d]) (Enc.regCode d).num mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [lea16_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, -, hopr⟩ := decode_one hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hcd : NCorr .W16 d (reg_index (BitVec.ofNat 3 (Enc.regCode d).num) (rxv rx) 2#2)
      (rxv rx) :=
    ncorr_enc (.inr rfl) d (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hrun := lea16_exec_run M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr (by simpa using hopr) hW hmod3 (hea M 0#3 (by simp; omega) rfl)
    (by rw [hreg]; exact hcd.write σ s.data.regs _ hlog (hR.regs.1 _))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  refine sim_gpr_rip hR d.base hrun' hQ ?_ rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
  simp only
  rw [set_narrow (.inr rfl), lea16_mask]
  rfl

end KrakenRefinement.Sim.NarrowMov
