import KrakenRefinement.Sim.Forms.NarrowMem.OperandIx
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# B4 `NarrowMem`: `lea r32, [b + ix + e]`

`Lea32` (`[REX] 8D /r`, address size 64): Kraken and the model both write the low 32 bits of the
64-bit address, zero-extended, to the destination; for every destination, base, index (none, or
any index register and scale), displacement and hint.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Sim.NarrowMem

def Lea32 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.lea (.low d .W32) ⟨some (.reg b), ix, e⟩)

theorem lea32_instrEffect [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.lea (.low d .W32) ⟨some (.reg b), ix, e⟩)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (((krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).setWidth 32).setWidth 64) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hz : ∀ x : BitVec 64, (x.setWidth 64).setWidth 32 = x.setWidth 32 := by intro x; simp
  simp only [krAddrIx, BitVec.zeroExtend_eq_setWidth]
  rw [hz]
  exact Iff.rfl

theorem instrSim_lea32 : InstrSimFor Enc.enc Lea32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0x8d]) (Enc.regNum d) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [lea32_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, -, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := lea32_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
  rw [hreg, hri.1] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.NarrowMem
