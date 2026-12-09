import KrakenRefinement.Sim.Forms.NarrowMem.Lea32
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage S7: `lea r32, m` with any address-size-64 operand

`Lea32Any`: the proofs of `Lea32` (`Sim/Forms/NarrowMem/Lea32.lean`) with the generic
operand lemmas `enc_gshape` and `operand_any` (`Sim/Lib/AddrAny.lean`) in place of
`enc_ashape_ix` and `operand_ix`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny

def Lea32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.lea (.low d .W32) mA)

theorem lea32Any_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.lea (.low d .W32) mA)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (((krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).setWidth 32).setWidth 64) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hz : ∀ x : BitVec 64, (x.setWidth 64).setWidth 32 = x.setWidth 32 := by intro x; simp
  simp only [krAddrAny, BitVec.zeroExtend_eq_setWidth]
  rw [hz]
  exact Iff.rfl

theorem instrSim_lea32Any : InstrSimFor Enc.enc Lea32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x8d]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [lea32Any_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, -, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := lea32_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr (by simpa using hopr) hW hmod3 (hea M 0#3 (by simp; omega) rfl)
  rw [hreg, hri.1] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AddrAny
