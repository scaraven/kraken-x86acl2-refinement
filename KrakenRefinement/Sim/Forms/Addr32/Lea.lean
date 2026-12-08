import KrakenRefinement.Sim.Forms.Addr32.Decode
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Model.Forms.Addr32.Lea

/-!
# Address size 32: `lea` (`67 [REX] 8D /r`)

* `Lea64A`: `lea r64, [b + ix + e]` at address size 32 (`67 REX.W 8D /r`);
* `Lea32A`: `lea r32, [b + ix + e]` at address size 32 (`67 [REX] 8D /r`).

Kraken writes the 32-bit address `AddrExpr.interp` at address size 32, zero-extended
(`krAddrIx32`); the model writes the effective address at `p4 = true`, the 64-bit sum truncated to
32 bits and zero-extended, then masked to the operand size. For every destination, base, index
(none, or any index register and scale), displacement and hint.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Addr32

def Lea64A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W64 (.lea (.low d .W64) ⟨some (.reg b), ix, e⟩)

def Lea32A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W32 (.lea (.low d .W32) ⟨some (.reg b), ix, e⟩)

theorem lea64A_instrEffect [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.lea (.low d .W64) ⟨some (.reg b), ix, e⟩)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

theorem lea32A_instrEffect [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W32 (.lea (.low d .W32) ⟨some (.reg b), ix, e⟩)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  exact Iff.rfl

theorem instrSim_lea64A : InstrSimFor Enc.enc Lea64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x8d]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [lea64A_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, -, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := lea67_64_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hW hmod3 (hea M (by simp; omega))
  rw [hreg, hri.1, ← krAddrIx32_eq] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_lea32A : InstrSimFor Enc.enc Lea32A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x8d]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [lea32A_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, -, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := lea67_32_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
  have hz : ∀ x : BitVec 64, (((x.setWidth 32).setWidth 64).setWidth 32).setWidth 64 =
      (x.setWidth 32).setWidth 64 := by intro x; simp
  rw [hreg, hri.1, hz, ← krAddrIx32_eq] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Addr32
