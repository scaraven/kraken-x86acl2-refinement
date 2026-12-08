import KrakenRefinement.Sim.Forms.Addr32.Decode
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Sim.Forms.NarrowMem.MemN
import KrakenRefinement.Sim.Lib.MovLoad32
import KrakenRefinement.Model.Forms.Addr32.Load

/-!
# Address size 32: `mov r, [b + ix + e]` (`67 [REX] 8B /r`)

`MovLoad64A`, `MovLoad32A`: Kraken loads 8 (4) bytes at its address-size-32 address `krAddrIx32`
into the register (zero-extended at width 32); the model loads them at the effective address at
`p4 = true`, the same address (`krAddrIx32_eq`). For every destination, base, index (none, or any
index register and scale), displacement and hint.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Addr32

def MovLoad64A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W64 (.mov (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

def MovLoad32A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W32 (.mov (.reg (.low d .W32))
    (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

theorem movLoad64A_instrEffect [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.mov (.reg (.low d .W64))
        (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d v },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem movLoad32A_instrEffect [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W32 (.mov (.reg (.low d .W32))
        (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W32
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.zeroExtend 64) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem instrSim_movLoad64A : InstrSimFor Enc.enc MovLoad64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x8b]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movLoad64A_instrEffect] at hstep
  obtain ⟨bsm, hlm, hQ, hC⟩ := load64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hlm
  rw [← hlen] at hcw hmb hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := mov67_load64_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hmod3 (hea M (by simp; omega)) (fun j hj => hcw j (by omega)) _
    (fun j hj => hmb j hj)
  rw [hreg, hri.1, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movLoad32A : InstrSimFor Enc.enc MovLoad32A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x8b]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movLoad32A_instrEffect] at hstep
  obtain ⟨bsm, hlm, hQ, hC⟩ := load32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hlm
  rw [← hlen] at hcw hmb hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := mov67_load32_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj)
  rw [hreg, hri.1, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Addr32
