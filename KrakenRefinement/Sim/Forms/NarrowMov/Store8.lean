import KrakenRefinement.Sim.Forms.NarrowMov.Pop16
import KrakenRefinement.Model.Forms.NarrowMov.Store8

/-!
# Stage T3: `mov byte [m], r8` with any byte register, `ah`..`bh` included

`MovStore8R`: `mov byte [m], r`, `r` any 8-bit register (the low bytes and `ah`, `bh`, `ch`, `dh`),
any operand at address size 64 (`enc_gshape`, `operand_any`). The encoder emits `[REX] 88 /r`,
with no REX for `ah`..`bh` (`noRex`) and a REX for `spl`..`dil` (`needRex`). Kraken stores the
byte `r` names; the model (`mov_store8r_exec_run`) reads the register at operand size 1 through
`NCorr.read` (`ncorr_enc`), which names the same byte, and stores it. S7's `MovStore8Any` is the
low-byte instance.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.NarrowMov

/-- `mov byte [m], r8` (address size 64), any byte register. -/
def MovStore8R (i : Instr) : Prop :=
  ∃ (r : Reg .W8) (mA : AddrExpr), i = .regular .W64 .W8 (.mov (.mem mA) (.regOrMem (.reg r)))

theorem movStore8R_instrEffect [Host] (k : Nat) (r : Reg .W8) (mA : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.mov (.mem mA) (.regOrMem (.reg r)))) dat).All P ↔
    (dat.store (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W8) (dat.regs.get r) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem setWidth8_64_8 (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem instrSim_movStore8R : InstrSimFor Enc.enc MovStore8R := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x88]) (Enc.regCode r).num mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore8R_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store8_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hcd : NCorr .W8 r (reg_index (BitVec.ofNat 3 (Enc.regCode r).num) (rxv rx) 2#2)
      (rxv rx) :=
    ncorr_enc (.inl rfl) r (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hrun := mov_store8r_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg hmod3 (hea M 0#3 (by simp; omega) rfl)
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this)
    (by rw [hreg]; exact hcd.read σ s.data.regs (hR.regs.1 _))
  have hrun' := hfde.trans hrun
  rw [← hl', setWidth8_64_8] at hrun'
  exact sim_storeN_rip (n := 1) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.NarrowMov
