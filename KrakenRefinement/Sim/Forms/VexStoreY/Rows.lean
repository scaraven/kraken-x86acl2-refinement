import KrakenRefinement.Sim.Forms.VexA.Move
import KrakenRefinement.Sim.Forms.VexStoreY.Bridge

/-!
# Stage P4 (round 4): the VEX.256 stores `[m] ← ymm` at any address-size-64 operand

`vmovups`/`vmovdqu [m], ymm` (`VEX.256.0F 11`, `VEX.256.F3.0F 7F`) and `vmovaps`/`vmovdqa
[m], ymm` (`VEX.256.0F 29`, `VEX.256.66.0F 7F`) under `Enc.encX`, with any address-size-64
memory operand `mA : AddrExpr`. Stages E15 and T2 left them out because the model stored only the
low 16 of their 32 bytes (issue I-7); with the translator fix (REGEN-2026-NOTES item 21) the
model's handlers write all 32 (`vmov_b_mem_run_y`, `vmova_b_mem_run_y`). The proofs are the
xmm store rows of `Sim/Forms/AddrAny/VexMove.lean` and `Sim/Forms/VexA/Move.lean` at VEX.L = 1
with the 32-byte store bridge of `Sim/Forms/VexStoreY/Bridge.lean`.

Alignment (`vmovaps`/`vmovdqa`). Kraken writes with `checkAlign := true`: at an address that is
not a multiple of 32 its step is `gp_unaligned`, whose `Effects.All` is `False`, so a step exists
only at an aligned address (the processor raises #GP there; the model does not check, I-9).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Vex
open KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.VexA

namespace KrakenRefinement.Sim.VexStoreY

/-! ## The forms -/

/-- `vmovups` or `vmovdqu` from a ymm register to any address-size-64 memory operand. -/
def VexMovStoreYAny (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovups (.mem mA) (.avx (.ymm a))) ∨
    i = .avx .W64 .W256 (.vmovdqu (.mem mA) (.avx (.ymm a)))

/-- `vmovaps` or `vmovdqa` from a ymm register to any address-size-64 memory operand. -/
def VexMovAStoreYAny (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovaps (.mem mA) (.avx (.ymm a))) ∨
    i = .avx .W64 .W256 (.vmovdqa (.mem mA) (.avx (.ymm a)))

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (dat : MachineData) (ca : Bool)

/-- Kraken's VEX.256 store of `ymm a` to `mA`, alignment check `ca`. -/
abbrev storeEffYAny : Effects :=
  dat.storeAvx (krAddrAny dat.regs mA (rngOf k)) (w := .W256) ((dat.zmms.get512 a).take 256)
    (fun d' => .done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

end Kraken

theorem ymmVal_zmmVec (z : RegZmms) (a : RegMm) (ha : Enc.mmNum a < 16) :
    ymmVal (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) = (z.get512 a).take 256 := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [ymmVal, ea, getElem_zmmVec, take_eq_setWidth]


section Rows

/-- The simulation of the ymm store form of one unaligned-move mnemonic `mk` (pp, store opcode
`st`). -/
theorem instrSim_vexStoreRowYAny (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x11 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W256
      (mk (.mem mA) (.avx (.ymm a)))) dat).All P ↔ (storeEffYAny k a mA dat false).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W256 (mk (.mem mA) (.avx (.ymm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexStoreMemAny rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
  rw [heff] at hstep
  obtain ⟨-, ⟨bs1, hl1⟩, hstep⟩ := storeAvx_all256 hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMov_mem_frontAny hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh (by rw [hpc]; rfl) hbytes
        hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmov_b_mem_run_y (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    (by rw [hdo.l]; rfl) hmod3 hea (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  rw [hregi, ymmVal_zmmVec _ a ha, hMn] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store32_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans hrun) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of the ymm store form of one aligned-move mnemonic `mk` (pp, store opcode
`st`). -/
theorem instrSim_vexAStoreRowYAny (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x29 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 1)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W256
      (mk (.mem mA) (.avx (.ymm a)))) dat).All P ↔ (storeEffYAny k a mA dat true).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W256 (mk (.mem mA) (.avx (.ymm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexStoreMemAny rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
  rw [heff] at hstep
  obtain ⟨-, ⟨bs1, hl1⟩, hstep⟩ := storeAvx_all256 hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMovA_mem_frontAny hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh (by rw [hpc]; rfl) hbytes
        hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmova_b_mem_run_y (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    (by rw [hdo.l]; rfl) hmod3 hea (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  rw [hregi, ymmVal_zmmVec _ a ha, hMn] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store32_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans hrun) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

end Rows

/-! ## The four rows -/

theorem instrSim_vmovupsStoreYAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovups (.mem mA) (.avx (.ymm a)))) :=
  instrSim_vexStoreRowYAny .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquStoreYAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovdqu (.mem mA) (.avx (.ymm a)))) :=
  instrSim_vexStoreRowYAny .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovapsStoreYAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovaps (.mem mA) (.avx (.ymm a)))) :=
  instrSim_vexAStoreRowYAny .vmovaps 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaStoreYAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovdqa (.mem mA) (.avx (.ymm a)))) :=
  instrSim_vexAStoreRowYAny .vmovdqa 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vexMovStoreYAny : InstrSimFor Enc.encX VexMovStoreYAny := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsStoreYAny
    instrSim_vmovdquStoreYAny)
  obtain ⟨a, mA, h | h⟩ := hi
  · exact .inl ⟨a, mA, h⟩
  · exact .inr ⟨a, mA, h⟩

theorem instrSim_vexMovAStoreYAny : InstrSimFor Enc.encX VexMovAStoreYAny := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovapsStoreYAny
    instrSim_vmovdqaStoreYAny)
  obtain ⟨a, mA, h | h⟩ := hi
  · exact .inl ⟨a, mA, h⟩
  · exact .inr ⟨a, mA, h⟩

end KrakenRefinement.Sim.VexStoreY
