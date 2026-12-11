import KrakenRefinement.Sim.Forms.AddrAny32X.VexMove
import KrakenRefinement.Sim.Forms.VexStoreY.Rows
import KrakenRefinement.Model.Forms.Vex.StoreY67

/-!
# Stage P4 (round 4): the VEX.256 stores `[m] ← ymm` at address size 32

`Sim/Forms/VexStoreY/Rows.lean` at address size 32 (`67`), with a base register or none (a `rip`
base at address size 32 has no encoding under `Enc.encX`, as for stage T2's
`Sim/Forms/AddrAny32X/VexMove.lean`, whose decode lemmas these rows use).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Vec67
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Vex
open KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.VexA KrakenRefinement.Sim.AddrAny32X

namespace KrakenRefinement.Sim.VexStoreY

/-- `vmovups` or `vmovdqu` from a ymm register to an address-size-32 memory operand (a base
register or none). -/
def VexMovStoreY32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W256 (.vmovups (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.ymm a))) ∨
    i = .avx .W32 .W256 (.vmovdqu (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.ymm a)))

/-- `vmovaps` or `vmovdqa` from a ymm register to an address-size-32 memory operand (a base
register or none). -/
def VexMovAStoreY32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W256 (.vmovaps (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.ymm a))) ∨
    i = .avx .W32 .W256 (.vmovdqa (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.ymm a)))

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (dat : MachineData) (ca : Bool)

/-- Kraken's VEX.256 store of `ymm a` to `mA` at address size 32, alignment check `ca`. -/
abbrev storeEffY32 : Effects :=
  dat.storeAvx (krAddrAny32 dat.regs mA (rngOf k)) (w := .W256) ((dat.zmms.get512 a).take 256)
    (fun d' => .done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

end Kraken

section Rows

/-- The simulation of the ymm store form of one unaligned-move mnemonic `mk` (pp, store opcode
`st`). -/
theorem instrSim_vexStoreRowY32 (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x11 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W256
      (mk (.mem mA) (.avx (.ymm a)))) dat).All P ↔ (storeEffY32 k a mA dat false).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W256 (mk (.mem mA) (.avx (.ymm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, hsh⟩ := enc_vexStoreMemAny32 rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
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
    hfde⟩ := vexMov_mem_front32 hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hnr hsh hbytes hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmov_b_mem_run_y67 (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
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
theorem instrSim_vexAStoreRowY32 (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x29 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 1)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W256
      (mk (.mem mA) (.avx (.ymm a)))) dat).All P ↔ (storeEffY32 k a mA dat true).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W256 (mk (.mem mA) (.avx (.ymm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, hsh⟩ := enc_vexStoreMemAny32 rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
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
    hfde⟩ := vexMovA_mem_front32 hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hnr hsh hbytes hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmova_b_mem_run_y67 (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    (by rw [hdo.l]; rfl) hmod3 hea (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  rw [hregi, ymmVal_zmmVec _ a ha, hMn] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store32_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans hrun) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

end Rows

/-! ## The four rows at address size 32 -/

theorem instrSim_vmovupsStoreY32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W256 (.vmovups (.mem mA) (.avx (.ymm a)))) :=
  instrSim_vexStoreRowY32 .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquStoreY32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W256 (.vmovdqu (.mem mA) (.avx (.ymm a)))) :=
  instrSim_vexStoreRowY32 .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovapsStoreY32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W256 (.vmovaps (.mem mA) (.avx (.ymm a)))) :=
  instrSim_vexAStoreRowY32 .vmovaps 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaStoreY32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W256 (.vmovdqa (.mem mA) (.avx (.ymm a)))) :=
  instrSim_vexAStoreRowY32 .vmovdqa 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vexMovStoreY32 : InstrSimFor Enc.encX VexMovStoreY32 := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsStoreY32
    instrSim_vmovdquStoreY32)
  obtain ⟨a, bo, ix, e, h | h⟩ := hi
  · exact .inl ⟨a, _, h⟩
  · exact .inr ⟨a, _, h⟩

theorem instrSim_vexMovAStoreY32 : InstrSimFor Enc.encX VexMovAStoreY32 := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovapsStoreY32
    instrSim_vmovdqaStoreY32)
  obtain ⟨a, bo, ix, e, h | h⟩ := hi
  · exact .inl ⟨a, _, h⟩
  · exact .inr ⟨a, _, h⟩

end KrakenRefinement.Sim.VexStoreY
