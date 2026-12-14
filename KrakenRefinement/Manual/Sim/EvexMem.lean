import KrakenRefinement.Manual.Sim.EvexMemEnc

/-!
# Stage P3, pass 2: EVEX `vmovdqu32`/`vmovdqa32` with a memory operand over `xstepM`

`vmovdqu32` (`EVEX.F3.0F.W0 6F`/`7F`) and `vmovdqa32` (`EVEX.66.0F.W0 6F`/`7F`), load and store,
at 128, 256 and 512 bits, every register 0-31, any address-size-64 memory operand, under
`Enc.encX` (12 cells):
* the encoder's bytes (`encX_evexLoad`, `encX_evexStore`): `Enc.evexMemHead` and stage S7's
  operand bytes, or after a base register the compressed displacement `disp8*N` with `N` the
  access size (`enc_evexMemN`, `NShape`);
* Kraken: the load is `loadAvx` at the width (alignment checked for `vmovdqa32`), the register
  written zero-extended; the store is `storeAvx` of the register's low bits (alignment checked for
  `vmovdqa32`); a misaligned `vmovdqa32` access is Kraken's `gp_unaligned`, where the simulation
  holds without content, and the cells take the alignment from Kraken's step (`loadAvxW_all`,
  `storeAvxW_all`);
* the model fails (every EVEX instruction, `xstep_none_evex`), `decodeM` finds no register form
  and `decodeMemM` the memory form (`evexMem_intercept`);
* `execMemM` reads or writes the bytes at the model's effective address, scaled by `evexEA` for
  `disp8*N` (`execMemM_run_evexLoad`, `execMemM_run_evexStore`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Manual

/-- Kraken's vector register of width `w` with number `x`. -/
def vregOf : (w : AvxWidth) → RegMm → AvxReg w
  | .W128 => .xmm | .W256 => .ymm | .W512 => .zmm

/-- `vmovdqu32` (`u`) or `vmovdqa32` from memory into a register of width `w`. -/
def evexLoadOp (u : Bool) (w : AvxWidth) (x : RegMm) (mA : AddrExpr) : AvxOperation w :=
  if u then .vmovdqu32 (.avx (vregOf w x)) (.mem mA) else .vmovdqa32 (.avx (vregOf w x)) (.mem mA)

/-- `vmovdqu32` (`u`) or `vmovdqa32` from a register of width `w` to memory. -/
def evexStoreOp (u : Bool) (w : AvxWidth) (x : RegMm) (mA : AddrExpr) : AvxOperation w :=
  if u then .vmovdqu32 (.mem mA) (.avx (vregOf w x)) else .vmovdqa32 (.mem mA) (.avx (vregOf w x))

/-- The twelve forms. -/
def EvexMovMem (i : Instr) : Prop :=
  ∃ (x : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovdqu32 (.avx (.xmm x)) (.mem mA)) ∨
    i = .avx .W64 .W256 (.vmovdqu32 (.avx (.ymm x)) (.mem mA)) ∨
    i = .avx .W64 .W512 (.vmovdqu32 (.avx (.zmm x)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.vmovdqa32 (.avx (.xmm x)) (.mem mA)) ∨
    i = .avx .W64 .W256 (.vmovdqa32 (.avx (.ymm x)) (.mem mA)) ∨
    i = .avx .W64 .W512 (.vmovdqa32 (.avx (.zmm x)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.vmovdqu32 (.mem mA) (.avx (.xmm x))) ∨
    i = .avx .W64 .W256 (.vmovdqu32 (.mem mA) (.avx (.ymm x))) ∨
    i = .avx .W64 .W512 (.vmovdqu32 (.mem mA) (.avx (.zmm x))) ∨
    i = .avx .W64 .W128 (.vmovdqa32 (.mem mA) (.avx (.xmm x))) ∨
    i = .avx .W64 .W256 (.vmovdqa32 (.mem mA) (.avx (.ymm x))) ∨
    i = .avx .W64 .W512 (.vmovdqa32 (.mem mA) (.avx (.zmm x)))

/-! ## Encoding -/

theorem evexLL_lt (w : AvxWidth) : Enc.evexLL w < 3 := by cases w <;> decide

/-- The `disp8*N` scale of these full-vector forms is the access size, `4·KL` bytes. -/
theorem evexLL_bytes (w : AvxWidth) : 4 * (4 * 2 ^ Enc.evexLL w) = w.bytes := by cases w <;> rfl

theorem encX_evexLoad (u : Bool) (w : AvxWidth) {L : Labels} {c : EncCtx Enc.encX.Hint}
    {x : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c (.avx .W64 w (evexLoadOp u w x mA)) = some bs) :
    AOk mA ∧ NShape L c.addr (Enc.evexMemHead 1 (if u then 2 else 1) (Enc.evexLL w) 0x6f
      (Enc.mmNum x) (ixX mA.idx) (baseB mA)) (Enc.mmNum x) w.bytes mA [] bs := by
  have he' := encX_avx he
  cases u <;> cases w <;> exact enc_evexMemN he'

theorem encX_evexStore (u : Bool) (w : AvxWidth) {L : Labels} {c : EncCtx Enc.encX.Hint}
    {x : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c (.avx .W64 w (evexStoreOp u w x mA)) = some bs) :
    AOk mA ∧ NShape L c.addr (Enc.evexMemHead 1 (if u then 2 else 1) (Enc.evexLL w) 0x7f
      (Enc.mmNum x) (ixX mA.idx) (baseB mA)) (Enc.mmNum x) w.bytes mA [] bs := by
  have he' := encX_avx he
  cases u <;> cases w <;> exact enc_evexMemN he'

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (x : RegMm) (mA : AddrExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem evexLoad_instrEffect (u : Bool) (w : AvxWidth) :
    (instrEffect k (.avx .W64 w (evexLoadOp u w x mA)) dat).All P ↔
    (dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) w (fun v d' => .done ⟨{ d' with
      zmms := d'.zmms.set (vregOf w x) v },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (!u)).All P := by
  cases u <;> exact Iff.rfl

theorem evexStore_instrEffect (u : Bool) (w : AvxWidth) :
    (instrEffect k (.avx .W64 w (evexStoreOp u w x mA)) dat).All P ↔
    (dat.storeAvx (krAddrAny dat.regs mA (rngOf k)) (dat.zmms.get (vregOf w x)) (fun d' =>
      .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (!u)).All P := by
  cases u <;> exact Iff.rfl

end Kraken

/-! ## The cells -/

theorem evexForm_load (u : Bool) :
    ((if u then 2 else 1) = 2 ∧ (0x6f : UInt8) = 0x6F ∧
        (if u then MOp.vmovdqu32 false else .vmovdqa32 false) = .vmovdqu32 false) ∨
      ((if u then 2 else 1) = 2 ∧ (0x6f : UInt8) = 0x7F ∧
        (if u then MOp.vmovdqu32 false else .vmovdqa32 false) = .vmovdqu32 true) ∨
      ((if u then 2 else 1) = 1 ∧ (0x6f : UInt8) = 0x6F ∧
        (if u then MOp.vmovdqu32 false else .vmovdqa32 false) = .vmovdqa32 false) ∨
      ((if u then 2 else 1) = 1 ∧ (0x6f : UInt8) = 0x7F ∧
        (if u then MOp.vmovdqu32 false else .vmovdqa32 false) = .vmovdqa32 true) := by
  cases u <;> simp

theorem evexForm_store (u : Bool) :
    ((if u then 2 else 1) = 2 ∧ (0x7f : UInt8) = 0x6F ∧
        (if u then MOp.vmovdqu32 true else .vmovdqa32 true) = .vmovdqu32 false) ∨
      ((if u then 2 else 1) = 2 ∧ (0x7f : UInt8) = 0x7F ∧
        (if u then MOp.vmovdqu32 true else .vmovdqa32 true) = .vmovdqu32 true) ∨
      ((if u then 2 else 1) = 1 ∧ (0x7f : UInt8) = 0x6F ∧
        (if u then MOp.vmovdqu32 true else .vmovdqa32 true) = .vmovdqa32 false) ∨
      ((if u then 2 else 1) = 1 ∧ (0x7f : UInt8) = 0x7F ∧
        (if u then MOp.vmovdqu32 true else .vmovdqa32 true) = .vmovdqa32 true) := by
  cases u <;> simp

theorem isAligned_mod {n : Nat} {x : BitVec 64} (h : isAligned n x = true) : x.toNat % n = 0 := by
  simpa [isAligned] using h

/-- `vmovdqu32`/`vmovdqa32` loads, any width, any address-size-64 operand. -/
theorem instrSimM_evexLoadM (u : Bool) (w : AvxWidth) : InstrSimForM Enc.encX
    (fun i => ∃ (x : RegMm) (mA : AddrExpr), i = .avx .W64 w (evexLoadOp u w x mA)) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨x, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_evexLoad u w hbs
  obtain ⟨m, n, ea0, hxn, hi, him, hop, hKL, h0, hreg, hMn, h15, hea, hN⟩ :=
    evexMem_intercept hR hbytes hcan (by rw [hpc]; rfl) (mmNum_lt x) (evexLL_lt w)
      (evexForm_load u) (evexLL_bytes w) hok hsh
  rw [evexLoad_instrEffect] at hstep
  obtain ⟨hal, bs1, hl1, hQ, hC⟩ := loadAvxW_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hl1 hal
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hnb : 4 * m.KL = w.bytes := by rw [hKL]; cases w <;> rfl
  have hKL' : m.KL = 4 ∨ m.KL = 8 ∨ m.KL = 16 := by rw [hKL]; cases w <;> simp [Enc.evexLL]
  have hrun := execMemM_run_evexLoad hR.mode hR.pc.1 hR.regs.2 m (u := u) hop hKL' h0 hea hN
    (by omega) (by rw [hMn]; exact hcan _ (Nat.le_refl _))
    (fun hu => by rw [hnb]; exact isAligned_mod (hal (by simp [hu])))
    (by rw [hnb]; exact hcw) (fun j => (bs1[j]?.getD 0).toBitVec) (by rw [hnb]; exact hmb)
  have hx2 := xstepM_manualMem hxn hi him hrun
  rw [hreg, hnb, rbAccN_ofBytes, setZero_zmmVec] at hx2
  refine sim_zmm_ripM hR hx2 hQ rfl ?_ rfl rfl rfl (by rw [hMn, hlen, hpc]; simp) hC.1
  cases w <;> simp [vregOf, RegZmms.set]

/-- `vmovdqu32`/`vmovdqa32` stores, any width, any address-size-64 operand. -/
theorem instrSimM_evexStoreM (u : Bool) (w : AvxWidth) : InstrSimForM Enc.encX
    (fun i => ∃ (x : RegMm) (mA : AddrExpr), i = .avx .W64 w (evexStoreOp u w x mA)) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨x, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_evexStore u w hbs
  obtain ⟨m, n, ea0, hxn, hi, him, hop, hKL, h0, hreg, hMn, h15, hea, hN⟩ :=
    evexMem_intercept hR hbytes hcan (by rw [hpc]; rfl) (mmNum_lt x) (evexLL_lt w)
      (evexForm_store u) (evexLL_bytes w) hok hsh
  rw [evexStore_instrEffect] at hstep
  obtain ⟨hal, ⟨bs4, hl4⟩, hQ, hC⟩ := storeAvxW_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hl4 hQ hC hal
  have hwin := mem_of_loadBytesN hl4
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl4
  have hnb : 4 * m.KL = w.bytes := by rw [hKL]; cases w <;> rfl
  have hKL' : m.KL = 4 ∨ m.KL = 8 ∨ m.KL = 16 := by rw [hKL]; cases w <;> simp [Enc.evexLL]
  have hrun := execMemM_run_evexStore hR.mode hR.pc.1 hR.regs.2 m (u := u) hop hKL' h0 hea hN
    (by omega) (by rw [hMn]; exact hcan _ (Nat.le_refl _))
    (fun hu => by rw [hnb]; exact isAligned_mod (hal (by simp [hu])))
    (by rw [hnb]; exact hcw)
  have hx2 := xstepM_manualMem hxn hi him hrun
  rw [hreg, zmmAt_zmmVec] at hx2
  revert hx2
  generalize 4 * m.KL = nb at hnb ⊢
  subst hnb
  intro hx2
  refine sim_storeN64_ripM (by cases w <;> decide) hR he hwin hx2 hQ ?_ rfl rfl rfl rfl
    (by rw [hMn, hlen, hpc]; simp) hC.1
  cases w <;> simp [vregOf, RegZmms.get, AvxReg.base, take_eq_extractLsb']

/-- The twelve EVEX `vmovdqu32`/`vmovdqa32` memory forms. -/
theorem instrSimM_evexMovMem : InstrSimForM Enc.encX EvexMovMem := by
  refine instrSimM_mono ?_ (instrSimM_or
    (instrSimM_or (instrSimM_evexLoadM true .W128) (instrSimM_or (instrSimM_evexLoadM true .W256)
      (instrSimM_evexLoadM true .W512)))
    (instrSimM_or
      (instrSimM_or (instrSimM_evexLoadM false .W128) (instrSimM_or (instrSimM_evexLoadM false .W256)
        (instrSimM_evexLoadM false .W512)))
      (instrSimM_or
        (instrSimM_or (instrSimM_evexStoreM true .W128) (instrSimM_or
          (instrSimM_evexStoreM true .W256) (instrSimM_evexStoreM true .W512)))
        (instrSimM_or (instrSimM_evexStoreM false .W128) (instrSimM_or
          (instrSimM_evexStoreM false .W256) (instrSimM_evexStoreM false .W512))))))
  rintro i ⟨x, mA, h | h | h | h | h | h | h | h | h | h | h | h⟩ <;> subst h <;>
    simp [evexLoadOp, evexStoreOp, vregOf]

end KrakenRefinement.Manual
