import KrakenRefinement.Sim.Forms.T4.Shxd16MK
import KrakenRefinement.Sim.Forms.Bts
import KrakenRefinement.Sim.Forms.BitCount.MemDecode

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Bt KrakenRefinement.Sim.BitCount
open KrakenRefinement.Model.NarrowMem

/-!
# Stage T4 (round 3): `btc [m], imm8`, Kraken side, encoder shape and finish

* `btcm_all`: Kraken's step of `btc [A], imm8` (`Sem:914-929`, the generic arm: a memory
  destination with an immediate offset is not bit-string addressed) loads the word `x` at
  `A = kA k regs b ix e` and, for every status `st`, stores `x` with bit `immBit` complemented
  and sets the status to `st` with CF the old bit and ZF kept;
* `forms_btcm`: the encoder's candidates for it (`Enc.btcAnyOp`): `pre REX 0F BA ModRM(/7) ... ib`;
* `btc_ba_dec`: `0F BA` has mandatory prefix `0` and a ModRM byte, without or with `66`;
* `rmw_finish_res`: S4's `rmw_finish_st` with the model's run given as its result state.
-/

namespace KrakenRefinement.Sim.T4

section Kraken
variable [Host]

/-- Kraken's `btc [A], imm8`: load, then for every status the complemented store. -/
theorem btcm_all (k : Nat) (w : Width) (b : Reg64) (ix : Option AddrIndex) (e ce : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop)
    (hw : w.bits ∣ 256)
    (h : (instrEffect k (.regular .W64 w (.btc (.mem ⟨some (.reg b), ix, e⟩) (.imm ce)))
      dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      ∀ st : StatusFlags,
        ({ dat with status := { st with
            cf := (BitVec.ofInt w.bits (Int.ofBytes bs)).getLsbD (immBit k ce w.bits),
            zf := dat.status.zf } }.store (kA k dat.regs b ix e) (w := w)
          (BitVec.ofInt w.bits (Int.ofBytes bs) ^^^ (BitVec.ofNat w.bits 1 <<< immBit k ce w.bits))
          fun d' => .done ⟨d', nxt k⟩).All P := by
  replace h := instrEffect_op h
  simp only [Operation.interp, Operand.interp, RegOrMem.interp] at h
  obtain ⟨bs, hl, h⟩ := loadW_all h
  refine ⟨bs, hl, fun st => ?_⟩
  have hi : (BitVec.truncate w.bits (ce.interp! ⟨Host.addrOf k, nxt k⟩).toBitVec).toNat % w.bits =
      immBit k ce w.bits :=
    (Bts.immBit_trunc k ce w.bits w.bits hw (Nat.dvd_of_mod_eq_zero (by cases w <;> decide))).symm
  simp only [hi, Effects.All, MachineData.set] at h
  obtain ⟨⟨bs', hl'⟩, h⟩ := storeW_all (h st)
  exact storeW_intro hl' h

end Kraken

/-- The encoder's candidates for `btc [b + ix + e], imm8`. -/
theorem forms_btcm {L : Labels} {a : Int64} {h : Enc.Hint} {w : Width} (hw : w ≠ .W8)
    (b : Reg64) (ix : Option AddrIndex) (e ce : ConstExpr) :
    Enc.encodeAt L a h (.regular .W64 w (.btc (.mem ⟨some (.reg b), ix, e⟩) (.imm ce))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit 7) m [0x0f, 0xba]
          [[Enc.imm8 ce]]) >>= Enc.firstFit L a := by
  simp [Enc.encodeAt, Enc.operationForms, Enc.btcAnyOp, hw]

/-- Decode facts of `0F BA` without or with `66`. -/
theorem btc_ba_dec (pre : List UInt8) (hpre : pre = [] ∨ pre = [0x66]) (n : BitVec 4) :
    compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit (0xba : UInt8).toBitVec
        (pfAll pre n) = 0#8 ∧
      two_byte_opcode_modr_m_p .Mode_64bit 0#8 (0xba : UInt8).toBitVec = true := by
  rcases hpre with rfl | rfl <;> revert n <;> decide

/-- `rmw_finish_st` with the model's run given as its result state. -/
theorem rmw_finish_res {E : Encoder} {hints : Nat → E.Hint} [Host] [SailChoice]
    {s : MachineState} {σ : XState} {Q : MachineState → Prop} (hR : R E hints s σ)
    (he : Encodable E hints) {w : Width} (k : Nat) (A : BitVec 64) (v : BitVec w.bits)
    (st : StatusFlags) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (cs : SailChoice.src.α)
    (hwin : ∀ j < w.bytes, A + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (stUpd f st)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
        mem := wrN (wsz w) σ.mem A ((v.setWidth 64).setWidth (8 * wsz w))
        choiceState := cs })
    (hpc : s.pc = Host.addrOf k)
    (hstep : ({ s.data with status := st }.store A (w := w) v
      fun d' => .done ⟨d', nxt k⟩).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hpc' : s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) = (nxt k).toBitVec := by
    simp [nxt, hpc]
  obtain ⟨-, hQ, hC⟩ := storeW_all hstep
  have hn8 : wsz w ≤ 8 := by rcases wsz_cases w with h | h | h | h <;> omega
  rw [bytes_wsz] at hwin
  exact sim_storeN_flags_rip hn8 hR he hf _ _ _ _ _ _ cs hwin hrun hQ
    (by simp only [bytes_wsz, res_toInt]) rfl rfl rfl rfl hpc' hC.1

end KrakenRefinement.Sim.T4
