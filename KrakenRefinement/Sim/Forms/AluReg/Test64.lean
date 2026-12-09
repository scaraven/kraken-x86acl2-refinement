import KrakenRefinement.Sim.Forms.AluReg.LogicCore

/-!
# Batch B1 (`AluReg`): `test r64, r64` (`TestRR64`)

The encoder's `testOp` emits `REX.W 85 /r` with mod = 11 under every hint; `swap` only exchanges
the two registers between the ModRM `reg` and `rm` fields (`test` has no G-E opcode). The model
runs the E-G ALU handler with operation 7 (`gpr_and_spec_8`, no register write; first user of
`dispatch_85`); `test` is commutative, so the swapped operand order gives the same result.
Kraken: `test a b` with `a` the first operand (as `RegOrMem`), status from `a &&& b`, AF demonic.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.AluReg

/-- `test r64, r64` (first operand as `RegOrMem`). -/
def TestRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.test (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-! ## Encoder side -/

/-- `Enc.testOp` on two 64-bit registers: `REX.W 85 /r`, the operands in either order. -/
theorem enc_test_rr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W64 (.test (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))) = some bs) :
    n = 3 ∧ bs = (if h.swap then [rexRB d r, 0x85, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)]
      else [rexRB r d, 0x85, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.testOp, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits, Enc.byteOr, Bool.or_false, rex_eq] at he
  cases hs : h.swap <;> simp [hs, Enc.firstFit, Enc.resolve] at he ⊢ <;>
    exact ⟨he.1.symm, he.2.symm⟩

/-! ## Kraken side -/

theorem test_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.test (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get64 d &&& dat.regs.get64 r)
            { cf := false, af, of := false } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

/-! ## The obligation -/

theorem instrSim_testRR64 : InstrSimFor Enc.enc TestRR64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_test_rr (h := hints k) hbs
  rw [test_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  -- `x` is the ModRM `reg` register, `y` the `rm` register; the step computes `y &&& x`
  have step : ∀ x y : Reg64, ∀ X Y : BitVec 64,
      bs = [rexRB x y, 0x85, Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)] →
      gprGet? σ.regs x = some X → gprGet? σ.regs y = some Y →
      (x86_fetch_decode_execute ()).run σ =
        (do write_user_rflags (logicFlags (Y &&& X) f) afMask
            write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run
          { σ with regs := optSet σ.regs none } := by
    intro x y X Y hb hX hY
    subst hb
    obtain ⟨hr1, hr2, hmod, hy, hx⟩ := add_decode x y
    have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
    exact alu_eg_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) 7 (by decide) (dispatch_85 · · _ _) hf
      (by rw [hy]; exact hY) (by rw [hx]; exact hX)
      (r := Y &&& X)
      (fun σ' => by simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_and_spec_8_run])
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A &&& B) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := optSet σ.regs none } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      exact step r d B A hbs' hB hA
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [BitVec.and_comm]
      exact step d r A B hbs' hA hB
  exact logic_core hR hf none _ _ _ _ (rflagsMergeAF_logicFlags _ _) (hc 3 (by omega)) hpre
    _ hstep (fun _ => rfl) (fun _ => rfl) (fun _ => status_from_result _ _) (fun _ => rfl)
    (fun _ => rfl) (fun _ => by simp [hsize, ← hpc])

end KrakenRefinement.Sim.AluReg
