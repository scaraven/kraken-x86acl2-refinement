import KrakenRefinement.Sim.Bridge.Regs
import KrakenRefinement.Sim.Bridge.Flags
import KrakenRefinement.Model.Forms.AddGE

/-!
# Layer (b) for `add r64, r64`

`AddRR i`: `i` is `add` of two 64-bit registers (any address size: neither the encoder nor
Kraken reads it for register operands). The encoder emits `REX.W 01 /r` by default and
`REX.W 03 /r` under the `swap` hint; the model lemmas are `add_rr_step_flags` and
`add_ge_rr_step`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `add r64, r64`. -/
def AddRR (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.add (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-- The REX byte with bits W, R, X, B. -/
def rexB (w r x b : Bool) : UInt8 :=
  UInt8.ofNat (64 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) +
    (if b then 1 else 0))

theorem rex_eq (r x b : Bool) : Enc.rex true r x b false false = some [rexB true r x b] := by
  cases r <;> cases x <;> cases b <;> rfl

/-- `REX.W` with `REX.R` from `r` and `REX.B` from `b`. -/
abbrev rexRB (r b : Reg64) : UInt8 :=
  rexB true (decide (8 ≤ Enc.regNum r)) false (decide (8 ≤ Enc.regNum b))

/-! ## Kraken side -/

/-- Kraken's step of `add d, r` at directive `k`. -/
theorem add_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.add (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get64 r + dat.regs.get64 d) {
            cf := (dat.regs.get64 r + dat.regs.get64 d).unsigned !=
              (dat.regs.get64 r).unsigned + (dat.regs.get64 d).unsigned
            af := ((dat.regs.get64 r + dat.regs.get64 d).take 4).unsigned !=
              ((dat.regs.get64 r).take 4).unsigned + ((dat.regs.get64 d).take 4).unsigned,
            of := (dat.regs.get64 r + dat.regs.get64 d).signed !=
              (dat.regs.get64 r).signed + (dat.regs.get64 d).signed }
          regs := dat.regs.set64 d (dat.regs.get64 r + dat.regs.get64 d) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

/-! ## Encoder side -/

theorem enc_add {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W64 (.add (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))) = some bs) :
    n = 3 ∧ bs = (if h.swap then [rexRB d r, 3, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)]
      else [rexRB r d, 1, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.aluOp, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits, Enc.byteOr, Bool.or_false, rex_eq] at he
  cases hs : h.swap <;> simp [hs, Enc.firstFit, Enc.resolve] at he ⊢ <;>
    exact ⟨he.1.symm, he.2.symm⟩

theorem add_decode (r d : Reg64) :
    0x48 ≤ (rexRB r d).toBitVec.toNat ∧ (rexRB r d).toBitVec.toNat ≤ 0x4F ∧
    _get_modr_m_mod (Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)).toBitVec = 3#2 ∧
    regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)).toBitVec)
      (rexRB r d).toBitVec 0#2) = d ∧
    regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)).toBitVec)
      (rexRB r d).toBitVec 2#2) = r := by
  cases r <;> cases d <;> decide

/-! ## The obligation -/

theorem instrSim_add : InstrSimFor Enc.enc AddRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_add (h := hints k) hbs
  rw [add_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hb : ∀ j (hj : j < bs.length), σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec := hbytes
  -- the model step, in both encodings, with the same post-state
  obtain ⟨hrun⟩ : Nonempty ((x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (((gprSet σ.regs d (s.data.regs.get64 d + s.data.regs.get64 r)).insert
          .rflags (addFlags (s.data.regs.get64 d) (s.data.regs.get64 r) f)).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 3)) }) := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      subst hbs'
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      have h0 := hb 0 (by simp); have h1 := hb 1 (by simp); have h2 := hb 2 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_succ,
        List.getElem_cons_zero] at h0 h1 h2
      have := add_rr_step_flags hm hrip hc h0 h1 h2 hr1 hr2 hmod hf
        (by rw [hd]; exact hR.regs.1 d) (by rw [hr]; exact hR.regs.1 r)
      rw [hd] at this
      exact ⟨this⟩
    · simp only [hsw, ↓reduceIte] at hbs'
      subst hbs'
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      have h0 := hb 0 (by simp); have h1 := hb 1 (by simp); have h2 := hb 2 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_succ,
        List.getElem_cons_zero] at h0 h1 h2
      have := add_ge_rr_step hm hrip hc h0 h1 h2 hr1 hr2 hmod hf
        (by rw [hdg]; exact hR.regs.1 d) (by rw [hrm]; exact hR.regs.1 r)
      rw [hdg] at this
      exact ⟨this⟩
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun _ => Iff.rfl⟩
  · refine R.of_regs hR ?_ ?_ ⟨?_, hC.1⟩ rfl rfl ?_
    · refine RegsAgree.set hR.regs d (s.data.regs.get64 d + s.data.regs.get64 r)
        (by simp [BitVec.add_comm]) rfl (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip, gprGet?_insert_rflags]
      · rw [get?_insert_ne (by decide), get?_insert_ne (by decide), get?_zmms_gprSet]
    · refine FlagsAgree.add hR.flags hf (s.data.regs.get64 d) (s.data.regs.get64 r) ?_ rfl rfl
      rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self]
    · simp [hsize, ← hpc]
    · exact userMode64_gpr_flags_rip hm d _ hf (addFlags_mask _ _ f).symm _ rfl
  · refine frame_of_regs rfl (fun q hq => ?_) hf
      (by rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self])
      (addFlags_mask _ _ f).symm
    exact frame_gpr_flags_rip _ d _ _ _ (gpr_ne_of_not_tracked hq d).symm
      (Model.not_tracked_ne hq).1 (Model.not_tracked_ne hq).2

end KrakenRefinement.Sim
