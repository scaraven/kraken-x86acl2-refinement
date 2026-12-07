import KrakenRefinement.Sim.Bridge.Mov

/-!
# Layer (b) for `mov r64, [base + disp]`

`MovLoad i`: a 64-bit load into a 64-bit register from `[b + e]`, address size 64, no index
register, any displacement expression `e`. Every encoding the hints allow is covered: mod = 00,
01 or 10, with a SIB byte for base `rsp`/`r12` (`memOperand`). The model lemmas are
`mov_load_core` and `mov_load_sib_core`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `mov r64, [b + e]`. -/
def MovLoad (i : Instr) : Prop :=
  ∃ d b e, i = .regular .W64 .W64 (.mov (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))

/-! ## Kraken side -/

/-- Kraken's step of `mov d, [b + e]` at directive `k`. -/
theorem movLoad_instrEffect [Host] (k : Nat) (d b : Reg64) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.mov (.reg (.low d .W64))
        (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))) dat).All P ↔
    (dat.load (krAddr dat.regs b e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d v },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

/-- The prefix and opcode bytes of a `MemShape`. -/
theorem memShape_prefix {L : Labels} {a : Int64} {x y : UInt8} {r b : Reg64} {e : ConstExpr}
    {bs : List UInt8} (h : MemShape L a [x, y] r b e bs) : bs[0]? = some x ∧ bs[1]? = some y := by
  simp only [MemShape] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp

/-! ## The obligation -/

theorem instrSim_movLoad : InstrSimFor Enc.enc MovLoad := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_mov_load (h := hints k) hbs
  rw [movLoad_instrEffect, krAddr_eq] at hstep
  obtain ⟨bs8, hl8, hQ, hC⟩ := load64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hp := memShape_prefix hshape
  have hb' : ∀ j, j < bs.length →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) :=
    fun j hj => by rw [List.getElem?_eq_getElem hj]; exact hbytes j hj
  have hlen2 : 1 < bs.length := (List.getElem?_eq_some_iff.mp hp.2).1
  have hb0 : σ.mem[memKey s.pc.toBitVec]? = some (rexRB d b).toBitVec := by
    have := hb' 0 (by omega); rw [hp.1] at this; simpa using this
  have hb1 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x8B#8 := by
    have := hb' 1 (by omega); rw [hp.2] at this; exact this
  obtain ⟨hr1, hr2⟩ := rex_bounds d b
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  rw [← hlen] at hcw hmb
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperand hm hrip hshape hbytes hcan (hR.regs.1 b)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  -- the model step, in both forms, with the same post-state
  obtain ⟨hrun⟩ : Nonempty ((x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := ((gprSet σ.regs d (BitVec.ofInt 64 (Int.ofBytes bs8))).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)) }) := by
    rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
    · obtain ⟨hrm4, -, -⟩ := modrm_rm md hmd d b h4
      have := mov_load_core hm hrip hn (fun j hj => hcan j (by omega)) hb0 hb1 hb2 hr1 hr2 hmod3
        hrm4 hea (fun j hj => hcw j hj) _ (fun j hj => hmb j hj)
      rw [modrm_reg md hmd d b, hv, ← hl] at this
      exact ⟨this⟩
    · obtain ⟨hrm, -, -, -, -⟩ := modrm_sib md hmd d b h4
      have := mov_load_sib_core hm hrip hn (fun j hj => hcan j (by omega)) hb0 hb1 hb2 hb3 hr1
        hr2 hmod3 hrm hea (fun j hj => hcw j hj) _ (fun j hj => hmb j hj)
      rw [modrm_reg md hmd d b, hv, ← hl] at this
      exact ⟨this⟩
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun _ => Iff.rfl⟩
  · refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ rfl rfl ?_
    · refine RegsAgree.set hR.regs d _ rfl rfl (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide), get?_zmms_gprSet]
    · rw [get?_insert_ne (by decide), rflags_gprSet]
    · simp [hlen, ← hpc]
    · exact userMode64_gpr_rip hm d _ _ rfl
  · refine frame_of_regs rfl (fun q hq => ?_) hf
      (by rw [get?_insert_ne (by decide), rflags_gprSet]; exact hf) rfl
    exact frame_gpr_rip _ d _ _ (gpr_ne_of_not_tracked hq d).symm (Model.not_tracked_ne hq).2

end KrakenRefinement.Sim
