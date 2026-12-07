import KrakenRefinement.Sim.Forms.MovLoad

/-!
# Layer (b) for `mov [base + disp], r64`

`MovStore i`: a 64-bit store of a 64-bit register to `[b + e]`, address size 64, no index
register, any displacement expression `e`, every encoding the hints allow (`memOperand`). The
model lemmas are `mov_store_core` and `mov_store_sib_core`; the memory bridge is
`store64_all`, `R.of_store`, `frame_of_store`, `sameDom_store`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `mov [b + e], r64`. -/
def MovStore (i : Instr) : Prop :=
  ∃ r b e, i = .regular .W64 .W64 (.mov (.mem ⟨some (.reg b), none, e⟩)
    (.regOrMem (.reg (.low r .W64))))

/-- Kraken's step of `mov [b + e], r` at directive `k`. -/
theorem movStore_instrEffect [Host] (k : Nat) (r b : Reg64) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.mov (.mem ⟨some (.reg b), none, e⟩)
        (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    (dat.store (krAddr dat.regs b e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W64) (dat.regs.get64 r) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low64]; exact Iff.rfl

theorem instrSim_movStore : InstrSimFor Enc.enc MovStore := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_mov_store (h := hints k) hbs
  rw [movStore_instrEffect, krAddr_eq] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hp := memShape_prefix hshape
  have hb' : ∀ j, j < bs.length →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) :=
    fun j hj => by rw [List.getElem?_eq_getElem hj]; exact hbytes j hj
  have hlen2 : 1 < bs.length := (List.getElem?_eq_some_iff.mp hp.2).1
  have hb0 : σ.mem[memKey s.pc.toBitVec]? = some (rexRB r b).toBitVec := by
    have := hb' 0 (by omega); rw [hp.1] at this; simpa using this
  have hb1 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x89#8 := by
    have := hb' 1 (by omega); rw [hp.2] at this; exact this
  obtain ⟨hr1, hr2⟩ := rex_bounds r b
  have hwin := mem_of_loadBytes hl8
  obtain ⟨hcw, -⟩ := MemAgree.load hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperand hm hrip hshape hbytes hcan (hR.regs.1 b)
  have hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (rexRB r b).toBitVec 2#2)) =
      some (s.data.regs.get64 r) := by
    rw [modrm_reg md hmd r b]; exact hR.regs.1 r
  -- the model step, in both forms, with the same post-state
  obtain ⟨hrun⟩ : Nonempty ((x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length),
               mem := wr64 σ.mem (s.data.regs.get64 b +
                 (e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat bs.length⟩).toBitVec)
                 (s.data.regs.get64 r) }) := by
    rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
    · obtain ⟨hrm4, -, -⟩ := modrm_rm md hmd r b h4
      have := mov_store_core hm hrip hn (fun j hj => hcan j (by omega)) hb0 hb1 hb2 hr1 hr2
        hmod3 hrm4 hea (fun j hj => hcw j hj) hsrc
      rw [← hl] at this
      exact ⟨this⟩
    · obtain ⟨hrm, -, -, -, -⟩ := modrm_sib md hmd r b h4
      have := mov_store_sib_core hm hrip hn (fun j hj => hcan j (by omega)) hb0 hb1 hb2 hb3 hr1
        hr2 hmod3 hrm hea (fun j hj => hcw j hj) hsrc
      rw [← hl] at this
      exact ⟨this⟩
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_store hwin rfl⟩
  · refine R.of_store hR he hwin rfl rfl ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ ?_
    · refine RegsAgree.keep hR.regs rfl rfl (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · simp [hlen, ← hpc]
    · exact userMode64_rip hm _ rfl
  · exact frame_of_store hwin rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end KrakenRefinement.Sim
