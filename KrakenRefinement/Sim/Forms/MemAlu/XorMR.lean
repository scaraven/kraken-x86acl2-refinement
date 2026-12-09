import KrakenRefinement.Model.Forms.MemAlu.Core
import KrakenRefinement.Sim.Forms.MemAlu.Enc
import KrakenRefinement.Sim.Forms.MemAlu.Post
import KrakenRefinement.Sim.Forms.MovIdx
import KrakenRefinement.Sim.Lib.AluRR

/-!
# B3 `MemAlu`: `xor [b + e], r64` (`XorMR64`)

`REX.W 31 /r` with a memory `r/m` (mod 00/01/10, SIB for base `rsp`/`r12`; the pilot's
`MemShape`). Kraken loads 8 bytes, xors, sets the status with AF undefined (demonic), and stores
the result at the same address. The model reads, runs `gpr_xor_spec_8`, writes the result back
(`alu_eg_mem_run`), then writes rflags with AF from the choice source; Kraken's outcome with
`af :=` the model's bit is the one simulated (as in `instrSim_xorRR`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.MemAlu

namespace KrakenRefinement.Sim.MemAlu

/-- `xor [b + e], r64`, address size 64. -/
def XorMR64 (i : Instr) : Prop :=
  ∃ r b e, i = .regular .W64 .W64 (.xor (.mem ⟨some (.reg b), none, e⟩)
    (.regOrMem (.reg (.low r .W64))))

theorem xorMR_instrEffect [Host] (k : Nat) (r b : Reg64) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.xor (.mem ⟨some (.reg b), none, e⟩)
        (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    (dat.load (krAddr dat.regs b e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun af : Bool =>
        ({ d' with
            status := .from_result (a ^^^ d'.regs.get (.low r .W64))
              { cf := false, of := false, af } }.store
          (krAddr d'.regs b e
            ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
          (w := .W64) (a ^^^ d'.regs.get (.low r .W64))
          (fun d'' =>
            .done ⟨d'', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem instrSim_xorMR64 : InstrSimFor Enc.enc XorMR64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_xor_mr (h := hints k) hbs
  rw [xorMR_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [krAddr_eq, ← hlen] at hl8 hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShape_prefix hshape)
  obtain ⟨hr1, hr2⟩ := rex_bounds r b
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  have hwin := mem_of_loadBytes hl8
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperand hm hrip hshape hbytes hcan (hR.regs.1 b)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = A at hv hstep
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 r = B at hstep hB
  have hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) (rexRB r b).toBitVec 2#2)) = some B := by
    rw [modrm_reg md hmd r b]; exact hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8)
      B f).run σ' = .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    rw [hv]; simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x31#8 := hb1
  -- the model step, with and without a SIB byte, reduced to the flag/rip tail
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A ^^^ B) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with mem := wr64 σ.mem (s.data.regs.get64 b +
          (e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toBitVec)
                    (A ^^^ B) } := by
    rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
    · obtain ⟨hrm4, -, -⟩ := modrm_rm md hmd r b h4
      have hns : x86_decode_sib_p (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec false =
          false := by simp [x86_decode_sib_p, hrm4]
      have hdec := fde_rex_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns
      have := alu_eg_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
        hmod3 (by decide) 5 rfl rfl (dispatch_31_sib · · _ _ _) hea (fun j hj => hcw j hj) _
        (fun j hj => hmb j hj) hf hsrc hspec
      rw [← hl] at this
      exact this
    · obtain ⟨hrm, -, -, -, -⟩ := modrm_sib md hmd r b h4
      have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec false =
          true := by
        have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec == 3#2) =
            false := by simpa using hmod3
        simp [x86_decode_sib_p, hrm, this]
      have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have := alu_eg_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
        hmod3 (by decide) 5 rfl rfl (dispatch_31_sib · · _ _ _) hea (fun j hj => hcw j hj) _
        (fun j hj => hmb j hj) hf hsrc hspec
      rw [← hl] at this
      exact this
  have hlog : ({ σ with mem := wr64 σ.mem (s.data.regs.get64 b +
          (e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toBitVec)
                          (A ^^^ B) } : XState).regs.get? .log_register_writes = some false :=
    hm.log_register_writes
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (rflagsMergeAF f (logicFlags (A ^^^ B) f)
          (undefBit σ))).insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        mem := wr64 σ.mem (s.data.regs.get64 b +
          (e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toBitVec) (A ^^^ B)
        choiceState := undefNext σ } := by
    rw [hpre, run_bind, write_user_rflags_af_run _ (σ := { σ with
          mem := wr64 σ.mem (s.data.regs.get64 b +
            (e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toBitVec) (A ^^^ B) })
      hf]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [rflagsMergeAF_logicFlags] at hrun
  obtain ⟨⟨bs8', -⟩, hQ, hC⟩ := store64_all (hstep ((undefBit σ).getLsbD 0))
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_store_flags_rip hR he hf false _ _ _ _ false _ hwin hrun hQ rfl rfl rfl
    (status_from_result _ _) rfl (by simp [← hpc]) hC.1

end KrakenRefinement.Sim.MemAlu
