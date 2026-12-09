import KrakenRefinement.Sim.Forms.NarrowMem
import KrakenRefinement.Programs3a20.MovMI32.Model

/-!
# `mov dword [b + e], imm32` (`MovMI32`): Kraken's step is matched by the model

The simulation for the one form of leanVM 3a2085219b's xmss_verify outside `S_xmss`, by the
recipe of `instrSim_movMI16`/`instrSim_movMI64` (`Sim/Forms/NarrowMem/MovMI.lean`): the encoder's
bytes are `[REX] C7 ModRM [SIB] disp imm32` (`enc_ashape`, no `66`, REX without W), the model
decodes them (`decode_one`) and stores the immediate dword (`movmi32_exec_run`), and Kraken's
4-byte store writes the same bytes (`sim_storeN_rip`). `movMI32B` decides the form,
`movMI32B_sound` proves it sound.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Programs3a20.MovMI32

/-- `mov dword [b + e], imm32`, address size 64, no index register. -/
def MovMI32 (i : Instr) : Prop :=
  ∃ b e c, i = .regular .W64 .W32 (.mov (.mem ⟨some (.reg b), none, e⟩) (.imm c))

/-- The Boolean mirror of `MovMI32`. -/
def movMI32B : Instr → Bool
  | .regular .W64 .W32 (.mov (.mem ⟨some (.reg _), none, _⟩) (.imm _)) => true
  | _ => false

theorem movMI32B_sound {i : Instr} (h : movMI32B i = true) : MovMI32 i := by
  unfold movMI32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem movMI32_instrEffect [Host] (k : Nat) (b : Reg64) (e c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.mem ⟨some (.reg b), none, e⟩) (.imm c))) dat).All P ↔
    (dat.store (krAddr dat.regs b e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W32)
      ((c.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 32)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem truncate_ofInt64_32 (v : Int) : (BitVec.ofInt 64 v).truncate 32 = BitVec.ofInt 32 v := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega

theorem instrSim_movMI32 : InstrSimFor Enc.enc MovMI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, rx, T, hrex, hT, hsh⟩ := enc_ashape (memMod_bd _ _ _) rfl hbs
  change AShape _ _ ([] ++ rx ++ [0xc7]) 0 b none e T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4
    at hTe
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI32_instrEffect, krAddr_eq] at hstep
  obtain ⟨⟨bs4, hl4⟩, hQ, hC⟩ := Sim.store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl4
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl4
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_bd hm hrip hsh hbytes hcan (rxv rx) hB hX (hR.regs.1 b)
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hTl : T.length = 4 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 4 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi32_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg hnr (hea M (by simp; omega))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 4) (c.interp! ⟨Host.addrOf k, Host.addrOf k +
      Int64.ofNat bs.length⟩).toInt : BitVec (8 * 4)) = ((c.interp! ⟨Host.addrOf k, Host.addrOf k +
      Int64.ofNat bs.length⟩).toBitVec.truncate 32 : BitVec 32) := by
    rw [int64_toBitVec, truncate_ofInt64_32]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 4) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Programs3a20.MovMI32
