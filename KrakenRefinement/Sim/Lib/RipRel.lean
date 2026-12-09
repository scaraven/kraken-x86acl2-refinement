import KrakenRefinement.Sim.Lib.AluImm
import KrakenRefinement.Model.Lib.RipRel

/-!
# Layer (b), Stage C1 library use: a rip-relative operand (`lea r64, [rip + e]`)

* `krAddrRip`, `krAddrRip_eq`: Kraken's address of `[rip + e]` is the end of the instruction plus
  the value of `e` (both over the instruction's own range `p`), so a label written as
  `label - after_current_instruction` reads back as the label.
* `enc_lea_rip`: the encoder's only form, `REX.W(R) 8d /r` with ModRM mod = 00, r/m = 101 and a
  disp32 holding the value of `e` (accepted when it fits in 32 signed bits).
* `LeaRip`: `lea r64, [rip + e]` (address size 64), through `lea_rip_run`, whose effective
  address is `effaddr_rip_run`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- Kraken's address of `[rip + e]`. -/
def krAddrRip [Labels] (regs : Reg64s) (e : ConstExpr) (p : Std.Rco Int64) : BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W64⟩ ⟨some .rip, none, e⟩ regs p).zeroExtend 64

theorem krAddrRip_eq [Labels] (regs : Reg64s) (e : ConstExpr) (p : Std.Rco Int64) :
    krAddrRip regs e p = p.upper.toBitVec + (e.interp! p).toBitVec := by
  simp [krAddrRip, AddrExpr.interp, Width.bits]
  rw [BitVec.ofInt_add, Int64.toInt, BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_toInt]

/-- `lea r64, [rip + e]`. -/
def LeaRip (i : Instr) : Prop :=
  ∃ d e, i = .regular .W64 .W64 (.lea (.low d .W64) ⟨some .rip, none, e⟩)

theorem leaRip_instrEffect [Host] (k : Nat) (d : Reg64) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.lea (.low d .W64) ⟨some .rip, none, e⟩)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (krAddrRip dat.regs e
          ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

/-- The encoder's bytes for `lea r64, [rip + e]`. -/
theorem enc_lea_rip {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64 (.lea (.low d .W64) ⟨some .rip, none, e⟩)) =
      some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    bs = [rexRB d .rax, 0x8d, Enc.modrm 0 (Enc.regNum d) 5] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms] at he
  by_cases c7 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
  simp [Enc.withModRM, Enc.memMod, Enc.regCode, Enc.opsz, Enc.lits, Enc.rex, c7,
    show (Width.W64 != Width.W64) = false from rfl,
    Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes] at he ⊢
  obtain ⟨-, rfl⟩ := he
  by_cases h8 : 8 ≤ Enc.regNum d <;> simp [rexB, show Enc.regNum .rax = 0 from rfl, h8, c7]

theorem leaRip_decode (d : Reg64) :
    0x48 ≤ (rexRB d .rax).toBitVec.toNat ∧ (rexRB d .rax).toBitVec.toNat ≤ 0x4F ∧
    _get_modr_m_mod (Enc.modrm 0 (Enc.regNum d) 5).toBitVec = 0#2 ∧
    _get_modr_m_r_m (Enc.modrm 0 (Enc.regNum d) 5).toBitVec = 5#3 ∧
    regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 0 (Enc.regNum d) 5).toBitVec)
      (rexRB d .rax).toBitVec 2#2) = d := by
  cases d <;> decide

theorem instrSim_leaRip : InstrSimFor Enc.enc LeaRip := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hsh, hin⟩ := enc_lea_rip hbs
  rw [leaRip_instrEffect, krAddrRip_eq] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hb' := bytes_getD hbytes
  obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := leaRip_decode d
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hsh hin
  have hl : bs.length = 7 := by rw [hsh]; simp [Enc.leBytes]
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  -- Kraken's address is the model's
  have hval : s.pc.toBitVec + BitVec.ofNat 64 7 +
      (rbAcc 4 (fun j => ((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) 4).signExtend 64 =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec +
        (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec := by
    rw [rbAcc_leBytes, signExtend_ofInt32 _ hin, ← hl, hnext, ← hvv, ← hlen, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  have h0 := hb' 0 (by omega)
  have h1 := hb' 1 (by omega)
  have h2 := hb' 2 (by omega)
  rw [hsh] at h0 h1 h2
  have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 3 + BitVec.ofNat 64 j)]? =
      some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
    have := hb' (3 + j) (by rw [hl]; omega)
    rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega, hsh] at this
    simpa [List.getElem?_append_right] using this
  have hrun := lea_rip_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
    (by simpa using h1) (by simpa using h2) _ himm hr1 hr2 hmod hrm
  rw [hdg, hval, show BitVec.ofNat 64 7 = BitVec.ofNat 64 bs.length by rw [hl], hnext] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl rfl hC.1

/-! ## `mov r64, [rip + e]` (GOT loads) -/

/-- `mov r64, [rip + e]`. -/
def MovLoadRip (i : Instr) : Prop :=
  ∃ d e, i = .regular .W64 .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.mem ⟨some .rip, none, e⟩)))

theorem movLoadRip_instrEffect [Host] (k : Nat) (d : Reg64) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.mov (.reg (.low d .W64))
        (.regOrMem (.mem ⟨some .rip, none, e⟩)))) dat).All P ↔
    (dat.load (krAddrRip dat.regs e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d v },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

/-- The encoder's bytes for `mov r64, [rip + e]`. -/
theorem enc_mov_load_rip {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {d : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W64 (.mov (.reg (.low d .W64))
      (.regOrMem (.mem ⟨some .rip, none, e⟩)))) = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    bs = [rexRB d .rax, 0x8b, Enc.modrm 0 (Enc.regNum d) 5] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms] at he
  by_cases c7 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
  simp [Enc.movOp, Enc.withModRM, Enc.memMod, Enc.regCode, Enc.opsz, Enc.lits, Enc.rex, c7, Enc.byteOr,
    show (Width.W64 != Width.W64) = false from rfl,
    Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes] at he ⊢
  obtain ⟨-, rfl⟩ := he
  by_cases h8 : 8 ≤ Enc.regNum d <;> simp [rexB, show Enc.regNum .rax = 0 from rfl, h8, c7]

theorem instrSim_movLoadRip : InstrSimFor Enc.enc MovLoadRip := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hsh, hin⟩ := enc_mov_load_rip hbs
  rw [movLoadRip_instrEffect, krAddrRip_eq] at hstep
  obtain ⟨bs8, hl8, hQ, hC⟩ := load64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hb' := bytes_getD hbytes
  obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := leaRip_decode d
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hsh hin
  have hl : bs.length = 7 := by rw [hsh]; simp [Enc.leBytes]
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  have hval : s.pc.toBitVec + BitVec.ofNat 64 7 +
      (rbAcc 4 (fun j => ((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) 4).signExtend 64 =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec +
        (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec := by
    rw [rbAcc_leBytes, signExtend_ofInt32 _ hin, ← hl, hnext, ← hvv, ← hlen, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  have h0 := hb' 0 (by omega)
  have h1 := hb' 1 (by omega)
  have h2 := hb' 2 (by omega)
  rw [hsh] at h0 h1 h2
  have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 3 + BitVec.ofNat 64 j)]? =
      some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
    have := hb' (3 + j) (by rw [hl]; omega)
    rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega, hsh] at this
    simpa [List.getElem?_append_right] using this
  have hea := effaddr_rip_run hm hrip (fun j hj => hcan j (by omega)) _ himm
    (rexRB d .rax).toBitVec 0#8
  rw [hval] at hea
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  have hrun := mov_load_core hm hrip (n := 4) (by omega) (fun j hj => hcan j (by omega))
    (by simpa using h0) (by simpa using h1) (by simpa using h2) hr1 hr2 (by rw [hmod]; decide)
    (by rw [hrm]; decide) (by rw [hrm, hmod]; exact hea) hcw _ hmb
  rw [hdg, hv, show 3 + 4 = bs.length by rw [hl], hnext] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl rfl hC.1

end KrakenRefinement.Sim
