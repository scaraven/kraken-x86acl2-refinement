import KrakenRefinement.Sim.Lib.AluImm
import KrakenRefinement.Sim.Lib.MovImm
import KrakenRefinement.Model.Lib.MovImm64

/-!
# Layer (b), Stage C1 library use: `mov r64, imm` (imm32 sign-extended, or imm64)

`MovRImm64 i`: `mov` of an immediate into a 64-bit register. Under `imm := auto` the encoder
emits `REX.W(B) c7 /0 id` when the value fits in 32 signed bits, else `REX.W(B) b8+r io`
(`movabs`); `short` forces the former, `long` the latter. Model lemmas: `movmi64_r_run`,
`movoi64_step`. Library pieces used: `rme_size4_run`/`signExtend_ofInt32` (imm32),
`rme_size8_run`/`rbAcc_leBytes` (imm64).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `mov r64, imm`. -/
def MovRImm64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.mov (.reg (.low d .W64)) (.imm e))

theorem movRImm64_instrEffect [Host] (k : Nat) (aw : Width) (d : Reg64) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.mov (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d ((e.interp! ⟨Host.addrOf k,
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64) },
       Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- The encoder's bytes for `mov r64, imm`. -/
theorem enc_movRImm64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W64 (.mov (.reg (.low d .W64)) (.imm e))) = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = [rexRB .rax d, 0xc7, Enc.modrm 3 0 (Enc.regNum d)] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v) ∨
    bs = [rexRB .rax d, UInt8.ofNat (0xb8 + Enc.regNum d % 8)] ++ Enc.leBytes v 8 := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms] at he
  rcases hc : h.imm <;>
    by_cases c7 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
    simp [Enc.movOp, Enc.withModRM, Enc.withOpReg, Enc.regCode, Enc.regMod, Enc.digit, Enc.opsz,
      Enc.lits, Enc.rex, hc, c7, Enc.immChoice, Enc.immFull,
      Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes] at he ⊢ <;>
    obtain ⟨-, rfl⟩ := he <;>
    by_cases h8 : 8 ≤ Enc.regNum d <;> simp [rexB, show Enc.regNum .rax = 0 from rfl, h8, c7]

theorem movRImm64_decode (d : Reg64) :
    0x48 ≤ (rexRB .rax d).toBitVec.toNat ∧ (rexRB .rax d).toBitVec.toNat ≤ 0x4F ∧
    0xB8 ≤ (UInt8.ofNat (0xb8 + Enc.regNum d % 8)).toBitVec.toNat ∧
    (UInt8.ofNat (0xb8 + Enc.regNum d % 8)).toBitVec.toNat ≤ 0xBF ∧
    regOfIdx (reg_index (Sail.BitVec.truncate (0x07#8 &&&
      (UInt8.ofNat (0xb8 + Enc.regNum d % 8)).toBitVec) 3) (rexRB .rax d).toBitVec 0b00#2) = d ∧
    _get_modr_m_mod (Enc.modrm 3 0 (Enc.regNum d)).toBitVec = 3#2 ∧
    _get_modr_m_reg (Enc.modrm 3 0 (Enc.regNum d)).toBitVec = 0#3 ∧
    regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 0 (Enc.regNum d)).toBitVec)
      (rexRB .rax d).toBitVec 0#2) = d := by
  cases d <;> decide

theorem instrSim_movRImm64 : InstrSimFor Enc.enc MovRImm64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_movRImm64 hbs
  rw [movRImm64_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hb' := bytes_getD hbytes
  obtain ⟨hr1, hr2, ho1, ho2, hdo, hmod, hreg, hdm⟩ := movRImm64_decode d
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hB : (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64 =
      BitVec.ofInt 64 x.toInt := by
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs d (BitVec.ofInt 64 x.toInt)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    rcases hshape with ⟨hsh, hin⟩ | hsh
    · have hl : bs.length = 7 := by rw [hsh]; simp [Enc.leBytes]
      have h0 := hb' 0 (by omega)
      have h1 := hb' 1 (by omega)
      have h2 := hb' 2 (by omega)
      rw [hsh] at h0 h1 h2
      have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 3 + BitVec.ofNat 64 j)]? =
          some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
        have := hb' (3 + j) (by rw [hl]; omega)
        rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega, hsh] at this
        simpa [List.getElem?_append_right] using this
      have := movmi64_r_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        (by simpa using h1) (by simpa using h2) _ himm hr1 hr2 hmod hreg
      rw [hdm, rbAcc_leBytes, signExtend_ofInt32 _ hin] at this
      rw [hl]
      exact this
    · have hl : bs.length = 10 := by rw [hsh]; simp [Enc.leBytes]
      have h0 := hb' 0 (by omega)
      have h1 := hb' 1 (by omega)
      rw [hsh] at h0 h1
      have himm : ∀ j < 8, σ.mem[memKey (s.pc.toBitVec + 2#64 + BitVec.ofNat 64 j)]? =
          some (((Enc.leBytes x.toInt 8)[j]?.getD 0).toBitVec) := fun j hj => by
        have := hb' (2 + j) (by rw [hl]; omega)
        rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega, hsh] at this
        simpa [List.getElem?_append_right] using this
      have := movoi64_step hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        (by simpa using h1) hr1 hr2 ho1 ho2 _ himm
      rw [hdo, rbAcc_leBytes] at this
      rw [hl]
      exact this
  rw [hnext] at hrun
  rw [hB] at hQ hC
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl rfl hC.1

end KrakenRefinement.Sim
