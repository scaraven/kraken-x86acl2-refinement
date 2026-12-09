import KrakenRefinement.Sim.Lib.Push
import KrakenRefinement.Model.Lib.MovImm

/-!
# Layer (b), Stage C1 library use: `mov r32, imm32`

`MovRImm32 i`: `mov` of an immediate into a 32-bit register (any address size). The encoder
emits `b8+r id` for eax..edi and `41 b8+r id` (REX.B) for r8d..r15d, the immediate as 4
little-endian bytes (`immFull .W32`, accepted when the value lies in `[-2^31, 2^32)`). Kraken
truncates the immediate's `Int64` to 32 bits and zero-extends it into the 64-bit register; the
model reads the 4 bytes and `wr32` zero-extends them. Model lemmas: `movoi32_step_plain`,
`movoi32_step_rex`. Library pieces used: `rme_size4_run` (imm32), `write_rgfi_size4_run`
(32-bit zero-extension), `fde_rex_plain_run`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `mov r32, imm`. -/
def MovRImm32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.mov (.reg (.low d .W32)) (.imm e))

theorem movRImm32_instrEffect [Host] (k : Nat) (aw : Width) (d : Reg64) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.mov (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (((e.interp! ⟨Host.addrOf k,
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec.setWidth 32).setWidth 64) },
       Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- The encoder's bytes for `mov r32, imm`. -/
theorem enc_movRImm32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W32 (.mov (.reg (.low d .W32)) (.imm e))) = some bs) :
    let hd : List UInt8 := if 8 ≤ Enc.regNum d then [0x41, UInt8.ofNat (0xb8 + Enc.regNum d % 8)]
      else [UInt8.ofNat (0xb8 + Enc.regNum d % 8)]
    bs = hd ++ Enc.leBytes (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt 4 := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.opsz, Enc.withOpReg,
    Enc.regCode, Enc.lits, Enc.immFull] at he
  cases d <;>
  · by_cases c5 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
    by_cases c6 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
    simp [c5, c6, Enc.rex, Enc.regNum, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes] at he ⊢
    <;> obtain ⟨rfl, rfl⟩ := he <;> simp

/-- Decode facts of the destination register, for every register. -/
theorem movoi_decode (d : Reg64) :
    0xB8 ≤ (UInt8.ofNat (0xb8 + Enc.regNum d % 8)).toBitVec.toNat ∧
    (UInt8.ofNat (0xb8 + Enc.regNum d % 8)).toBitVec.toNat ≤ 0xBF ∧
    (Enc.regNum d < 8 → regOfIdx (reg_index (Sail.BitVec.truncate (0x07#8 &&&
      (UInt8.ofNat (0xb8 + Enc.regNum d % 8)).toBitVec) 3) 0#8 0b00#2) = d) ∧
    (8 ≤ Enc.regNum d → regOfIdx (reg_index (Sail.BitVec.truncate (0x07#8 &&&
      (UInt8.ofNat (0xb8 + Enc.regNum d % 8)).toBitVec) 3) 0x41#8 0b00#2) = d) := by
  cases d <;> decide

/-- The 32-bit immediate as Kraken reads it equals the model's little-endian read. -/
theorem imm32_value (x : Int64) :
    BitVec.ofInt 32 x.toInt = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, Int64.toInt, BitVec.toInt_eq_toNat_bmod]
  have := x.toBitVec.isLt
  simp only [Int.bmod]
  split <;> omega

theorem instrSim_movRImm32 : InstrSimFor Enc.enc MovRImm32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_movRImm32 hbs
  rw [movRImm32_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hb' := bytes_getD hbytes
  obtain ⟨ho1, ho2, hplain, hrex⟩ := movoi_decode d
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = v at hshape
  have hval : (rbAcc 4 (fun j => ((Enc.leBytes v.toInt 4)[j]?.getD 0).toBitVec) 4).setWidth 64 =
      ((e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec.setWidth
        32).setWidth 64 := by
    rw [rbAcc_leBytes, imm32_value, ← hvv, ← hlen]
    rfl
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs d ((rbAcc 4 (fun j => ((Enc.leBytes v.toInt 4)[j]?.getD 0).toBitVec)
          4).setWidth 64)).insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    by_cases h8 : 8 ≤ Enc.regNum d
    · simp only [h8, ↓reduceIte] at hshape
      have hl : bs.length = 6 := by rw [hshape]; simp [Enc.leBytes]
      have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + 2#64 + BitVec.ofNat 64 j)]? =
          some (((Enc.leBytes v.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
        have := hb' (2 + j) (by rw [hl]; omega)
        rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega] at this
        rw [hshape] at this
        simpa [List.getElem?_append_right] using this
      have h0 := hb' 0 (by omega)
      have h1 := hb' 1 (by omega)
      rw [hshape] at h0 h1
      have := movoi32_step_rex hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        (by simpa using h1) (by decide) (by decide) (by decide) ho1 ho2 _ himm
      rw [hrex h8] at this
      rw [hl]
      exact this
    · simp only [h8, ↓reduceIte] at hshape
      have hl : bs.length = 5 := by rw [hshape]; simp [Enc.leBytes]
      have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + 1#64 + BitVec.ofNat 64 j)]? =
          some (((Enc.leBytes v.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
        have := hb' (1 + j) (by rw [hl]; omega)
        rw [← add_ofNat_add_ofNat, show 1 + j = j + 1 by omega] at this
        rw [hshape] at this
        simpa [List.getElem?_append_right] using this
      have h0 := hb' 0 (by omega)
      rw [hshape] at h0
      have := movoi32_step_plain hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        ho1 ho2 _ himm
      rw [hplain (by omega)] at this
      rw [hl]
      exact this
  rw [hval, hnext] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl rfl hC.1

end KrakenRefinement.Sim
