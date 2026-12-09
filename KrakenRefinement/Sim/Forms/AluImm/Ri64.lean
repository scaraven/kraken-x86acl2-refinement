import KrakenRefinement.Sim.Lib.AluImm
import KrakenRefinement.Sim.Lib.Post
import KrakenRefinement.Model.Forms.AluImm.Acc

/-!
# Stage C2 (B2 `AluImm`): the ALU group on a 64-bit register and an immediate, any register

* `enc_alu_ri64`: the encoder's bytes for `aluOp k` on any 64-bit register `r` and an immediate:
  `REX.W(B) 83 /k ib`, `REX.W(B) 81 /k id`, and for `rax` also the accumulator form
  `REX.W 05+8k id` (under `imm := auto` when the value does not fit a signed byte, or under
  `imm := long`; never under `noAcc`). `enc_alu_ri` (C1) is the `r ≠ rax` part.
* `alu_ri64_pre`: from those bytes, the model step reaches the operation's last two actions
  (`write_user_rflags`, `write_iptr`) after writing `aluWrite n` into `r`, for any ALU number `n`
  that both the group-1 digit `k` and the accumulator opcode `05+8k` select.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- The encoder's bytes for `aluOp k` on a 64-bit register and an immediate. -/
theorem enc_alu_ri64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.aluOp k aw h (.reg (.low r .W64)) (.imm e) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = [rexRB .rax r, 0x83, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 1 ∧ Enc.inS 8 v) ∨
    (bs = [rexRB .rax r, 0x81, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
      Enc.inS 32 v) ∨
    (r = .rax ∧ bs = [0x48, UInt8.ofNat (k * 8 + 5)] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v) := by
  by_cases hr : r = .rax
  · subst hr
    have hk8 : ¬ 8 ≤ k := by omega
    simp only [Enc.encode, hop] at he
    rcases hc : h.imm <;> rcases hn : h.noAcc <;>
      by_cases c4 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
      by_cases c6 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
      by_cases c7 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
      simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, hk8, Enc.isAcc, Enc.rex, hc, hn, c4, c6, c7, Enc.immChoice, Enc.immS8,
        Enc.immFull, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes, Enc.byteOr,
        show (Width.W64 != Width.W64) = false from rfl, show Enc.regNum .rax = 0 from rfl] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [rexB, show Enc.regNum .rax = 0 from rfl, c4, c6, c7]
  · rcases enc_alu_ri k hk hop hr he with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

/-- Decode facts of the group-1 bytes on a 64-bit register, for the four digits this batch uses
(add 0, and 4, sub 5, cmp 7), and of the accumulator opcode `05+8k`. -/
theorem ri64_decode (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5 ∨ k = 7) (r : Reg64) :
    0x48 ≤ (rexRB .rax r).toBitVec.toNat ∧ (rexRB .rax r).toBitVec.toNat ≤ 0x4F ∧
    _get_modr_m_mod (Enc.modrm 3 k (Enc.regNum r)).toBitVec = 3#2 ∧
    regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum r)).toBitVec)
      (rexRB .rax r).toBitVec 0#2) = r ∧
    grp1Num (_get_modr_m_reg (Enc.modrm 3 k (Enc.regNum r)).toBitVec) =
      accNum (UInt8.ofNat (k * 8 + 5)).toBitVec ∧
    IsAcc (UInt8.ofNat (k * 8 + 5)).toBitVec ∧
    (0x00#8 == (0x01#8 &&& (UInt8.ofNat (k * 8 + 5)).toBitVec)) = false := by
  rcases hk with rfl | rfl | rfl | rfl <;> cases r <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩ <;>
    simp [IsAcc]

section Pre
variable [SailChoice]

/-- The model step of `aluOp k` on a 64-bit register and an immediate, from the encoder's bytes,
up to the operation's last two actions. -/
theorem alu_ri64_pre {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {bs : List UInt8}
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5 ∨ k = 7) {r : Reg64} {v : Int}
    (hshape : (bs = [rexRB .rax r, 0x83, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 1 ∧
        Enc.inS 8 v) ∨
      (bs = [rexRB .rax r, 0x81, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
        Enc.inS 32 v) ∨
      (r = .rax ∧ bs = [0x48, UInt8.ofNat (k * 8 + 5)] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v))
    {A : BitVec 64} (hA : gprGet? σ.regs r = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 (accNum (UInt8.ofNat (k * 8 + 5)).toBitVec) A
      (BitVec.ofInt 64 v) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := aluWrite (accNum (UInt8.ofNat (k * 8 + 5)).toBitVec) σ.regs r res } := by
  obtain ⟨hr1, hr2, hmod, hrm, hn, hacc, hbyte⟩ := ri64_decode k hk r
  have hb' := bytes_getD hb
  rcases hshape with ⟨hsh, hin⟩ | ⟨hsh, hin⟩ | ⟨rfl, hsh, hin⟩
  · have hl : bs.length = 4 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    have h1 := hb' 1 (by omega)
    have h2 := hb' 2 (by omega)
    have h3 := hb' 3 (by omega)
    rw [hsh] at h0 h1 h2 h3
    have hb83 : (rbAcc 1 (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec) 1).signExtend 64
        = BitVec.ofInt 64 v := by
      rw [rbAcc_leBytes]; exact signExtend_ofInt8 _ hin
    have := alu83_r_run hm hrip (fun j hj => hc j (by omega)) (by simpa using h0)
      (by simpa using h1) (by simpa using h2)
      (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec) (by simpa [Enc.leBytes] using h3) hr1
      hr2 hmod hf (by rw [hrm]; exact hA) (fun σ' => by rw [hn, hb83]; exact hspec σ')
    rw [hn, hrm] at this
    rw [hl]
    exact this
  · have hl : bs.length = 7 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    have h1 := hb' 1 (by omega)
    have h2 := hb' 2 (by omega)
    rw [hsh] at h0 h1 h2
    have himm : ∀ j < 4, σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 j)]? =
        some (((Enc.leBytes v 4)[j]?.getD 0).toBitVec) := fun j hj => by
      have := hb' (3 + j) (by rw [hl]; omega)
      rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega, hsh] at this
      simpa [List.getElem?_append_right] using this
    have hb81 : (rbAcc 4 (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec) 4).signExtend 64
        = BitVec.ofInt 64 v := by
      rw [rbAcc_leBytes]; exact signExtend_ofInt32 _ hin
    have := alu81_r_run hm hrip (fun j hj => hc j (by omega)) (by simpa using h0)
      (by simpa using h1) (by simpa using h2) _ himm hr1 hr2 hmod hf
      (by rw [hrm]; exact hA) (fun σ' => by rw [hn, hb81]; exact hspec σ')
    rw [hn, hrm] at this
    rw [hl]
    exact this
  · have hl : bs.length = 6 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    have h1 := hb' 1 (by omega)
    rw [hsh] at h0 h1
    have himm : ∀ j < 4, σ.mem[memKey (pc + BitVec.ofNat 64 2 + BitVec.ofNat 64 j)]? =
        some (((Enc.leBytes v 4)[j]?.getD 0).toBitVec) := fun j hj => by
      have := hb' (2 + j) (by rw [hl]; omega)
      rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega, hsh] at this
      simpa [List.getElem?_append_right] using this
    have hbacc : (rbAcc 4 (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec) 4).signExtend 64
        = BitVec.ofInt 64 v := by
      rw [rbAcc_leBytes]; exact signExtend_ofInt32 _ hin
    rw [hl]
    exact alu_rax_i64_run hm hrip (fun j hj => hc j (by omega)) (by simpa using h0)
      (by simpa using h1) (by decide) (by decide) hacc hbyte _ himm hA hf
      (fun σ' => by rw [hbacc]; exact hspec σ')

end Pre

end KrakenRefinement.Sim.AluImm
