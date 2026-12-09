import KrakenRefinement.Sim.Forms.NarrowMem.Fields

/-!
# B4 `NarrowMem`: the memory operand `[b + e]` or `[b + x*s + e]`, uniformly

* `IxOk ix`, `ixX ix`: the index register is not `rsp`; the REX.X bit of the index;
* `krAddrIx`: Kraken's address of `[b + ix + e]` at address size 64;
* `enc_ashape_ix`: `enc_ashape` for either operand (an `rsp` index has no encoding);
* `OpAt`: the decoded-operand facts the handlers need (ModRM, optional SIB, effective address);
* `operand_bi`, `operand_ix`: `OpAt` for `[b + x*s + e]`, and for either operand at Kraken's
  address.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Sim.NarrowMem

/-- The index register, if any, is not `rsp` (`rsp` cannot be an index). -/
def IxOk : Option AddrIndex → Prop
  | none => True
  | some ⟨x, _⟩ => x ≠ .rsp

/-- The REX.X bit of the operand. -/
def ixX : Option AddrIndex → Bool
  | none => false
  | some ⟨x, _⟩ => decide (8 ≤ Enc.regNum x)

/-- Kraken's address of `[b + ix + e]` at address size 64. -/
def krAddrIx [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
    (p : Std.Rco Int64) : BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W64⟩ ⟨some (.reg b), ix, e⟩ regs p).zeroExtend 64

theorem enc_ashape_ix {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr}
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    IxOk ix ∧ n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX ix) (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex =
        some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L a (pre ++ rx ++ opc) rc.num b ix e T bs := by
  cases ix with
  | none => exact ⟨trivial, enc_ashape (memMod_bd _ _ _) hop he⟩
  | some ai =>
    obtain ⟨x, s⟩ := ai
    by_cases hx : x = .rsp
    · subst hx; simp [Enc.encode, hop, Enc.memMod] at he
    · exact ⟨hx, enc_ashape (memMod_bi _ _ _ _ _ hx) hop he⟩

variable [SailChoice]

/-- The decoded operand of a ModRM memory form after the prefix and opcode bytes `P`: ModRM
`reg` field `rg`, `rm` field `rmv`, `s` SIB bytes (value `sb`), effective address `ea` and `n`
displacement bytes. -/
def OpAt (σ : XState) (pc : BitVec 64) (P : List UInt8) (rg rmv : Nat) (rx : BitVec 8)
    (T bs : List UInt8) (ea : BitVec 64) : Prop :=
  ∃ md s n sb, md < 3 ∧ n ≤ 4 ∧
    σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg rmv).toBitVec ∧
    ((s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb)) ∧
    _get_modr_m_mod (Enc.modrm md rg rmv).toBitVec ≠ 3#2 ∧
    (_get_modr_m_mod (Enc.modrm md rg rmv).toBitVec = 0#2 →
      _get_modr_m_r_m (Enc.modrm md rg rmv).toBitVec ≠ 5#3) ∧
    _get_modr_m_reg (Enc.modrm md rg rmv).toBitVec = BitVec.ofNat 3 rg ∧
    bs.length = P.length + 1 + s + n + T.length ∧
    ∀ M, M = P.length + 1 + s →
    (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
      rx (_get_modr_m_r_m (Enc.modrm md rg rmv).toBitVec)
      (_get_modr_m_mod (Enc.modrm md rg rmv).toBitVec) sb 0#3).run σ = .ok (ea, (n : Int)) σ

theorem operand_bi {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat}
    {b x : Reg64} {sc : Width} {e : ConstExpr} {T bs : List UInt8}
    (hsh : AShape L a P rg b (some ⟨x, sc⟩) e T bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8)
    (hB : logbitp_bits 0 rx = decide (8 ≤ Enc.regNum b))
    (hX : logbitp_bits 1 rx = decide (8 ≤ Enc.regNum x)) (hx : x ≠ .rsp)
    {base idx : BitVec 64} (hbase : gprGet? σ.regs b = some base)
    (hidx : gprGet? σ.regs x = some idx) :
    OpAt σ pc P rg (rmB b (some ⟨x, sc⟩)) rx T bs
      (base + (idx <<< Enc.scaleBits sc) +
        (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toBitVec) := by
  have hrb := regIdx_bit (k := 0#2) b hB
  have hrx := regIdx_bit (k := 1#2) x hX
  have hs : CShape L a P rg 4 [sibIdx sc x b] (Enc.regNum b % 8 ≠ 5) e T bs := hsh
  obtain ⟨hsb, hsi, hss⟩ := sibIdx_fields sc x b
  obtain ⟨md, n, hmd, hn, hm, hs1, hmod3, hrm4, hl, hea⟩ := operand_sib h hrip hs hb hc rx
    (fun h5 => by
      rw [hsb]; intro e; apply h5; have := congrArg BitVec.toNat e; simp at this; omega)
    (by rw [hsb, hrb.1]; exact hbase)
    (Or.inr ⟨by rw [hsi, hrx.2]; exact regIdx_x_ne x hx, by rw [hsi, hrx.1]; exact hidx⟩)
  refine ⟨md, 1, n, _, hmd, hn, hm, Or.inr ⟨rfl, ?_, hs1⟩, hmod3,
    fun _ => by simp [rmB, hrm4], (modrm_fields md rg 4 (by omega) (by decide)).2.1, hl, ?_⟩
  · have : (_get_modr_m_mod (Enc.modrm md rg 4).toBitVec == 3#2) = false := by simpa using hmod3
    simp [rmB, x86_decode_sib_p, hrm4, this]
  · intro M hM; subst hM
    simp only [rmB]
    rw [show P.length + 1 + 1 = P.length + 2 by omega, hea, hss]

theorem operand_ix {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat}
    {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {T bs : List UInt8}
    (hsh : AShape L a P rg b ix e T bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8)
    (hB : logbitp_bits 0 rx = decide (8 ≤ Enc.regNum b)) (hX : logbitp_bits 1 rx = ixX ix)
    (hok : IxOk ix) {kr : Reg64s} (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    OpAt σ pc P rg (rmB b ix) rx T bs
      (@krAddrIx L kr b ix e ⟨a, a + Int64.ofNat bs.length⟩) := by
  cases ix with
  | none =>
    rw [show @krAddrIx L kr b none e _ = @krAddr L kr b e _ from rfl, krAddr_eq]
    exact operand_bd h hrip hsh hb hc rx hB hX (hregs b)
  | some ai =>
    obtain ⟨x, sc⟩ := ai
    rw [show @krAddrIx L kr b (some ⟨x, sc⟩) e _ = @krAddrIdx L kr b x sc e _ from rfl,
      krAddrIdx_eq]
    exact operand_bi h hrip hsh hb hc rx hB hX hok (hregs b) (hregs x)

end KrakenRefinement.Sim.NarrowMem
