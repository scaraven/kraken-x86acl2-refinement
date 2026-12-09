import KrakenRefinement.Sim.Forms.NarrowMem.OperandIx

/-!
# Address size 32, encoder and Kraken side (EXTEND-ABC §3.4, B-3)

At address size 32 the encoder emits `67`, then the same bytes as at address size 64 except that
the displacement is chosen by its value modulo `2^32`, taken as a signed 32-bit number
(`Enc.dispVal .W32`). Kraken computes the address modulo `2^32` and zero-extends it.

The lemmas here reduce both to the address-64 library, so that every address-64 operand lemma
(`operand_ix`, `operand_bd`, `operand_sib`) applies unchanged:

* `dispE v`: the literal displacement `dispVal .W32 v`; `AShape` of the operand with `dispE v` in
  place of `e` is exactly the shape the encoder emits at address size 32;
* `enc_ashape_ix32`: `enc_ashape_ix` at address size 32: the bytes are
  `67 ++ pre ++ REX ++ opc ++ ModRM [SIB] [disp] tail`, the `AShape` of the operand with `dispE`;
* `krAddrIx32`: Kraken's address at address size 32;
* `krAddrIx32_eq`: it is the address-64 address with `dispE`, truncated to 32 bits and
  zero-extended (`krAddrIx_dispE`: the displacement substitution changes nothing modulo `2^32`).

Stage E6's address-32 string forms have no ModRM operand and need only `krAddrIx32`-style facts
for `rsi`/`rdi`; the shape lemmas here serve the ModRM forms.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Model KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Addr32

/-- The displacement as a literal of its address-size-32 value `dispVal .W32 v`. -/
def dispE (v : Int) : ConstExpr := .int64 (Int64.ofInt (Enc.dispVal .W32 v))

theorem dispVal32_range (v : Int) : -2^31 ≤ Enc.dispVal .W32 v ∧ Enc.dispVal .W32 v < 2^31 := by
  simp only [Enc.dispVal, ite_true]; split <;> omega

theorem dispVal32_emod (v : Int) : Enc.dispVal .W32 v % 2^32 = v % 2^32 := by
  simp only [Enc.dispVal, ite_true]; split <;> omega

theorem dispE_toInt [Labels] (v : Int) (p : Std.Rco Int64) :
    ((dispE v).interp! p).toInt = Enc.dispVal .W32 v := by
  have := dispVal32_range v
  simp only [dispE, ConstExpr.interp!, Int64.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega

theorem leBytes_dispVal32 (v : Int) {n : Nat} (hn : n ≤ 4) :
    Enc.leBytes (Enc.dispVal .W32 v) n = Enc.leBytes v n := by
  have h := dispVal32_emod v
  have : Enc.dispVal .W32 v % 2 ^ (8 * n) = v % 2 ^ (8 * n) := by
    have hd : (2:Int) ^ (8 * n) ∣ 2 ^ 32 := by
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    rw [← Int.emod_emod_of_dvd _ hd, h, Int.emod_emod_of_dvd _ hd]
  simp only [Enc.leBytes, this]

/-! ## The encoder at address size 32 -/

theorem ff_shape32 {L : Labels} {a : Int64} {H : List UInt8} {rg rm : Nat} {S : List UInt8}
    {ch : Enc.Choice} {z : Bool} {e : ConstExpr} {tl : List Enc.Piece} {bs : List UInt8}
    (hf : Enc.firstFit L a (((Enc.dispCands .W32 ch z e).map fun x =>
      Enc.Piece.lit (Enc.modrm x.1 rg rm) :: (Enc.lits S ++ x.2)).flatMap fun body =>
        [tl].map fun t => Enc.lits H ++ body ++ t) = some bs) :
    ∃ T, (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      let v := Enc.dispVal .W32 (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      (bs = H ++ Enc.modrm 0 rg rm :: (S ++ T) ∧ v = 0 ∧ z = true) ∨
      (bs = H ++ Enc.modrm 1 rg rm :: (S ++ (Enc.leBytes v 1 ++ T)) ∧ Enc.inS 8 v) ∨
      (bs = H ++ Enc.modrm 2 rg rm :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ Enc.inS 32 v) := by
  obtain ⟨c, hc, hr⟩ := firstFit_mem hf
  simp only [List.flatMap, List.map_cons, List.map_nil, List.mem_flatten, List.mem_map] at hc
  obtain ⟨_, ⟨body, ⟨x, hx, rfl⟩, rfl⟩, hc⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  obtain ⟨D, T, hD, hT, hbs⟩ := resolve_form hr
  refine ⟨T, hT, ?_⟩
  intro v
  have hnum : ∀ (k : Nat) (ok : Int → Bool), Option.map List.flatten
      (List.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩) [Enc.Piece.num e k ok]) = some D →
      D = Enc.leBytes (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt k ∧
        ok (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt = true := by
    intro k ok h
    simp only [List.mapM_cons, List.mapM_nil, pieceRes] at h
    split at h
    · simp at h; exact ⟨h.symm, by assumption⟩
    · simp at h
  simp only [Enc.dispCands] at hx
  cases ch <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals first
    | (rcases hx with (hx | hx) | hx | hx) | (rcases hx with hx | hx | hx) | skip
  all_goals first
    | (split at hx <;> simp at hx) | skip
  all_goals try subst hx
  all_goals simp only at hD hbs
  all_goals first
    | (obtain ⟨rfl, h0⟩ := hnum 0 _ hD
       exact Or.inl ⟨by simpa [Enc.leBytes] using hbs, by simpa using h0, by assumption⟩)
    | (obtain ⟨rfl, h8⟩ := hnum 1 _ hD
       exact Or.inr (Or.inl ⟨by rw [hbs, leBytes_dispVal32 _ (by omega)],
         by simpa [Enc.dispFits] using h8⟩))
    | (obtain ⟨rfl, h32⟩ := hnum 4 _ hD
       exact Or.inr (Or.inr ⟨by rw [hbs, leBytes_dispVal32 _ (by omega)],
         by simpa [Enc.dispFits] using h32⟩))

theorem memMod32_bd (ch : Enc.Choice) (b : Reg64) (e : ConstExpr) :
    Enc.memMod .W32 ch ⟨some (.reg b), none, e⟩ =
      some (Enc.Mod.mk false (decide (8 ≤ Enc.regNum b)) false false [0x67]
        fun reg => (Enc.dispCands .W32 ch (Enc.regNum b % 8 != 5) e).map fun x =>
          Enc.Piece.lit (Enc.modrm x.1 reg (rmB b none)) :: (Enc.lits (sibB b none) ++ x.2)) := by
  simp only [Enc.memMod, rmB, sibB, rmOf, sibOf]
  by_cases h4 : Enc.regNum b % 8 = 4 <;> simp [h4, Enc.lits]

theorem memMod32_bi (ch : Enc.Choice) (b x : Reg64) (s : Width) (e : ConstExpr) (hx : x ≠ .rsp) :
    Enc.memMod .W32 ch ⟨some (.reg b), some ⟨x, s⟩, e⟩ =
      some (Enc.Mod.mk (decide (8 ≤ Enc.regNum x)) (decide (8 ≤ Enc.regNum b)) false false [0x67]
        fun reg => (Enc.dispCands .W32 ch (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 reg (rmB b (some ⟨x, s⟩))) ::
          (Enc.lits (sibB b (some ⟨x, s⟩)) ++ y.2)) := by
  simp [Enc.memMod, rmB, sibB, sibIdx, hx, Enc.lits]

theorem enc_ashape32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {X : Bool}
    (hm : Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ =
      some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [0x67] fun reg =>
        (Enc.dispCands .W32 h.disp (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 reg (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)))
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex =
        some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num b ix
        (dispE (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs := by
  simp only [Enc.encode, hop, hm] at he
  cases hr : Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex
    with
  | none =>
    simp [Enc.withModRM, hr] at he
  | some rx =>
    simp only [Enc.withModRM, hr, Bool.or_false, Option.bind_eq_bind, Option.bind_some] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · rename_i hl
        cases he
        refine ⟨hl.symm, rx, ?_⟩
        obtain ⟨T, hT, hc⟩ := ff_shape32 (H := [0x67] ++ pre ++ rx ++ opc) hbs'
        refine ⟨T, rfl, hT, ?_⟩
        unfold AShape CShape
        simp only [dispE_toInt]
        rcases hc with ⟨h1, h2, h3⟩ | hc | hc
        · exact Or.inl ⟨h1, h2, by simpa using h3⟩
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr hc)
      · cases he
    · cases he

/-- `enc_ashape32` for either operand (an `rsp` index has no encoding). -/
theorem enc_ashape_ix32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr}
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W32 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    IxOk ix ∧ n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX ix) (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex =
        some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num b ix
        (dispE (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs := by
  cases ix with
  | none => exact ⟨trivial, enc_ashape32 (memMod32_bd _ _ _) hop he⟩
  | some ai =>
    obtain ⟨x, s⟩ := ai
    by_cases hx : x = .rsp
    · subst hx; simp [Enc.encode, hop, Enc.memMod] at he
    · exact ⟨hx, enc_ashape32 (memMod32_bi _ _ _ _ _ hx) hop he⟩

/-! ## Kraken's address at address size 32 -/

/-- Kraken's address of `[b + ix + e]` at address size 32, zero-extended to 64 bits. -/
def krAddrIx32 [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
    (p : Std.Rco Int64) : BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W32⟩ ⟨some (.reg b), ix, e⟩ regs p).zeroExtend 64

theorem setWidth32_ofInt (z : Int) : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem ofInt32_toInt (r : BitVec 64) : BitVec.ofInt 32 r.toInt = r.setWidth 32 := by
  rw [← setWidth32_ofInt, BitVec.ofInt_toInt]

theorem krAddrIx32_trunc [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (p : Std.Rco Int64) :
    krAddrIx32 regs b ix e p = ((krAddrIx regs b ix e p).setWidth 32).setWidth 64 := by
  simp only [krAddrIx32, krAddrIx, AddrExpr.interp, BitVec.toAddressSize, BitVec.signed,
    BitVec.take, Width.bits, BitVec.zeroExtend_eq_setWidth]
  have hx : ∀ r : BitVec 64, BitVec.extractLsb' 0 32 r = r.setWidth 32 := by
    intro r; apply BitVec.eq_of_toNat_eq; simp
  congr 1
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), setWidth32_ofInt]
  cases ix with
  | none =>
    simp only [Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt32_toInt]
    simp [hx]
  | some ai =>
    obtain ⟨x, s⟩ := ai
    simp only [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, ofInt32_toInt]
    simp [hx]

theorem krAddrIx_dispE [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (p q : Std.Rco Int64) :
    (krAddrIx regs b ix (dispE (e.interp! p).toInt) q).setWidth 32 =
      (krAddrIx regs b ix e p).setWidth 32 := by
  have hd := dispVal32_emod (e.interp! p).toInt
  have he : BitVec.ofInt 32 ((dispE (e.interp! p).toInt).interp! q).toInt =
      BitVec.ofInt 32 (e.interp! p).toInt := by
    rw [dispE_toInt]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; omega
  simp only [krAddrIx, AddrExpr.interp, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]
  simp only [Width.bits, setWidth32_ofInt]
  cases ix with
  | none => simp only [Int.add_zero, BitVec.ofInt_add, he]
  | some ai => simp only [BitVec.ofInt_add, he]

/-- Kraken's address-32 address is the truncated address-64 address with the substituted
displacement `dispE`, over any range `q` for the literal. -/
theorem krAddrIx32_eq [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (p q : Std.Rco Int64) :
    krAddrIx32 regs b ix e p =
      ((krAddrIx regs b ix (dispE (e.interp! p).toInt) q).setWidth 32).setWidth 64 := by
  rw [krAddrIx32_trunc, krAddrIx_dispE]

end KrakenRefinement.Sim.Addr32
