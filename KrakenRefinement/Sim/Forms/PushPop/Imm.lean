import KrakenRefinement.Sim.Forms.NarrowRI.Enc
import KrakenRefinement.Model.Forms.PushPop.PushI

/-!
# Round 4 stage P1: `push imm`, encoder shapes and immediate values

* `enc_pushi64`, `enc_pushi16`: the bytes `Enc.enc` emits for `push imm` at W64 (`6A ib`, the
  byte sign-extended, or `68 id`) and W16 (`66 6A ib` or `66 68 iw`), for every hint;
* `pushi64_val`, `pushi16_val`: the model's stored value (`x86_push_i`: the immediate read
  sign-extended, cut to 32 bits, then `loghead (8 * size)` of its signed value) is Kraken's
  immediate cut to the operand width.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.PushPop

/-! ## Values -/

theorem loghead_bits128_64 (z : Int) :
    (bits_of_int (loghead_int (ash_left_int 8 3) z) 128).setWidth 64 = BitVec.ofInt 64 z := by
  rw [show ash_left_int 8 3 = 64 from rfl, bits_of_int_eq]
  simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem loghead_bits128_16 (z : Int) :
    (bits_of_int (loghead_int (ash_left_int 2 3) z) 128).setWidth 16 = BitVec.ofInt 16 z := by
  rw [show ash_left_int 2 3 = 16 from rfl, bits_of_int_eq]
  simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

/-- At operand size 8: an immediate whose value `v` fits 32 signed bits is stored as
`ofInt 64 v`. -/
theorem pushi64_val {v : Int} (hv : Enc.inS 32 v) :
    (bits_of_int (loghead_int (ash_left_int 8 3)
      (Sail.BitVec.truncate (BitVec.ofInt 64 v) 32).toInt) 128).setWidth 64 = BitVec.ofInt 64 v := by
  rw [loghead_bits128_64]
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hv' : -2147483648 ≤ v ∧ v < 2147483648 := by simpa using hv
  have : (Sail.BitVec.truncate (BitVec.ofInt 64 v) 32).toInt = v := by
    rw [show Sail.BitVec.truncate (BitVec.ofInt 64 v) 32 = BitVec.ofInt 32 v by
      apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate, BitVec.toNat_ofInt]; omega]
    rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> simp <;> omega
  rw [this]

/-- At operand size 2 the stored value is the low 16 bits of the 64-bit read. -/
theorem pushi16_val (V : BitVec 64) :
    (bits_of_int (loghead_int (ash_left_int 2 3) (Sail.BitVec.truncate V 32).toInt) 128
      ).setWidth 16 = V.setWidth 16 := by
  rw [loghead_bits128_16]
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.truncate, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofInt]
  simp only [Int.bmod]
  split <;> omega

theorem setWidth16_ofInt64 (z : Int) : (BitVec.ofInt 64 z).setWidth 16 = BitVec.ofInt 16 z := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]
  omega

/-- A 16-bit read, sign-extended to 64 bits, keeps its low 16 bits. -/
theorem signExtend_setWidth16 (x : BitVec 16) : (x.signExtend 64).setWidth 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_signExtend, hi]
  omega

/-- The byte form `66 6A ib`: the byte sign-extended to 64 bits has the low 16 bits of `v`
whenever `v` is a signed byte or in `[2^16 - 128, 2^16)`. -/
theorem signExtend_byte16 {v : Int}
    (hv : (Enc.inS 8 v || (2 ^ 16 - 128 ≤ v && v < 2 ^ 16)) = true) :
    ((BitVec.ofInt 8 v).signExtend 64).setWidth 16 = BitVec.ofInt 16 v := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with hv | ⟨h1, h2⟩
  · rw [signExtend_ofInt (by decide) (by decide) hv, setWidth16_ofInt64]
  · have e8 : BitVec.ofInt 8 v = BitVec.ofInt 8 (v - 65536) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
    have hin : Enc.inS 8 (v - 65536) = true := by
      simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> simp <;> omega
    rw [e8, signExtend_ofInt (by decide) (by decide) hin, setWidth16_ofInt64]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]

/-! ## Encoder -/

theorem forms_pushi64 (aw : Width) (h : Enc.Hint) (e : ConstExpr) :
    Enc.operationForms aw h (Operation.push (w := .W64) (.imm e)) =
      Enc.immChoice h.imm (some [Enc.lits [0x6a] ++ [Enc.immS8 .W64 e]])
        (some [Enc.lits [0x68] ++ [.num e 4 (Enc.inS 32)]]) := rfl

theorem forms_pushi16 (aw : Width) (h : Enc.Hint) (e : ConstExpr) :
    Enc.operationForms aw h (Operation.push (w := .W16) (.imm e)) =
      Enc.immChoice h.imm (some [Enc.lits [0x66, 0x6a] ++ [Enc.immS8 .W16 e]])
        (some [Enc.lits [0x66, 0x68] ++ [Enc.immFull .W16 e]]) := rfl

/-- The encoder's bytes of `push imm` at W64: `6A ib` (the byte sign-extended) or `68 id`. -/
theorem enc_pushi64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W64 (.push (.imm e))) = some bs) :
    (bs = [0x6a] ++ Enc.leBytes (immV L a bs e) 1 ∧ Enc.inS 8 (immV L a bs e) = true) ∨
    (bs = [0x68] ++ Enc.leBytes (immV L a bs e) 4 ∧ Enc.inS 32 (immV L a bs e) = true) := by
  simp only [Enc.encode, Enc.encodeAt, forms_pushi64] at he
  cases hch : Enc.immChoice h.imm (some [Enc.lits [0x6a] ++ [Enc.immS8 .W64 e]])
      (some [Enc.lits [0x68] ++ [.num e 4 (Enc.inS 32)]]) with
  | none => simp [hch] at he
  | some cs =>
    simp only [hch, Option.bind_eq_bind, Option.bind_some] at he
    split at he
    · rename_i bs' hff
      split at he
      · cases he
        obtain ⟨c, hc, hres⟩ := firstFit_mem hff
        rcases immChoice_mem hch hc with hc | hc <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;> subst hc
        · obtain ⟨hb, hok⟩ := resolve_imm hres
          exact .inl ⟨hb, by
            simpa [Enc.immS8, show (Width.W64 != Width.W64) = false from rfl] using hok⟩
        · obtain ⟨hb, hok⟩ := resolve_imm hres
          exact .inr ⟨hb, hok⟩
      · cases he
    · cases he

/-- The encoder's bytes of `push imm` at W16: `66 6A ib` or `66 68 iw`. -/
theorem enc_pushi16 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W16 (.push (.imm e))) = some bs) :
    (bs = [0x66, 0x6a] ++ Enc.leBytes (immV L a bs e) 1 ∧
      (Enc.inS 8 (immV L a bs e) || (2 ^ 16 - 128 ≤ immV L a bs e && immV L a bs e < 2 ^ 16)) =
        true) ∨
    (bs = [0x66, 0x68] ++ Enc.leBytes (immV L a bs e) 2 ∧ Enc.inSU 16 (immV L a bs e) = true) := by
  simp only [Enc.encode, Enc.encodeAt, forms_pushi16] at he
  cases hch : Enc.immChoice h.imm (some [Enc.lits [0x66, 0x6a] ++ [Enc.immS8 .W16 e]])
      (some [Enc.lits [0x66, 0x68] ++ [Enc.immFull .W16 e]]) with
  | none => simp [hch] at he
  | some cs =>
    simp only [hch, Option.bind_eq_bind, Option.bind_some] at he
    split at he
    · rename_i bs' hff
      split at he
      · cases he
        obtain ⟨c, hc, hres⟩ := firstFit_mem hff
        rcases immChoice_mem hch hc with hc | hc <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;> subst hc
        · obtain ⟨hb, hok⟩ := resolve_imm hres
          exact .inl ⟨hb, by
            simpa [Enc.immS8, Width.bits, show (Width.W16 != Width.W64) = true from rfl] using hok⟩
        · obtain ⟨hb, hok⟩ := resolve_imm (ok := Enc.inSU 16) hres
          exact .inr ⟨hb, hok⟩
      · cases he
    · cases he

end KrakenRefinement.Sim.PushPop
