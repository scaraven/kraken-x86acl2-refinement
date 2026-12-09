import KrakenRefinement.Sim.Forms.Narrow.Unary
import KrakenRefinement.Sim.Forms.Unary2.Mul
import KrakenRefinement.Model.Forms.NarrowMul.Exec

/-!
# Stage S6 (`NarrowMul`), Kraken side: one-operand `mul`/`imul` at widths 8 and 16

`MOp` names the two operations. Kraken (`Semantics.lean`, `.mul`, `.imul1`) reads `al`/`ax` and the
source, then
* at width 8 writes the 16-bit product to `ax` (`setReg (.low .rax .W16)`);
* at width 16 writes the low half to `ax` and then the high half to `dx`;
CF = OF = "the product does not fit" (unsigned for `mul`, signed for `imul`); SF ZF AF PF are
`undefined` (∀). `nmul8_instrEffect` … state this by `Iff.rfl`. `krNMulCf8` … rewrite Kraken's
integer forms into the model's (`Model/Forms/NarrowMul/Exec.lean`).
-/

open KrakenRefinement.Model KrakenRefinement.Model.NarrowMul KrakenRefinement.Model.Unary2

namespace KrakenRefinement.Sim.NarrowMul

/-- The two one-operand multiplications. -/
inductive MOp | mul | imul
  deriving DecidableEq, Repr

/-- The Kraken operation. -/
def MOp.mk {w : Width} : MOp → RegOrMem w → Operation w
  | .mul, x => .mul x
  | .imul, x => .imul1 x

/-- The ModRM `/digit` (`F6`/`F7 /4`, `/5`). -/
def MOp.digit : MOp → Nat
  | .mul => 4 | .imul => 5

/-- `mul`/`imul r` on a register of width `w`. -/
def NarrowMul (o : MOp) (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d : Reg w), i = .regular aw w (o.mk (.reg d))

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg .W8) (d16 : Reg .W16) (dat : MachineData)
  (P : MachineState → Prop)

theorem mul8_instrEffect :
    (instrEffect k (.regular aw .W8 (MOp.mul.mk (.reg d))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
        regs := dat.regs.set (.low .rax .W16) (BitVec.ofInt 16
          ((dat.regs.get (.low .rax .W8)).unsigned * (dat.regs.get d).unsigned))
        status := { cf := (dat.regs.get (.low .rax .W8) * dat.regs.get d).unsigned !=
                      (dat.regs.get (.low .rax .W8)).unsigned * (dat.regs.get d).unsigned,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W8) * dat.regs.get d).unsigned !=
                      (dat.regs.get (.low .rax .W8)).unsigned * (dat.regs.get d).unsigned } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem imul8_instrEffect :
    (instrEffect k (.regular aw .W8 (MOp.imul.mk (.reg d))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
        regs := dat.regs.set (.low .rax .W16) (BitVec.ofInt 16
          ((dat.regs.get (.low .rax .W8)).toInt * (dat.regs.get d).toInt))
        status := { cf := (dat.regs.get (.low .rax .W8)).toInt * (dat.regs.get d).toInt !=
                      (BitVec.ofInt 8 ((dat.regs.get (.low .rax .W8)).toInt *
                        (dat.regs.get d).toInt)).toInt,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W8)).toInt * (dat.regs.get d).toInt !=
                      (BitVec.ofInt 8 ((dat.regs.get (.low .rax .W8)).toInt *
                        (dat.regs.get d).toInt)).toInt } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem mul16_instrEffect :
    (instrEffect k (.regular aw .W16 (MOp.mul.mk (.reg d16))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
        regs := (dat.regs.set (.low .rax .W16) (dat.regs.get (.low .rax .W16) * dat.regs.get d16)).set
          (.low .rdx .W16) (BitVec.ofInt 16
            (((dat.regs.get (.low .rax .W16)).unsigned * (dat.regs.get d16).unsigned) >>> 16))
        status := { cf := (dat.regs.get (.low .rax .W16) * dat.regs.get d16).unsigned !=
                      (dat.regs.get (.low .rax .W16)).unsigned * (dat.regs.get d16).unsigned,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W16) * dat.regs.get d16).unsigned !=
                      (dat.regs.get (.low .rax .W16)).unsigned * (dat.regs.get d16).unsigned } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem imul16_instrEffect :
    (instrEffect k (.regular aw .W16 (MOp.imul.mk (.reg d16))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
        regs := (dat.regs.set (.low .rax .W16) ((BitVec.ofInt 32
            ((dat.regs.get (.low .rax .W16)).toInt * (dat.regs.get d16).toInt)).take 16)).set
          (.low .rdx .W16) (((BitVec.ofInt 32 ((dat.regs.get (.low .rax .W16)).toInt *
            (dat.regs.get d16).toInt)).drop 16).setWidth 16)
        status := { cf := (dat.regs.get (.low .rax .W16)).toInt * (dat.regs.get d16).toInt !=
                      (BitVec.ofInt 16 ((dat.regs.get (.low .rax .W16)).toInt *
                        (dat.regs.get d16).toInt)).toInt,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W16)).toInt * (dat.regs.get d16).toInt !=
                      (BitVec.ofInt 16 ((dat.regs.get (.low .rax .W16)).toInt *
                        (dat.regs.get d16).toInt)).toInt } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-! ## Kraken's integer forms against the model's -/

theorem krNMulRes8 (a b : BitVec 8) :
    BitVec.ofInt 16 (a.unsigned * b.unsigned) =
      ((BitVec.ofNat 16 (a.toNat * b.toNat)).setWidth 64).setWidth 16 := by
  rw [BitVec.unsigned, BitVec.unsigned,
    show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp

theorem krNMulCf8 (a b : BitVec 8) :
    ((a * b).unsigned != a.unsigned * b.unsigned) =
      ((BitVec.ofNat 8 (a.toNat * b.toNat / 2 ^ 8)).setWidth 64 != 0) := by
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 16 := by
    calc a.toNat * b.toNat < 2 ^ 8 * 2 ^ 8 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 16 := by rw [← Nat.pow_add]
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_mul, BitVec.toNat_eq,
    BitVec.toNat_ofNat, BitVec.toNat_setWidth, show BitVec.toNat (0 : BitVec 64) = 0 from rfl]
  rw [show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by
    push_cast; rfl]
  generalize a.toNat * b.toNat = P at hp
  omega

theorem krNMulCf16 (a b : BitVec 16) :
    ((a * b).unsigned != a.unsigned * b.unsigned) =
      ((BitVec.ofNat 16 (a.toNat * b.toNat / 2 ^ 16)).setWidth 64 != 0) := by
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 32 := by
    calc a.toNat * b.toNat < 2 ^ 16 * 2 ^ 16 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 32 := by rw [← Nat.pow_add]
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_mul, BitVec.toNat_eq,
    BitVec.toNat_ofNat, BitVec.toNat_setWidth, show BitVec.toNat (0 : BitVec 64) = 0 from rfl]
  rw [show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by
    push_cast; rfl]
  generalize a.toNat * b.toNat = P at hp
  omega

theorem krNMulHi16 (a b : BitVec 16) :
    BitVec.ofInt 16 ((a.unsigned * b.unsigned) >>> 16) =
      ((BitVec.ofNat 16 (a.toNat * b.toNat / 2 ^ 16)).setWidth 64).setWidth 16 := by
  rw [BitVec.unsigned, BitVec.unsigned,
    show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by push_cast; rfl,
    Int.shiftRight_eq_div_pow, ← Int.natCast_ediv, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp

theorem krNMulLo16 (a b : BitVec 16) : a * b = ((a * b).setWidth 64).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofInt_mul_toInt8 (x y : BitVec 8) : BitVec.ofInt 8 (x.toInt * y.toInt) = x * y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem ofInt_mul_toInt16 (x y : BitVec 16) : BitVec.ofInt 16 (x.toInt * y.toInt) = x * y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem krNImulRes8 (a b : BitVec 8) :
    BitVec.ofInt 16 (a.toInt * b.toInt) =
      ((BitVec.ofInt 16 (a.toInt * b.toInt)).setWidth 64).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq; simp

theorem krNImulCf8 (a b : BitVec 8) :
    (a.toInt * b.toInt != (BitVec.ofInt 8 (a.toInt * b.toInt)).toInt) =
      ((a * b).toInt != a.toInt * b.toInt) := by
  rw [ofInt_mul_toInt8, bne_comm]

theorem krNImulCf16 (a b : BitVec 16) :
    (a.toInt * b.toInt != (BitVec.ofInt 16 (a.toInt * b.toInt)).toInt) =
      ((a * b).toInt != a.toInt * b.toInt) := by
  rw [ofInt_mul_toInt16, bne_comm]

theorem krNImulLo16 (a b : BitVec 16) :
    (BitVec.ofInt 32 (a.toInt * b.toInt)).take 16 = ((a * b).setWidth 64).setWidth 16 := by
  rw [← ofInt_mul_toInt16]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.take, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt,
    Nat.shiftRight_zero]
  omega

theorem krNImulHi16 (a b : BitVec 16) :
    ((BitVec.ofInt 32 (a.toInt * b.toInt)).drop 16).setWidth 16 =
      ((imulHi16 a b).setWidth 64).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.drop, imulHi16, BitVec.extractLsb'_toNat]

end KrakenRefinement.Sim.NarrowMul
