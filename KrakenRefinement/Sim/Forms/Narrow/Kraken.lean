import KrakenRefinement.Sim.Forms.AluImm.Inc8
import KrakenRefinement.Sim.Forms.NarrowMem.Fields
import KrakenRefinement.Model.Forms.Narrow.Regs

/-!
# Stage E8 (`Narrow`): Kraken's side of the 8- and 16-bit register forms

* `BOp`: the seven binary operations of the batch (`add or and sub xor cmp test`), with their
  Kraken syntax (`BOp.mk`), the model's operation number (`BOp.n`), the encoder's `/digit`
  (`BOp.digit`), whether the destination is written (`BOp.writes`), the result (`BOp.res`) and
  Kraken's status flags (`BOp.kst`), all as functions of the destination value `x` and the source
  value `y`. `bop_reg_instrEffect` and `bop_imm_instrEffect` state Kraken's step for every
  operation at once: for each value `af` of the undefined AF (logical operations; the others do
  not depend on it), the next state.
* Narrow registers: Kraken's read of `r : Reg w` at `w = W8, W16` is bits `offset ..` of the
  base register (`get_narrow`, the model's reads `rgfi_size 1/2`), and Kraken's write replaces
  those bits of the base register (`set_narrow`: `Reg64s.set` is `set64` of the base register
  with `nmerge`, which equals the model's `mergeLow8`, `mergeHigh8`, `mergeLow16`).
* `status_from_result16`: Kraken's `from_result` on a 16-bit value, PF in the model's form.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow

namespace KrakenRefinement.Sim.Narrow

/-- The binary operations of the batch. -/
inductive BOp | add | or | and | sub | xor | cmp | test
  deriving DecidableEq, Repr

/-- The Kraken operation `op dst, src`. -/
def BOp.mk {w : Width} : BOp → RegOrMem w → Operand w → Operation w
  | .add, d, s => .add d s
  | .or, d, s => .or d s
  | .and, d, s => .and d s
  | .sub, d, s => .sub d s
  | .xor, d, s => .xor d s
  | .cmp, d, s => .cmp d s
  | .test, d, s => .test d s

/-- The model's operation number (`gpr_arith_logic_spec`). -/
def BOp.n : BOp → Nat
  | .add => 0 | .or => 1 | .and => 3 | .sub => 4 | .xor => 5 | .cmp => 8 | .test => 7

/-- The ModRM `/digit` of the operation in the immediate group 1 (`80 81 83`), and the base
opcode `8 * digit` of the register forms. `test` has its own opcodes. -/
def BOp.digit : BOp → Nat
  | .add => 0 | .or => 1 | .and => 4 | .sub => 5 | .xor => 6 | .cmp => 7 | .test => 0

/-- The destination is written (not for `cmp`, `test`). -/
def BOp.writes : BOp → Bool
  | .cmp | .test => false
  | _ => true

/-- The result, from the destination value `x` and the source value `y`, in Kraken's operand
order (`add` computes `src + dst`). -/
def BOp.res {k : Nat} : BOp → BitVec k → BitVec k → BitVec k
  | .add, x, y => y + x
  | .or, x, y => x ||| y
  | .and, x, y => x &&& y
  | .sub, x, y => x - y
  | .xor, x, y => x ^^^ y
  | .cmp, x, y => x - y
  | .test, x, y => x &&& y

/-- Kraken's status flags after the operation, with `af` the value of an undefined AF. -/
def BOp.kst {k : Nat} : BOp → BitVec k → BitVec k → Bool → StatusFlags
  | .add, x, y, _ => .from_result (y + x) {
      cf := (y + x).unsigned != y.unsigned + x.unsigned
      af := ((y + x).take 4).unsigned != (y.take 4).unsigned + (x.take 4).unsigned,
      of := (y + x).signed != y.signed + x.signed }
  | .sub, x, y, _ => .from_result (x - y) {
      cf := (x - y).unsigned != x.unsigned - y.unsigned
      af := ((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned,
      of := (x - y).signed != x.signed - y.signed }
  | .cmp, x, y, _ => .from_result (x - y) {
      cf := (x - y).unsigned != x.unsigned - y.unsigned
      af := ((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned,
      of := (x - y).signed != x.signed - y.signed }
  | .and, x, y, af => .from_result (x &&& y) { cf := false, of := false, af }
  | .or, x, y, af => .from_result (x ||| y) { cf := false, of := false, af }
  | .xor, x, y, af => .from_result (x ^^^ y) { cf := false, of := false, af }
  | .test, x, y, af => .from_result (x &&& y) { cf := false, af, of := false }

section Kraken
variable [Host]

/-- Kraken's successor of `op d, src` at directive `k`, with destination value `x`, source value
`y` and AF value `af`. -/
def bopNext {w : Width} (k : Nat) (o : BOp) (d : Reg w) (y : BitVec w.bits) (af : Bool)
    (dat : MachineData) : MachineState :=
  ⟨{ dat with
      status := o.kst (dat.regs.get d) y af
      regs := if o.writes then dat.regs.set d (o.res (dat.regs.get d) y) else dat.regs },
    Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

theorem bop_reg_instrEffect (k : Nat) (aw : Width) {w : Width} (o : BOp) (d r : Reg w)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (o.mk (.reg d) (.regOrMem (.reg r)))) dat).All P ↔
      ∀ af : Bool, P (bopNext k o d (dat.regs.get r) af dat) := by
  cases o
  all_goals first | exact Iff.rfl | exact ⟨fun h _ => h, fun h => h false⟩

/-- Kraken's immediate operand of instruction `k`, truncated to `n` bits. -/
abbrev immK (k : Nat) (n : Nat) (e : ConstExpr) : BitVec n :=
  (e.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate n

theorem bop_imm_instrEffect (k : Nat) (aw : Width) {w : Width} (o : BOp) (d : Reg w)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (o.mk (.reg d) (.imm e))) dat).All P ↔
      ∀ af : Bool, P (bopNext k o d (immK k w.bits e) af dat) := by
  cases o
  all_goals first | exact Iff.rfl | exact ⟨fun h _ => h, fun h => h false⟩

end Kraken

/-! ## Narrow registers -/

/-- The register widths of the batch. -/
def Narrow (w : Width) : Prop := w = .W8 ∨ w = .W16

/-- The base register's value after Kraken writes `v` to `r`. -/
def nmerge {w : Width} (m : Reg64s) (r : Reg w) (v : BitVec w.bits) : BitVec 64 :=
  (m.set r v).get64 r.base

theorem set_narrow {w : Width} (hw : Narrow w) (m : Reg64s) (r : Reg w) (v : BitVec w.bits) :
    m.set r v = m.set64 r.base (nmerge m r v) := by
  rcases hw with rfl | rfl <;> cases r <;>
    simp only [nmerge, Reg64s.set, Reg.base, get64_set64_self]

theorem nmerge_low8 (m : Reg64s) (b : Reg64) (v : BitVec 8) :
    nmerge m (.low b .W8) v = mergeLow8 (m.get64 b) v := by
  simp only [nmerge, Reg64s.set, Reg.base, get64_set64_self, mergeLow8_eq]

theorem nmerge_low16 (m : Reg64s) (b : Reg64) (v : BitVec 16) :
    nmerge m (.low b .W16) v = mergeLow16 (m.get64 b) v := by
  simp only [nmerge, Reg64s.set, Reg.base, get64_set64_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold BitVec.replaceLow BitVec.drop
  rw [BitVec.getLsbD_setWidth, show (BitVec.extractLsb' 16 (64 - 16) (m.get64 b)).append v =
    BitVec.extractLsb' 16 (64 - 16) (m.get64 b) ++ v from rfl, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  simp only [mergeLow16, changeSlice_bits, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true,
    Bool.true_and]
  have e15 : (((0 : Nat) : Int) + ((16 : Nat) : Int) - 1).toNat = 15 := by decide
  rw [e15]
  have hi' : i < 64 := hi
  by_cases h16 : i < 16
  · simp [h16, hi]
  · simp [h16, show 16 + (i - 16) = i by omega, show i - 16 < 64 - 16 by omega]

/-- The high-byte merge (`ah`..`bh`): Kraken writes `v ++ low byte` into the low 16 bits. -/
theorem mergeHigh8_eq (old : BitVec 64) (v : BitVec 8) :
    mergeHigh8 old v = old.replaceLow (BitVec.append v ((old.drop 0).take 8)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold BitVec.replaceLow BitVec.drop BitVec.take
  rw [BitVec.getLsbD_setWidth, show (BitVec.extractLsb' 16 (64 - 16) old).append
      (v.append (BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 (64 - 0) old))) =
    BitVec.extractLsb' 16 (64 - 16) old ++ (v ++ BitVec.extractLsb' 0 8
      (BitVec.extractLsb' 0 (64 - 0) old)) from rfl, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  simp only [mergeHigh8, changeSlice_bits, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true,
    Bool.true_and]
  have e15 : (((8 : Nat) : Int) + ((8 : Nat) : Int) - 1).toNat = 15 := by decide
  rw [e15]
  by_cases h16 : i < 16
  · by_cases h8 : i < 8
    · simp only [h16, h8, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
        Bool.or_false, BitVec.getLsbD_append, ↓reduceIte, BitVec.getLsbD_extractLsb',
        Nat.zero_add]
      simp
    · have h1 : i - 8 < 8 := by omega
      simp only [h16, h8, h1, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
        BitVec.getLsbD_append, ↓reduceIte, Bool.false_or, show i - 8 < 64 by omega,
        decide_false, Bool.not_false]
  · have h1 : ¬ i - 8 < 8 := by omega
    simp [h16, h1, show ¬ i < 8 by omega, show i - 16 < 48 by omega,
      show 16 + (i - 16) = i by omega]

theorem nmerge_high (m : Reg64s) (r : Reg .W8) (hr : r = .ah ∨ r = .ch ∨ r = .dh ∨ r = .bh)
    (v : BitVec 8) : nmerge m r v = mergeHigh8 (m.get64 r.base) v := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [nmerge, Reg64s.set, Reg.base, get64_set64_self, mergeHigh8_eq, Reg64s.get,
      Reg.offset] <;> rfl

theorem get_low16 (m : Reg64s) (r : Reg64) : m.get (.low r .W16) = (m.get64 r).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

theorem get_high (m : Reg64s) (r : Reg .W8) (hr : r = .ah ∨ r = .ch ∨ r = .dh ∨ r = .bh) :
    m.get r = (m.get64 r.base).extractLsb 15 8 := by
  rcases hr with rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_toNat_eq
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, BitVec.extractLsb]
    done

/-- Kraken's `from_result` on a 16-bit value, PF in the model's `bitCount` form. -/
theorem status_from_result16 (v : BitVec 16) (r : StatusFlags.from_result.Remaining) :
    StatusFlags.from_result v r =
      ⟨r.cf, bitCount (v.toNat % 256) % 2 == 0, r.af, v == 0, v.msb, r.of⟩ := by
  have e : (v.take 8) = ((v.setWidth 64).take 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.take, BitVec.extractLsb'_toNat]
  have hp : ((v.take 8).cpop_ % 2 == BitVec.zero _) = (bitCount (v.toNat % 256) % 2 == 0) := by
    rw [e, pf_eq]
    simp
  simp only [StatusFlags.from_result, hp]
  rfl

end KrakenRefinement.Sim.Narrow
