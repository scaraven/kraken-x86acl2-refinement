import KrakenRefinement.Model.Monad

/-!
# General-purpose registers by encoded index (DESIGN §6.3, strategy point 2)

The model reads GPR number `i` (x86 encoding order: rax rcx rdx rbx rsp rbp rsi rdi r8..r15)
through a 16-way `match`. `regOfIdx` names that register as a Kraken `Reg64`; `rgfi_run` and
`write_rgfi_run` are proved once by a 16-way split, so step proofs never split on registers.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

/-- Kraken's name for model GPR number `i`. -/
def regOfIdx (i : BitVec 4) : Reg64 :=
  match i.toNat with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13 | 14 => .r14
  | _ => .r15

/-- Write GPR `r` of a model register file. Stated per constructor, like `gprGet?`. -/
def gprSet (m : Std.ExtDHashMap Register RegisterType) : Reg64 → BitVec 64 →
    Std.ExtDHashMap Register RegisterType
  | .rax, v => m.insert .rax v | .rbx, v => m.insert .rbx v | .rcx, v => m.insert .rcx v
  | .rdx, v => m.insert .rdx v | .rsi, v => m.insert .rsi v | .rdi, v => m.insert .rdi v
  | .rsp, v => m.insert .rsp v | .rbp, v => m.insert .rbp v | .r8, v => m.insert .r8 v
  | .r9, v => m.insert .r9 v | .r10, v => m.insert .r10 v | .r11, v => m.insert .r11 v
  | .r12, v => m.insert .r12 v | .r13, v => m.insert .r13 v | .r14, v => m.insert .r14 v
  | .r15, v => m.insert .r15 v

theorem gprGet?_gprSet_self (m : Std.ExtDHashMap Register RegisterType) (r : Reg64)
    (v : BitVec 64) :
    gprGet? (gprSet m r v) r = some v := by
  cases r <;> simp [gprSet, gprGet?]

theorem gprGet?_gprSet_ne (m : Std.ExtDHashMap Register RegisterType) {r q : Reg64} (v : BitVec 64)
    (h : r ≠ q) : gprGet? (gprSet m r v) q = gprGet? m q := by
  cases r <;> cases q <;> first | exact absurd rfl h | simp [gprSet, gprGet?, get?_insert_ne]

/-- A GPR write leaves every other register key alone. -/
theorem get?_gprSet_ne_gpr (m : Std.ExtDHashMap Register RegisterType) (r : Reg64) (v : BitVec 64)
    {k : Register} (hk : k ≠ gpr r) : (gprSet m r v).get? k = m.get? k := by
  cases r <;> exact get?_insert_ne (Ne.symm hk)

/-- Registers that are not GPRs are untouched by a GPR write. -/
theorem get?_gprSet_of_not_gpr (m : Std.ExtDHashMap Register RegisterType) (r : Reg64)
    (v : BitVec 64) {k : Register} (hk : ∀ q, gpr q ≠ k) : (gprSet m r v).get? k = m.get? k :=
  get?_gprSet_ne_gpr m r v (Ne.symm (hk r))

/-- Reading a GPR through a write to a non-GPR key (`rflags`, `rip`, ...), for a symbolic `q`. -/
theorem gprGet?_insert_of_not_gpr (m : Std.ExtDHashMap Register RegisterType) {k : Register}
    (v : RegisterType k) (hk : ∀ q, gpr q ≠ k) (q : Reg64) :
    gprGet? (m.insert k v) q = gprGet? m q := by
  have := hk q
  cases q <;> exact get?_insert_ne (Ne.symm this)

theorem gpr_ne_of_not_tracked {k : Register} (hk : ¬ Tracked k) (q : Reg64) : gpr q ≠ k := by
  rintro rfl; cases q <;> simp [gpr, tracked] at hk

/-- The 16 values of a 4-bit vector. -/
theorem bv4_cases (i : BitVec 4) : i = 0#4 ∨ i = 1#4 ∨ i = 2#4 ∨ i = 3#4 ∨ i = 4#4 ∨ i = 5#4 ∨
    i = 6#4 ∨ i = 7#4 ∨ i = 8#4 ∨ i = 9#4 ∨ i = 10#4 ∨ i = 11#4 ∨ i = 12#4 ∨ i = 13#4 ∨
    i = 14#4 ∨ i = 15#4 := by
  bv_omega

variable [SailChoice]

theorem rgfi_run (i : BitVec 4) (σ : XState) :
    (rgfi (BitVec.toNatInt i)).run σ =
      match gprGet? σ.regs (regOfIdx i) with
      | some v => .ok v σ
      | none => .error .Unreachable σ := by
  rcases bv4_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
  · simp +decide only [rgfi, read_gpr, run_bind, BitVec.toNatInt,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Int.ofNat_eq_natCast, Int.toNat_natCast,
      decide_true, Bool.and_self, assert_true_run, regOfIdx, gprGet?]
    erw [readReg_run']
    generalize σ.regs.get? _ = o
    cases o <;> rfl

theorem write_rgfi_run (i : BitVec 4) (v : BitVec 64) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rgfi (BitVec.toNatInt i) v).run σ = .ok ()
        { σ with regs := gprSet σ.regs (regOfIdx i) v } := by
  rcases bv4_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
  · simp +decide only [write_rgfi, write_gpr, run_bind, BitVec.toNatInt,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Int.ofNat_eq_natCast, Int.toNat_natCast,
      decide_true, Bool.and_self, assert_true_run, regOfIdx, gprSet, regval_into_reg, writeReg_run]
    erw [readReg_run (r := .log_register_writes) (by rw [get?_insert_ne (by decide)]; exact hlog)]
    rfl

end KrakenRefinement.Model
