import KrakenRefinement.Sim.Forms.Narrow.Enc

/-!
# Stage E11 (`NarrowRI`): Kraken's side of `op r, imm` at widths 8 and 16

* `NarrowRI o w`: `op d, imm` with `op` one of `add or and sub xor cmp test` (`BOp`, stage E8) and
  `d` any register of width `w` = 8 (`al`..`r15b` and `ah ch dh bh`) or 16.
* `immK k n e`: Kraken's immediate of the instruction at directive `k`, truncated to `n` bits.
* `bop_imm_instrEffect`: Kraken's step of `op d, imm` is E8's `bopNext` with the immediate as the
  source value, for every value of the undefined AF (logical operations).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Sim.Narrow

/-- `op d, imm` on a register of width `w`. -/
def NarrowRI (o : BOp) (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d : Reg w) (e : ConstExpr), i = .regular aw w (o.mk (.reg d) (.imm e))

section Kraken
variable [Host]

/-- Kraken's immediate operand of instruction `k`, truncated to `n` bits. -/
abbrev immK (k : Nat) (n : Nat) (e : ConstExpr) : BitVec n :=
  (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate n

theorem bop_imm_instrEffect (k : Nat) (aw : Width) {w : Width} (o : BOp) (d : Reg w)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (o.mk (.reg d) (.imm e))) dat).All P ↔
      ∀ af : Bool, P (bopNext k o d (immK k w.bits e) af dat) := by
  cases o
  all_goals first | exact Iff.rfl | exact ⟨fun h _ => h, fun h => h false⟩

end Kraken

end KrakenRefinement.Sim.Narrow
