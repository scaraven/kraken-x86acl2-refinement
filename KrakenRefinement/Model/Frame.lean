import KrakenRefinement.Model.Regs

/-!
# Frame facts for the register files produced by the six step lemmas

Each step lemma states the post-state register file as a few `insert`/`gprSet` writes on the
pre-state file. These lemmas say every other key is unchanged; `ms_reg` and `fault_reg` are never
written (`not_written_ms_fault`), so a `UserMode64` pre-state keeps both clear.
-/

open Sail Out

namespace KrakenRefinement.Model

abbrev RegFile := Std.ExtDHashMap Register RegisterType

/-- add (dst GPR, rflags, rip). -/
theorem frame_gpr_flags_rip (m : RegFile) (d : Reg64) (v : BitVec 64) (fl : RegisterType .rflags)
    (r : RegisterType .rip) {k : Register} (hd : k ≠ gpr d) (hf : k ≠ .rflags) (hr : k ≠ .rip) :
    (((gprSet m d v).insert .rflags fl).insert .rip r).get? k = m.get? k := by
  rw [get?_insert_ne (Ne.symm hr), get?_insert_ne (Ne.symm hf), get?_gprSet_ne_gpr _ _ _ hd]

/-- mov load and ret (dst GPR or rsp, rip). -/
theorem frame_gpr_rip (m : RegFile) (d : Reg64) (v : BitVec 64) (r : RegisterType .rip)
    {k : Register} (hd : k ≠ gpr d) (hr : k ≠ .rip) :
    ((gprSet m d v).insert .rip r).get? k = m.get? k := by
  rw [get?_insert_ne (Ne.symm hr), get?_gprSet_ne_gpr _ _ _ hd]

/-- call (rip, then rsp). -/
theorem frame_rip_gpr (m : RegFile) (d : Reg64) (v : BitVec 64) (r : RegisterType .rip)
    {k : Register} (hd : k ≠ gpr d) (hr : k ≠ .rip) :
    (gprSet (m.insert .rip r) d v).get? k = m.get? k := by
  rw [get?_gprSet_ne_gpr _ _ _ hd, get?_insert_ne (Ne.symm hr)]

/-- mov store and jcc (rip only). -/
theorem frame_rip (m : RegFile) (r : RegisterType .rip) {k : Register} (hr : k ≠ .rip) :
    (m.insert .rip r).get? k = m.get? k :=
  get?_insert_ne (Ne.symm hr)

/-- `ms_reg` and `fault_reg` are neither a GPR, `rflags` nor `rip`, so every frame lemma above
applies to them. -/
theorem not_written_ms_fault (q : Reg64) :
    (Register.ms_reg ≠ gpr q ∧ Register.ms_reg ≠ .rflags ∧ Register.ms_reg ≠ .rip) ∧
    (Register.fault_reg ≠ gpr q ∧ Register.fault_reg ≠ .rflags ∧ Register.fault_reg ≠ .rip) := by
  cases q <;> decide

end KrakenRefinement.Model
