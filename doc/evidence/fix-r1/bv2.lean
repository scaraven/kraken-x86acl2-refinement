import Std.Tactic.BVDecide
theorem t2 (x y : BitVec 16) : (x + y) * 3 = x * 3 + y * 3 := by bv_decide
#print axioms t2
theorem t3 (x y : BitVec 32) : (x ^^^ y) ^^^ y = x ∧ (x + y) - y = x := by bv_decide
#print axioms t3
