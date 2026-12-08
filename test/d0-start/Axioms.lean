import KrakenRefinement.Programs.Start

/-! Axiom audit for stage D0. Run: `lake env lean test/d0-start/Axioms.lean`.
Expected for every line: `[propext, Classical.choice, Quot.sound]` (or a subset). -/

open KrakenRefinement KrakenRefinement.Programs

/-- `rTotal` proves exactly `RTotalStatement` (no restatement). -/
example : ∀ E, RTotalStatement E := rTotal

#print axioms rTotal
#print axioms startMem_codeDisjoint
#print axioms startMem_canonical
#print axioms startMem_got_load
#print axioms startMem_load_got
#print axioms start_got
#print axioms start_pc
#print axioms start_addrOf
#print axioms startState_R
#print axioms start_R
#print axioms startMem_ret_load
