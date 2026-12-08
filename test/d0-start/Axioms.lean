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
#print axioms startMem_range
#print axioms six_byteAddr_lt
#print axioms startMem_buf
#print axioms startMem_args
#print axioms start_pc_host
#print axioms start_gotSlot
#print axioms start_gotLabel
#print axioms start_got_host
#print axioms start_ret

/-! Stage E1: `.rodata` in the start memory. -/
#print axioms keccakRC_eq_lfsr
#print axioms rodata_bytes_lt
#print axioms rodata_rc
#print axioms six_base
#print axioms six_head_noInstr
#print axioms six_byteAddr_ge
#print axioms startMem_lt
#print axioms startMem_getElem?_rodata
#print axioms startMem_rc_load
#print axioms startMem_load_rc
#print axioms rodata_label
#print axioms startKeccakF_rc0
