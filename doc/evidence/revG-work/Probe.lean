import KrakenRefinement.Statement
open KrakenRefinement
#check @refinement_of_stepSim
#check @rDetermines
#check @step1_conj
#check @eventually_step1C_of_inv
#check @Witness.leaf_eventually_step1C
#check @Witness.popRsp_step1C
#check @Witness.popRsp_intermediate_not_canonical
#check @userMode64_userState
#check @csAttr_eq
#check @MemSpec.memAgree
#check @MemSpec.getElem?_toDMem
#check @MemSpec.getElem?_toXMem
#check @memKey_inj
#print axioms refinement_of_stepSim
#print axioms rDetermines
#print axioms eventually_step1C_of_inv
#print axioms Witness.leaf_eventually_step1C
#print axioms Witness.popRsp_step1C
#print axioms userMode64_userState
#print axioms MemSpec.memAgree
#print axioms gprs_eq
#print axioms flags_eq
-- is PopToRsp decidable / does ProgIn hold for the leaf?
example : ¬ PopToRsp (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64)))) := by simp [PopToRsp, Reg.base]
example : PopToRsp (.regular .W64 .W64 (.pop (.reg (.low .rsp .W16)))) := by simp [PopToRsp, Reg.base]
