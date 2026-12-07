import KrakenRefinement.Model.Forms.MemAlu.Core

/-!
# Stage C2, batch B3 `MemAlu`: model side

`Model/Forms/MemAlu/Core.lean`: the E-G and G-E ALU handlers with a memory operand at size 8
(`alu_eg_mem_run`, read-modify-write; `alu_ge_mem_run`) and `lea` at size 8 (`lea_mem_run`),
each after the decode, for base+disp and base+index operands with or without a SIB byte.
-/
