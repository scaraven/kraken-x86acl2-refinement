import NativeRustcX64.Code.Xmss
import KrakenRefinement.Sim.Lib.Classify
import KrakenRefinement.Sim.Forms.AluReg.Classify

/-!
# Batch B1 (`AluReg`): census count of `aluRegB` on the concrete leanXMSS programs

Kernel-checked (`decide +kernel`, no `native_decide`) counts of the instructions of leanVM's
eight elaborated x86-64 programs that `aluRegB` accepts. The expected per-program numbers are the
census rows the plan assigns to B1 (`doc/evidence/stageC-plan.md` section 2: `test r64,r64` 8,
`or`/`test`/`add r32,r32` 3+2+2, `mov r64,r64` 171, `mov r32,r32` 13, `cmovcc r64,r64` 9,
`imul r64,r64` 5), summed per program from `test/census/results/raw-llvm.tsv`; total 213.
The per-form theorems check each form's census row; `aluReg_disjoint` checks that no
instruction is already in `S_pilot ∨ S_lib7`.
-/

open KrakenRefinement.Sim.Classify NativeRustcX64
open KrakenRefinement.Sim.AluReg.Classify

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

def total (f : Instr → Bool) : Nat := (programs.map (countInstrs f)).sum

-- per program, in the order of `programs` (sum 213)
theorem aluReg_count :
    programs.map (countInstrs aluRegB) = [7, 6, 44, 65, 9, 7, 6, 69] := by
  decide +kernel

theorem aluReg_total : total aluRegB = 213 := by decide +kernel

-- per form, against the census rows
theorem testRR64_total : total testRR64B = 8 := by decide +kernel
theorem orRR32_total : total orRR32B = 3 := by decide +kernel
theorem testRR32_total : total testRR32B = 2 := by decide +kernel
theorem addRR32_total : total addRR32B = 2 := by decide +kernel
theorem movRR64_total : total movRR64B = 171 := by decide +kernel
theorem movRR32_total : total movRR32B = 13 := by decide +kernel
theorem cmov64_total : total cmov64B = 9 := by decide +kernel
theorem imul64_total : total imul64B = 5 := by decide +kernel

-- B1 adds only new instructions: none is in S_pilot ∨ S_lib7
theorem aluReg_disjoint : total (fun i => aluRegB i && (pilotB i || lib7B i)) = 0 := by
  decide +kernel

-- S_pilot ∨ S_lib7 ∨ S_aluReg: the C1 count per program (lib7_count in
-- test/census/DecideCost.lean) plus the B1 count
theorem lib7_aluReg_count :
    programs.map (countInstrs fun i => pilotB i || lib7B i || aluRegB i) =
      [19, 18, 147, 478, 76, 54, 153, 385] := by
  decide +kernel

#print axioms aluReg_count
#print axioms aluReg_total
#print axioms aluReg_disjoint
#print axioms lib7_aluReg_count
