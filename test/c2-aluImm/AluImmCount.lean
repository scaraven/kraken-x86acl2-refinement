import NativeRustcX64.Code.Xmss
import KrakenRefinement.Sim.Lib.Classify
import KrakenRefinement.Sim.Forms.AluImm.Classify

/-!
# Batch B2 (`AluImm`): census count of `aluImmB` on the concrete leanXMSS programs

Kernel-checked (`decide +kernel`, no `native_decide`) counts of the instructions of leanVM's
eight elaborated x86-64 programs that `aluImmB` accepts. The census rows the plan assigns to B2
(`doc/evidence/stageC-plan.md` section 2) total 190; `aluImmB` covers the forms proved, 172 of
them. The forms not proved are classified here only (`unprovedB`, test-local, not a claim):
together with `aluImmB` they account for all 190, which checks the plan's census rows.
`aluImm_disjoint` checks that no accepted instruction is already in `S_pilot ∨ S_lib7`.
-/

open KrakenRefinement.Sim.Classify NativeRustcX64
open KrakenRefinement.Sim.AluImm.Classify

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

def total (f : Instr → Bool) : Nat := (programs.map (countInstrs f)).sum

-- per program, in the order of `programs` (sum 172)
theorem aluImm_count :
    programs.map (countInstrs aluImmB) = [2, 2, 12, 111, 2, 3, 14, 26] := by
  decide +kernel

theorem aluImm_total : total aluImmB = 172 := by decide +kernel

-- per form, against the census rows (raw-llvm.tsv)
theorem addRI64_total : total addRI64B = 26 := by decide +kernel
theorem subRI64_total : total subRI64B = 6 := by decide +kernel
theorem andRI64_total : total andRI64B = 2 := by decide +kernel
theorem cmpRaxImm_total : total cmpRaxImmB = 1 := by decide +kernel
theorem not64_total : total not64B = 50 := by decide +kernel
theorem inc64_total : total inc64B = 6 := by decide +kernel
theorem rolI64_total : total rolI64B = 58 := by decide +kernel
theorem shlI64_total : total shlI64B = 1 := by decide +kernel
theorem shrI64_total : total shrI64B = 16 := by decide +kernel
theorem shlCL64_total : total shlCL64B = 2 := by decide +kernel
theorem shrCL64_total : total shrCL64B = 4 := by decide +kernel

-- no instruction aluImmB accepts is in S_pilot ∨ S_lib7
theorem aluImm_disjoint :
    programs.all (allInstrs fun i => !(aluImmB i && (pilotB i || lib7B i))) = true := by
  decide +kernel

/-! The B2 forms of the plan not proved (test-local classifiers): `AluRI32` {cmp, or},
`AluRI8` {test, and}, `Inc8`, `ShiftI` at 32 bits {shr, shl} and at 8 bits {shl}, `Shrd64`. -/

def unprovedB : Instr → Bool
  | .regular _ .W32 (.cmp (.reg (.low _ .W32)) (.imm _)) => true
  | .regular _ .W32 (.or (.reg (.low _ .W32)) (.imm _)) => true
  | .regular _ .W8 (.test (.reg (.low _ .W8)) (.imm _)) => true
  | .regular _ .W8 (.and (.reg (.low _ .W8)) (.imm _)) => true
  | .regular _ .W8 (.inc (.reg (.low _ .W8))) => true
  | .regular _ .W32 (.shr (.reg (.low _ .W32)) (.imm8 _)) => true
  | .regular _ .W32 (.shl (.reg (.low _ .W32)) (.imm8 _)) => true
  | .regular _ .W8 (.shl (.reg (.low _ .W8)) (.imm8 _)) => true
  | .regular _ .W64 (.shrd (.reg (.low _ .W64)) (.low _ .W64) .cl) => true
  | _ => false

theorem unproved_count :
    programs.map (countInstrs unprovedB) = [1, 1, 4, 0, 0, 0, 0, 12] := by
  decide +kernel

theorem plan_total : total (fun i => aluImmB i || unprovedB i) = 190 := by decide +kernel

#print axioms aluImm_count
#print axioms aluImm_total
#print axioms aluImm_disjoint
#print axioms plan_total
