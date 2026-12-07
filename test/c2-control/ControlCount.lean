import NativeRustcX64.Code.Xmss
import KrakenRefinement.Sim.Lib.Classify
import KrakenRefinement.Sim.Forms.Control.Classify

/-!
# B5 `Control`: the classifier `controlB` on the eight leanXMSS programs

Kernel-checked (`decide +kernel`, no `native_decide`) counts of the instructions `controlB`
accepts, against `doc/evidence/stageC-plan.md` section 2, B5: `JmpRel` 12, `CallReg` 12, `CallGot`
11, 35 in all, none of them in `S_pilot` or `S_lib7`, and every `jmp`/`call` of the corpus is in
`S_pilot` (the 34 `call rel`) or in `S_control`. Run in the census project: `run.sh` here.
-/

open KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Control.Classify NativeRustcX64

def programs : List Program :=
  [Common.Memcpy.code, Common.Memset.code, Xmss.XmssVerify.code, Common.KeccakF.code,
   Common.Update.code, Common.Finalize.code, Xmss.LayerRead.code, Xmss.WotsLeaf.code]

/-- Any `jmp` or `call` (independent of the classifiers under test). -/
def branchB : Instr → Bool
  | .regular _ _ (.jmp _) | .regular _ _ (.call _) => true
  | _ => false

-- per program; the sums are 35, 12, 12, 11
theorem control_count : programs.map (countInstrs controlB) = [1, 1, 6, 0, 3, 3, 3, 18] := by
  decide +kernel
theorem jmpRel_count : programs.map (countInstrs jmpRelB) = [1, 1, 1, 0, 2, 0, 0, 7] := by
  decide +kernel
theorem callReg_count : programs.map (countInstrs callRegB) = [0, 0, 0, 0, 1, 0, 2, 9] := by
  decide +kernel
theorem callGot_count : programs.map (countInstrs callGotB) = [0, 0, 5, 0, 0, 3, 1, 2] := by
  decide +kernel
theorem control_total : (programs.map (countInstrs controlB)).sum = 35 := by decide +kernel

-- disjoint from S_pilot ∨ S_lib7
theorem control_new :
    programs.map (countInstrs fun i => controlB i && (pilotB i || lib7B i)) =
      [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- every jmp/call of the corpus (69 = 34 call rel + 35) is in S_pilot or S_control
theorem branch_count : (programs.map (countInstrs branchB)).sum = 69 := by decide +kernel
theorem branches_covered :
    programs.map (countInstrs fun i => branchB i && !(controlB i || pilotB i)) =
      [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

#print axioms control_count
#print axioms control_total
#print axioms control_new
#print axioms branches_covered
