import KrakenRefinement.Ext.Set
import KrakenRefinement.Ext.Rot816
import KrakenRefinement.Sim.Forms.Rot816X.Sound

/-!
# Stage P4 (round 4, `Rot816X`): the batch in `S_ext`, and its classifier on a test program

* `rot816X_le_ext`: `S_rot816X ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rot816X`: `ProgIn S_ext p` from the Boolean classifier `rot816XB`;
* `rot816XProg`: one instruction of each of the 16 forms, with counts that stage E7 excluded
  (an imm8 above the rotation width, or one whose low 5 bits are: 0x2a, 0x3f) and the `cl`
  forms; `rot816XProg_classified` checks it by kernel evaluation;
* `rot816XB_rejects`: the classifier rejects a memory destination, a high-byte register, and the
  32-bit forms (in `S_xmss` or `S_shift2`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rot816X
open KrakenRefinement.Sim.Rot816X.Classify

/-- The batch `S_rot816X` is contained in `S_ext`. -/
theorem rot816X_le_ext : ∀ i, S_rot816X i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rot816X {p : Program} (h : allInstrs rot816XB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rot816X_le_ext (progIn_of_all (fun _ => rot816XB_sound) h)

/-- One instruction of each `S_rot816X` form. -/
def rot816XProg : Program :=
  [.instr (.regular .W64 .W8 (.rol (.reg (.low .rax .W8)) .cl)),
   .instr (.regular .W64 .W8 (.ror (.reg (.low .rbx .W8)) (rcnt 9))),
   .instr (.regular .W64 .W8 (.rcl (.reg (.low .rdx .W8)) .cl)),
   .instr (.regular .W64 .W8 (.rcr (.reg (.low .rsi .W8)) (rcnt 0x1f))),
   .instr (.regular .W64 .W16 (.rol (.reg (.low .rax .W16)) (rcnt 0x2a))),
   .instr (.regular .W64 .W16 (.ror (.reg (.low .r10 .W16)) .cl)),
   .instr (.regular .W64 .W16 (.rcl (.reg (.low .rdx .W16)) (rcnt 18))),
   .instr (.regular .W64 .W16 (.rcr (.reg (.low .rcx .W16)) .cl)),
   .instr (.regular .W64 .W8 (.ror (.reg (.low .rax .W8)) .cl)),
   .instr (.regular .W64 .W8 (.rol (.reg (.low .rbx .W8)) (rcnt 0x3f))),
   .instr (.regular .W64 .W8 (.rcl (.reg (.low .r9 .W8)) (rcnt 10))),
   .instr (.regular .W64 .W8 (.rcr (.reg (.low .rbx .W8)) .cl)),
   .instr (.regular .W64 .W16 (.rol (.reg (.low .rax .W16)) .cl)),
   .instr (.regular .W64 .W16 (.ror (.reg (.low .rdx .W16)) (rcnt 17))),
   .instr (.regular .W64 .W16 (.rcl (.reg (.low .rcx .W16)) .cl)),
   .instr (.regular .W64 .W16 (.rcr (.reg (.low .r10 .W16)) (rcnt 0x30)))]

/-- The classifier accepts every instruction of `rot816XProg` (and none is `pop rsp`). -/
theorem rot816XProg_classified : allInstrs rot816XB rot816XProg = true := by decide +kernel

/-- Every instruction of `rot816XProg` has an encoding (at 0x401000, default hint). -/
theorem rot816XProg_encodes :
    (rot816XProg.all fun d => match d with
      | .instr i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isSome
      | _ => true) = true := by
  decide +kernel

theorem rot816XProg_progIn : ProgIn S_ext rot816XProg :=
  progIn_ext_of_rot816X rot816XProg_classified

/-- The classifier rejects a memory destination, a high-byte register and the 32-bit forms. -/
theorem rot816XB_rejects :
    [Instr.regular .W64 .W8 (.ror (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (rcnt 1)),
     .regular .W64 .W8 (.rol (.mem ⟨some (.reg .rax), none, .int64 0⟩) .cl),
     .regular .W64 .W8 (.rol (.reg .ah) .cl),
     .regular .W64 .W8 (.rcr (.reg .bh) (rcnt 3)),
     .regular .W64 .W32 (.rol (.reg (.low .rax .W32)) .cl),
     .regular .W64 .W32 (.rcl (.reg (.low .rax .W32)) (rcnt 3))].all
      (fun i => !rot816XB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
