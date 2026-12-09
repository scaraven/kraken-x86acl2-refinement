import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.MemSrc.Sound

/-!
# Stage S5 (`MemSrc`): the batch in `S_ext`, and its classifier on a test program

* `memSrc_le_ext`: `S_memSrc ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_memSrc`: `ProgIn S_ext p` from the Boolean classifier `memSrcB`;
* `memSrcProg`: 12 instructions, one per pass-1 form of the batch (12 of its 14
  forms), with and without an index register (scales 2, 4, 8), a destination among `r8`-`r15`,
  the condition of `cmovcc` true and false;
  `memSrcProg_classified` checks it by kernel evaluation and `memSrcB_rejects` checks that the
  classifier rejects neighbouring forms outside the batch: `imul r, m, imm` with a
  rip-relative source, at 16 bits or at address size 32, a base-less and a rip-relative operand,
  address size 32, `movsx r16, m8`, `mul word [m]`, `cmovcc r16, m`, `movzx r32, m8` (E4's
  existing form is a different predicate) and the register forms.
* `imul r, m, imm` at W64 and W32 (`ImulRMI64`, `ImulRMI32`, pass 2) are run in their own witness,
  `Ext/ImulRmiWitness.lean`; `memSrcProg` keeps its 12 directives.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.MemSrc
open KrakenRefinement.Sim.MemSrc.Classify

/-- The batch `S_memSrc` is contained in `S_ext`. -/
theorem memSrc_le_ext : ∀ i, S_memSrc i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_memSrc {p : Program} (h : allInstrs memSrcB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono memSrc_le_ext (progIn_of_all (fun _ => memSrcB_sound) h)

/-- `[rsi + e]`. -/
abbrev mRsi (e : Int64) : AddrExpr := ⟨some (.reg .rsi), none, .int64 e⟩

/-- `[rsi + r8*s + e]`, the scale given as a width (`.W16` = 2, `.W32` = 4, `.W64` = 8). -/
abbrev mRsiR8 (s : Width) (e : Int64) : AddrExpr :=
  ⟨some (.reg .rsi), some ⟨.r8, s⟩, .int64 e⟩

/-- 12 instructions of `S_memSrc`, each pass-1 form once (`ImulRMI64/32`: `ImulRmiWitness`). -/
def memSrcProg : Program :=
  [.instr (.regular .W64 .W64 (.cmovcc .nz (.low .rax .W64) (.mem (mRsi 0)))),
   .instr (.regular .W64 .W32 (.cmovcc .z (.low .rcx .W32) (.mem (mRsiR8 .W32 4)))),
   .instr (.regular .W64 .W32 (.movsx (.reg (.low .rdx .W32)) (.mem (mRsi 3) : RegOrMem .W8))),
   .instr (.regular .W64 .W32 (.movsx (.reg (.low .rbx .W32))
     (.mem (mRsiR8 .W16 4) : RegOrMem .W16))),
   .instr (.regular .W64 .W64 (.movzx (.reg (.low .rdi .W64)) (.mem (mRsi 7) : RegOrMem .W8))),
   .instr (.regular .W64 .W64 (.movzx (.reg (.low .r9 .W64)) (.mem (mRsi 8) : RegOrMem .W16))),
   .instr (.regular .W64 .W64 (.imul none (.reg (.low .r10 .W64)) (.regOrMem (.mem (mRsi 0))))),
   .instr (.regular .W64 .W32 (.imul none (.reg (.low .r11 .W32)) (.regOrMem (.mem (mRsi 8))))),
   .instr (.regular .W64 .W64 (.mul (.mem (mRsiR8 .W64 0)))),
   .instr (.regular .W64 .W32 (.mul (.mem (mRsi 12)))),
   .instr (.regular .W64 .W64 (.imul1 (.mem (mRsi 0)))),
   .instr (.regular .W64 .W32 (.imul1 (.mem (mRsiR8 .W32 4))))]

/-- The classifier accepts every instruction of `memSrcProg` (and none is `pop rsp`). -/
theorem memSrcProg_classified : allInstrs memSrcB memSrcProg = true := by decide +kernel

theorem memSrcProg_progIn : ProgIn S_ext memSrcProg := progIn_ext_of_memSrc memSrcProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem memSrcB_rejects :
    [Instr.regular .W64 .W64 (.imul (some (.reg (.low .rax .W64)))
       (.mem ⟨some .rip, none, .int64 0⟩) (.imm (.int64 3))),
     .regular .W64 .W16 (.imul (some (.reg (.low .rax .W16))) (.mem (mRsi 0)) (.imm (.int64 3))),
     .regular .W32 .W32 (.imul (some (.reg (.low .rax .W32))) (.mem (mRsi 0)) (.imm (.int64 3))),
     .regular .W64 .W64 (.mul (.mem ⟨none, none, .int64 0x600000⟩)),
     .regular .W64 .W64 (.mul (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W32 .W64 (.mul (.mem (mRsi 0))),
     .regular .W32 .W64 (.cmovcc .z (.low .rax .W64) (.mem (mRsi 0))),
     .regular .W64 .W16 (.movsx (.reg (.low .rax .W16)) (.mem (mRsi 0) : RegOrMem .W8)),
     .regular .W64 .W32 (.movzx (.reg (.low .rax .W32)) (.mem (mRsi 0) : RegOrMem .W8)),
     .regular .W64 .W16 (.mul (.mem (mRsi 0))),
     .regular .W64 .W16 (.cmovcc .z (.low .rax .W16) (.mem (mRsi 0))),
     .regular .W64 .W64 (.mul (.reg (.low .rcx .W64))),
     .regular .W64 .W64 (.cmovcc .z (.low .rax .W64) (.reg (.low .rcx .W64))),
     .regular .W64 .W64 (.imul none (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))
    ].all (fun i => !memSrcB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
