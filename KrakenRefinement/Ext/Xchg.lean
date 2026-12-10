import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Xchg.Sound

/-!
# Stage T1 (`Xchg`): the batch in `S_ext`, and its classifier on a test program

* `xchg_le_ext`: `S_xchg ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_xchg`: `ProgIn S_ext p` from the Boolean classifier `xchgB`;
* `xchgProg`: one instruction of each of the 8 cells and of each encoding: `86 /r` with high and
  low bytes of one register (`ah`, `al`) and with REX (`sil`, `r9b`), `87 /r` at 32 and 64 bits
  and under `swap`, `90+r` with the accumulator as either operand and with REX.B (`r8`), `90`
  (`xchg %rax, %rax`), `66 90` (`xchg %ax, %ax`), `87 c0` (`xchg %eax, %eax`), and the memory
  form at every width with an index and with the register as the base; `xchgProg_classified`
  checks it by kernel evaluation;
* `xchgAnyProg` (pass 2): the memory form at the other operands, at every width: rip-relative,
  absolute and index-only at address size 64, and a base register, base and index, absolute and
  index-only at address size 32, with the register as the base or the index;
  `xchgAnyProg_classified` checks it;
* `xchgB_rejects`: the classifier rejects the neighbouring forms: `xchg` with a `rip` base at
  address size 32 (no encoding), `xchg` with a memory operand at address size 16, and `mov`.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Xchg
open KrakenRefinement.Sim.Xchg.Classify

/-- The batch `S_xchg` is contained in `S_ext`. -/
theorem xchg_le_ext : ∀ i, S_xchg i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_xchg {p : Program} (h : allInstrs xchgB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono xchg_le_ext (progIn_of_all (fun _ => xchgB_sound) h)

/-- `[b + ix*sc + d]`. -/
abbrev xm (b : Reg64) (ix : Option AddrIndex) (d : Int64) : AddrExpr :=
  ⟨some (.reg b), ix, .int64 d⟩

/-- One instruction of each `S_xchg` cell (and each encoding of the register form). -/
def xchgProg : Program :=
  [.instr (.regular .W64 .W8 (.xchg (.reg .ah) (.low .rax .W8))),
   .instr (.regular .W64 .W8 (.xchg (.reg (.low .rsi .W8)) (.low .r9 .W8))),
   .instr (.regular .W64 .W16 (.xchg (.reg (.low .rax .W16)) (.low .rcx .W16))),
   .instr (.regular .W64 .W16 (.xchg (.reg (.low .rax .W16)) (.low .rax .W16))),
   .instr (.regular .W64 .W16 (.xchg (.reg (.low .rdx .W16)) (.low .r10 .W16))),
   .instr (.regular .W64 .W32 (.xchg (.reg (.low .rax .W32)) (.low .rax .W32))),
   .instr (.regular .W64 .W32 (.xchg (.reg (.low .rbx .W32)) (.low .rax .W32))),
   .instr (.regular .W64 .W32 (.xchg (.reg (.low .rsi .W32)) (.low .rdi .W32))),
   .instr (.regular .W64 .W64 (.xchg (.reg (.low .rax .W64)) (.low .rax .W64))),
   .instr (.regular .W64 .W64 (.xchg (.reg (.low .r8 .W64)) (.low .rax .W64))),
   .instr (.regular .W64 .W64 (.xchg (.reg (.low .rcx .W64)) (.low .r11 .W64))),
   .instr (.regular .W64 .W8 (.xchg (.mem (xm .rsp none 8)) (.low .rcx .W8))),
   .instr (.regular .W64 .W16 (.xchg (.mem (xm .rsp (some ⟨.rcx, .W16⟩) 0)) (.low .rdx .W16))),
   .instr (.regular .W64 .W32 (.xchg (.mem (xm .rbx none 0)) (.low .rbx .W32))),
   .instr (.regular .W64 .W64 (.xchg (.mem (xm .rsp none (-8))) (.low .r12 .W64)))]

/-- The classifier accepts every instruction of `xchgProg` (and none is `pop rsp`). -/
theorem xchgProg_classified : allInstrs xchgB xchgProg = true := by
  decide +kernel

theorem xchgProg_progIn : ProgIn S_ext xchgProg :=
  progIn_ext_of_xchg xchgProg_classified

/-- The memory form at the other operands (pass 2). -/
def xchgAnyProg : Program :=
  [.instr (.regular .W64 .W64 (.xchg (.mem ⟨some .rip, none, .int64 0x1feff9⟩) (.low .rax .W64))),
   .instr (.regular .W64 .W8 (.xchg (.mem ⟨none, none, .int64 0x600000⟩) (.low .rdx .W8))),
   .instr (.regular .W64 .W16 (.xchg (.mem ⟨none, some ⟨.rcx, .W8⟩, .int64 (-8)⟩)
     (.low .rcx .W16))),
   .instr (.regular .W64 .W32 (.xchg (.mem ⟨none, some ⟨.r13, .W64⟩, .int64 16⟩) (.low .r9 .W32))),
   .instr (.regular .W32 .W8 (.xchg (.mem (xm .rdi none 3)) (.low .rdi .W8))),
   .instr (.regular .W32 .W16 (.xchg (.mem (xm .rsi (some ⟨.r8, .W32⟩) (-4))) (.low .r8 .W16))),
   .instr (.regular .W32 .W32 (.xchg (.mem ⟨none, none, .int64 0x600000⟩) (.low .rax .W32))),
   .instr (.regular .W32 .W64 (.xchg (.mem ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩)
     (.low .rbp .W64)))]

/-- The classifier accepts every instruction of `xchgAnyProg`. -/
theorem xchgAnyProg_classified : allInstrs xchgB xchgAnyProg = true := by
  decide +kernel

theorem xchgAnyProg_progIn : ProgIn S_ext xchgAnyProg :=
  progIn_ext_of_xchg xchgAnyProg_classified

/-- The classifier rejects the neighbouring forms. -/
theorem xchgB_rejects :
    [Instr.regular .W32 .W64 (.xchg (.mem ⟨some .rip, none, .int64 8⟩) (.low .rax .W64)),
     .regular .W16 .W32 (.xchg (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (.low .rax .W32)),
     .regular .W16 .W32 (.xchg (.mem ⟨none, none, .int64 0x1000⟩) (.low .rax .W32)),
     .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))].all
      (fun i => !xchgB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
