import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.MemIx.Sound

/-!
# Stage S2 (`MemIx`): the batch in `S_ext`, and its classifier on test programs

* `memIx_le_ext`: `S_memIx ⊆ S_ext`, by `ext_embed` (independent of where the batch's disjunct
  sits in `S_A`);
* `progIn_ext_of_memIx`: `ProgIn S_ext p` from the Boolean classifier `memIxB`;
* `memIxProg`: the witness program (`Ext/MemIxWitness.lean`), one instruction of each new form,
  each with a scaled index register and base `r12` or `r13`;
* `memIxB_cases`: the classifier accepts each of the seven new forms with and without an index
  (17 instances, with REX.X/REX.B registers, `rbp`/`rsp` bases and the four scales), and
  rejects the neighbouring forms that the batch does not cover: a rip-relative and a base-less
  operand, address size 32, `mov` at widths 8 and 16 from a register (`MovStore8`/`MovStore16`,
  other batches), a load into a 16-bit register, `xor r32, m`/`xor m, r32`, `xor m, imm`, and an
  `add`.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.MemIx

/-- The batch `S_memIx` is contained in `S_ext`. -/
theorem memIx_le_ext : ∀ i, S_memIx i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_memIx {p : Program} (h : allInstrs memIxB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono memIx_le_ext (progIn_of_all (fun _ => memIxB_sound) h)

/-- One instruction of each new `S_memIx` form, each with an index register:
`mov eax, [r12 + rcx*4 + 4]`, `mov [r13 + rdx*8], eax`, `mov qword [r12 + r8*8 + 0x18], -2`,
`mov dword [r13 + rdx*2 + 0x2c], 0x11223344`, `mov word [r12 + rcx + 0x37], 0x1234`,
`mov byte [r13 + rdx*4 + 0x38], 0x5a`, `xor [r12 + r8*8 + 0x40], rax`. -/
def memIxProg : Program :=
  [.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32))
     (.regOrMem (.mem ⟨some (.reg .r12), some ⟨.rcx, .W32⟩, .int64 4⟩)))),
   .instr (.regular .W64 .W32 (.mov (.mem ⟨some (.reg .r13), some ⟨.rdx, .W64⟩, .int64 0⟩)
     (.regOrMem (.reg (.low .rax .W32))))),
   .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .r12), some ⟨.r8, .W64⟩, .int64 0x18⟩)
     (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W32 (.mov (.mem ⟨some (.reg .r13), some ⟨.rdx, .W16⟩, .int64 0x2c⟩)
     (.imm (.int64 0x11223344)))),
   .instr (.regular .W64 .W16 (.mov (.mem ⟨some (.reg .r12), some ⟨.rcx, .W8⟩, .int64 0x37⟩)
     (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W8 (.mov (.mem ⟨some (.reg .r13), some ⟨.rdx, .W32⟩, .int64 0x38⟩)
     (.imm (.int64 0x5a)))),
   .instr (.regular .W64 .W64 (.xor (.mem ⟨some (.reg .r12), some ⟨.r8, .W64⟩, .int64 0x40⟩)
     (.regOrMem (.reg (.low .rax .W64)))))]

/-- The classifier accepts every instruction of `memIxProg` (and none is `pop rsp`). -/
theorem memIxProg_classified : allInstrs memIxB memIxProg = true := by decide +kernel

theorem memIxProg_progIn : ProgIn S_ext memIxProg :=
  progIn_ext_of_memIx memIxProg_classified

/-- The classifier accepts each of the seven forms with and without an index, and the 64-bit
`mov` load and store (REX.X and REX.B registers, `rbp`/`rsp`/`r13`/`r12` bases, the four
scales), and rejects the neighbouring forms outside the batch. -/
theorem memIxB_cases :
    [Instr.regular .W64 .W32 (.mov (.reg (.low .r10 .W32))
       (.regOrMem (.mem ⟨some (.reg .r13), some ⟨.r9, .W64⟩, .int64 0⟩))),
     .regular .W64 .W32 (.mov (.reg (.low .rax .W32))
       (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 (-4)⟩))),
     .regular .W64 .W32 (.mov (.mem ⟨some (.reg .rsp), some ⟨.rax, .W64⟩, .int64 (-0x100)⟩)
       (.regOrMem (.reg (.low .rdx .W32)))),
     .regular .W64 .W64 (.mov (.mem ⟨some (.reg .rbp), some ⟨.r9, .W32⟩, .int64 0⟩)
       (.imm (.int64 (-1)))),
     .regular .W64 .W32 (.mov (.mem ⟨some (.reg .rsp), none, .int64 1780⟩)
       (.imm (.int64 33554432))),
     .regular .W64 .W16 (.mov (.mem ⟨some (.reg .r12), some ⟨.r15, .W64⟩, .int64 0x200⟩)
       (.imm (.int64 (-2)))),
     .regular .W64 .W8 (.mov (.mem ⟨some (.reg .r12), some ⟨.r13, .W64⟩, .int64 0x81⟩)
       (.imm (.int64 0x7f))),
     .regular .W64 .W64 (.xor (.mem ⟨some (.reg .rsp), some ⟨.rdi, .W32⟩, .int64 0⟩)
       (.regOrMem (.reg (.low .rdx .W64)))),
     .regular .W64 .W64 (.mov (.reg (.low .rax .W64))
       (.regOrMem (.mem ⟨some (.reg .rbx), some ⟨.rcx, .W64⟩, .int64 8⟩))),
     .regular .W64 .W64 (.mov (.mem ⟨some (.reg .rbx), none, .int64 8⟩)
       (.regOrMem (.reg (.low .rax .W64)))),
     .regular .W64 .W32 (.mov (.reg (.low .r8 .W32))
       (.regOrMem (.mem ⟨some (.reg .rbx), some ⟨.r14, .W16⟩, .int64 0x10⟩))),
     .regular .W64 .W32 (.mov (.mem ⟨some (.reg .r12), none, .int64 4⟩)
       (.regOrMem (.reg (.low .rsi .W32)))),
     .regular .W64 .W64 (.mov (.mem ⟨some (.reg .r13), none, .int64 0⟩) (.imm (.int64 5))),
     .regular .W64 .W32 (.mov (.mem ⟨some (.reg .r13), some ⟨.r11, .W8⟩, .int64 0⟩)
       (.imm (.int64 7))),
     .regular .W64 .W16 (.mov (.mem ⟨some (.reg .rbx), none, .int64 (-2)⟩) (.imm (.int64 9))),
     .regular .W64 .W8 (.mov (.mem ⟨some (.reg .rsp), none, .int64 3⟩) (.imm (.int64 1))),
     .regular .W64 .W64 (.xor (.mem ⟨some (.reg .rbp), none, .int64 (-8)⟩)
       (.regOrMem (.reg (.low .r9 .W64))))].all memIxB = true ∧
    [Instr.regular .W64 .W32 (.mov (.reg (.low .rax .W32))
       (.regOrMem (.mem ⟨some .rip, none, .int64 8⟩))),
     .regular .W64 .W32 (.mov (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0x1000⟩)
       (.regOrMem (.reg (.low .rax .W32)))),
     .regular .W64 .W64 (.mov (.mem ⟨some .rip, none, .int64 0⟩) (.imm (.int64 1))),
     .regular .W32 .W32 (.mov (.mem ⟨some (.reg .rbx), some ⟨.rcx, .W32⟩, .int64 0⟩)
       (.imm (.int64 1))),
     .regular .W32 .W64 (.xor (.mem ⟨some (.reg .rbx), none, .int64 0⟩)
       (.regOrMem (.reg (.low .rax .W64)))),
     .regular .W64 .W8 (.mov (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.regOrMem (.reg .ah))),
     .regular .W64 .W16 (.mov (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.regOrMem (.reg (.low .rcx .W16)))),
     .regular .W64 .W16 (.mov (.reg (.low .rcx .W16))
       (.regOrMem (.mem ⟨some (.reg .rdi), none, .int64 0⟩))),
     .regular .W64 .W32 (.xor (.mem ⟨some (.reg .rbx), none, .int64 0⟩)
       (.regOrMem (.reg (.low .rax .W32)))),
     .regular .W64 .W32 (.xor (.reg (.low .rax .W32))
       (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 0⟩))),
     .regular .W64 .W64 (.xor (.mem ⟨some (.reg .rbx), none, .int64 0⟩) (.imm (.int64 1))),
     .regular .W64 .W64 (.add (.mem ⟨some (.reg .rbx), some ⟨.rcx, .W64⟩, .int64 0⟩)
       (.regOrMem (.reg (.low .rax .W64))))].all (fun i => !memIxB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
