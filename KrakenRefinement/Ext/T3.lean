import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.T3.Sound

/-!
# Stage T3 (`S_t3`): the batch in `S_ext`, and its classifier on a test program

* `t3_le_ext`: `S_t3 ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_t3`: `ProgIn S_ext p` from the Boolean classifier `t3B`;
* `t3Prog`: one instruction of each `S_t3` cell (`mov ah, bl`, `movzx r9, r10w`, `movsx cx, dh`,
  `mov bx, si`, `mov r8w, [rsp + 8]`, `movzx rax, sil`, `movzx bx, ah`, `mov al, [rbx + rcx*4]`,
  `cmovne r10w, dx`, `mov ah, 0x80`, `mov r9w, -1`, `movzx r9w, byte [rip + 16]`,
  `movsx ax, byte [r13*8 - 8]`, `cmovb r11w, word [rbx + 2]`,
  `bt r10w, cx`, `bt si, 17`, `lea dx, [rbx + 8]`, `sete byte [rbx + 1]`,
  `setb byte [r12 + rcx*2]`, `push r9w`, `pop dx`,
  `mov byte [rbx + 4], ah`);
  `t3Prog_classified` checks it by kernel evaluation;
* `t3B_rejects`: the classifier rejects the neighbouring forms: `movzx r32, r8` (already in
  `S_narrowMem`, not this batch), `movsx r64, r8` and `movsx r32, r16` (stage S6, not this batch),
  a memory source of `movzx r16` at address size 32, `movsx r32, [m8]` (stage S5), a load at
  address size 32, a rip-relative load, `mov r32, imm` and `mov [m8], imm` (other batches),
  `cmovcc r16, [m]` at address size 32 and `cmovcc r32, [m]` (stage S5), `bts r16, imm8`
  (stage S3), `bt r32, imm8` (stage E11), `lea r16, m` at address size 32 (not covered),
  `lea r32, m` (stage S7), `setcc [m8]` at address size 32 (not covered), `setcc r8` (stage
  C1), `push r64` and `pop r64` (stage C1), `pop word [m]` (stage P1, batch `S_p1`), a byte
  store at address size 32 (not covered) and `mov word [m], r16` (stage S7).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.T3
open KrakenRefinement.Sim.T3.Classify

/-- The batch `S_t3` is contained in `S_ext`. -/
theorem t3_le_ext : ∀ i, S_t3 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_t3 {p : Program} (h : allInstrs t3B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono t3_le_ext (progIn_of_all (fun _ => t3B_sound) h)

/-- One instruction of each `S_t3` disjunct. `T3Witness` lays out all of them, in this order. -/
def t3Prog : Program :=
  [.instr (.regular .W64 .W8 (.mov (.reg .ah) (.regOrMem (.reg (.low .rbx .W8))))),
   .instr (.regular .W64 .W64 (.movzx (.reg (.low .r9 .W64))
      (.reg (.low .r10 .W16) : RegOrMem .W16))),
   .instr (.regular .W64 .W16 (.movsx (.reg (.low .rcx .W16)) (.reg .dh : RegOrMem .W8))),
   .instr (.regular .W64 .W16 (.mov (.reg (.low .rbx .W16)) (.regOrMem (.reg (.low .rsi .W16))))),
   .instr (.regular .W64 .W16 (.mov (.reg (.low .r8 .W16))
      (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩)))),
   .instr (.regular .W64 .W64 (.movzx (.reg (.low .rax .W64))
      (.reg (.low .rsi .W8) : RegOrMem .W8))),
   .instr (.regular .W64 .W16 (.movzx (.reg (.low .rbx .W16)) (.reg .ah : RegOrMem .W8))),
   .instr (.regular .W64 .W8 (.mov (.reg (.low .rax .W8))
      (.regOrMem (.mem ⟨some (.reg .rbx), some ⟨.rcx, .W32⟩, .int64 0⟩)))),
   .instr (.regular .W64 .W16 (.cmovcc .nz (.low .r10 .W16) (.reg (.low .rdx .W16)))),
   .instr (.regular .W64 .W8 (.mov (.reg .ah) (.imm (.int64 0x80)))),
   .instr (.regular .W64 .W16 (.mov (.reg (.low .r9 .W16)) (.imm (.int64 (-1))))),
   .instr (.regular .W64 .W16 (.movzx (.reg (.low .r9 .W16))
      (.mem ⟨some .rip, none, .int64 16⟩ : RegOrMem .W8))),
   .instr (.regular .W64 .W16 (.movsx (.reg (.low .rax .W16))
      (.mem ⟨none, some ⟨.r13, .W64⟩, .int64 (-8)⟩ : RegOrMem .W8))),
   .instr (.regular .W64 .W16 (.cmovcc .c (.low .r11 .W16)
      (.mem ⟨some (.reg .rbx), none, .int64 2⟩))),
   .instr (.regular .W64 .W16 (.bt (.low .r10 .W16) (.reg (.low .rcx .W16)))),
   .instr (.regular .W64 .W16 (.bt (.low .rsi .W16) (.imm (.int64 17)))),
   .instr (.regular .W64 .W16 (.lea (.low .rdx .W16) ⟨some (.reg .rbx), none, .int64 8⟩)),
   .instr (.regular .W64 .W8 (.setcc .z (.mem ⟨some (.reg .rbx), none, .int64 1⟩))),
   .instr (.regular .W64 .W8 (.setcc .c (.mem ⟨some (.reg .r12), some ⟨.rcx, .W16⟩, .int64 0⟩))),
   .instr (.regular .W64 .W16 (.push (.regOrMem (.reg (.low .r9 .W16))))),
   .instr (.regular .W64 .W16 (.pop (.reg (.low .rdx .W16)))),
   .instr (.regular .W64 .W8 (.mov (.mem ⟨some (.reg .rbx), none, .int64 4⟩) (.regOrMem (.reg .ah))))]

/-- The classifier accepts every instruction of `t3Prog` (and none is `pop rsp`). -/
theorem t3Prog_classified : allInstrs t3B t3Prog = true := by
  decide +kernel

theorem t3Prog_progIn : ProgIn S_ext t3Prog :=
  progIn_ext_of_t3 t3Prog_classified

/-- The classifier rejects the neighbouring forms. -/
theorem t3B_rejects :
    [Instr.regular .W64 .W32 (.movzx (.reg (.low .rax .W32)) (.reg (.low .rbx .W8) : RegOrMem .W8)),
     .regular .W64 .W64 (.movsx (.reg (.low .rax .W64)) (.reg (.low .rbx .W8) : RegOrMem .W8)),
     .regular .W64 .W32 (.movsx (.reg (.low .rax .W32)) (.reg (.low .rbx .W16) : RegOrMem .W16)),
     .regular .W32 .W16 (.movzx (.reg (.low .rax .W16))
        (.mem ⟨some (.reg .rsp), none, .int64 8⟩ : RegOrMem .W8)),
     .regular .W64 .W32 (.movsx (.reg (.low .rax .W32))
        (.mem ⟨some (.reg .rsp), none, .int64 8⟩ : RegOrMem .W8)),
     .regular .W32 .W16 (.mov (.reg (.low .rax .W16))
        (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩))),
     .regular .W64 .W8 (.mov (.reg (.low .rax .W8)) (.regOrMem (.mem ⟨some .rip, none, .int64 8⟩))),
     .regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 3))),
     .regular .W64 .W8 (.mov (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (.imm (.int64 3))),
     .regular .W32 .W16 (.cmovcc .nz (.low .rax .W16) (.mem ⟨some (.reg .rsp), none, .int64 8⟩)),
     .regular .W64 .W32 (.cmovcc .nz (.low .rax .W32) (.mem ⟨some (.reg .rsp), none, .int64 8⟩)),
     .regular .W64 .W16 (.bts (.low .rax .W16) (.imm (.int64 3))),
     .regular .W64 .W32 (.bt (.low .rax .W32) (.imm (.int64 3))),
     .regular .W32 .W16 (.lea (.low .rax .W16) ⟨some (.reg .rbx), none, .int64 8⟩),
     .regular .W64 .W32 (.lea (.low .rax .W32) ⟨some (.reg .rbx), none, .int64 8⟩),
     .regular .W32 .W8 (.setcc .z (.mem ⟨some (.reg .rbx), none, .int64 1⟩)),
     .regular .W64 .W8 (.setcc .z (.reg (.low .rax .W8))),
     .regular .W64 .W64 (.push (.regOrMem (.reg (.low .rax .W64)))),
     .regular .W64 .W64 (.pop (.reg (.low .rax .W64))),
     .regular .W64 .W16 (.pop (.mem ⟨some (.reg .rbx), none, .int64 0⟩)),
     .regular .W32 .W8 (.mov (.mem ⟨some (.reg .rbx), none, .int64 4⟩) (.regOrMem (.reg .ah))),
     .regular .W64 .W16 (.mov (.mem ⟨some (.reg .rbx), none, .int64 4⟩)
       (.regOrMem (.reg (.low .rax .W16))))].all
      (fun i => !t3B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
