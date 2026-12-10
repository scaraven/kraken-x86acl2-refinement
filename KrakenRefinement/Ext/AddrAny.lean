import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.AddrAny.Sound

/-!
# Stage S7 (`AddrAny`): the batch in `S_ext`, and its classifier on a test program

* `addrAny_le_ext`: `S_addrAny ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_addrAny`: `ProgIn S_ext p` from the Boolean classifier `addrAnyB`;
* `addrAnyProg`: one instruction of each of the 90 forms of `S_addrAny` and of each of the 21
  base-register address-size-32 forms of passes 1 and 3 (accepted through the `…AAny` arm of
  their cell): the address-size-64 operands cycle through rip-relative, absolute, index-only,
  base+index and base+displacement, the operands of the 39 address-size-32 `…AAny` forms (pass 4)
  through absolute and index-only; `addrAnyProg_classified` checks it by kernel evaluation, and
  `addrAnyB_rejects` checks that the classifier rejects neighbouring forms outside the batch
  (address size 32 with a rip-relative operand: `movsx`, `movzx r64`, `mul`, `mov`, `lea`, which
  have no encoding; address size 16; `cmov r16`, `xor m64, imm`; the bit counts at address size
  32, not in this batch (stage T5 admits them in `S_bitCountAny32`, except with a `rip` base),
  and at 8 bits, which stay out of `S_ext` (`Ext.not_extX_upstream_ops`)).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.AddrAny
open KrakenRefinement.Sim.AddrAny.Classify

/-- The batch `S_addrAny` is contained in `S_ext`. -/
theorem addrAny_le_ext : ∀ i, S_addrAny i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_addrAny {p : Program} (h : allInstrs addrAnyB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono addrAny_le_ext (progIn_of_all (fun _ => addrAnyB_sound) h)

/-- One instruction of each form of `S_addrAny`. -/
def addrAnyProg : Program :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
     ⟨some .rip, none, .int64 0x100⟩)))),
   .instr (.regular .W64 .W64 (.mov
     (.mem ⟨none, none, .int64 0x600000⟩) (.regOrMem (.reg (.low .r15 .W64))))),
   .instr (.regular .W64 .W64 (.lea (.low .r9 .W64) ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩)),
   .instr (.regular .W64 .W64 (.xor (.reg (.low .rbx .W64)) (.regOrMem
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 4⟩)))),
   .instr (.regular .W64 .W64 (.adc (.reg (.low .r15 .W64)) (.regOrMem
     (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩)))),
   .instr (.regular .W64 .W64 (.sbb (.reg (.low .rdi .W64)) (.regOrMem
     (.mem ⟨some .rip, none, .int64 0x100⟩)))),
   .instr (.regular .W64 .W32 (.mov (.reg (.low .r11 .W32)) (.regOrMem
     (.mem ⟨none, none, .int64 0x600000⟩)))),
   .instr (.regular .W64 .W32 (.mov
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩) (.regOrMem (.reg (.low .rbx .W32))))),
   .instr (.regular .W64 .W64 (.xor
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 4⟩) (.regOrMem (.reg (.low .r15 .W64))))),
   .instr (.regular .W64 .W8 (.mov
     (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩) (.regOrMem (.reg (.low .rdi .W8))))),
   .instr (.regular .W64 .W16 (.mov
     (.mem ⟨some .rip, none, .int64 0x100⟩) (.regOrMem (.reg (.low .r11 .W16))))),
   .instr (.regular .W64 .W64 (.mov (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W32 (.mov
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W16 (.mov
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 4⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W8 (.mov (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W32 (.lea (.low .rdx .W32) ⟨some .rip, none, .int64 0x100⟩)),
   .instr (.regular .W64 .W32 (.movzx (.reg (.low .r9 .W32))
     (.mem ⟨none, none, .int64 0x600000⟩ : RegOrMem .W8))),
   .instr (.regular .W64 .W32 (.movzx (.reg (.low .rbx .W32))
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩ : RegOrMem .W16))),
   .instr (.regular .W64 .W32 (.movsx (.reg (.low .r15 .W32))
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 4⟩ : RegOrMem .W8))),
   .instr (.regular .W64 .W32 (.movsx (.reg (.low .rdi .W32))
     (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩ : RegOrMem .W16))),
   .instr (.regular .W64 .W64 (.movzx (.reg (.low .r11 .W64))
     (.mem ⟨some .rip, none, .int64 0x100⟩ : RegOrMem .W8))),
   .instr (.regular .W64 .W64 (.movzx (.reg (.low .rax .W64))
     (.mem ⟨none, none, .int64 0x600000⟩ : RegOrMem .W16))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .rdx .W64))
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩ : RegOrMem .W8))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .r9 .W64))
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 4⟩ : RegOrMem .W16))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .rbx .W64))
     (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩ : RegOrMem .W32))),
   .instr (.regular .W64 .W8 (.xor (.mem ⟨some .rip, none, .int64 0x100⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W8 (.cmp (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W64 (.cmovcc .nz (.low .r11 .W64)
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))),
   .instr (.regular .W64 .W32 (.cmovcc .nz (.low .rax .W32)
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 4⟩))),
   .instr (.regular .W64 .W64 (.imul none (.reg (.low .rdx .W64)) (.regOrMem
     (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩)))),
   .instr (.regular .W64 .W32 (.imul none (.reg (.low .r9 .W32)) (.regOrMem
     (.mem ⟨some .rip, none, .int64 0x100⟩)))),
   .instr (.regular .W64 .W64 (.imul (some (.reg (.low .rbx .W64)))
     (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W32 (.imul (some (.reg (.low .r15 .W32)))
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W64 (.mul (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 4⟩))),
   .instr (.regular .W64 .W32 (.mul (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩))),
   .instr (.regular .W64 .W64 (.imul1 (.mem ⟨some .rip, none, .int64 0x100⟩))),
   .instr (.regular .W64 .W32 (.imul1 (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩))),
   .instr (.regular .W64 .W64 (.call (.mem ⟨some .rip, none, .int64 0x100⟩))),
   .instr (.regular .W32 .W64 (.movsx (.reg (.low .r9 .W64))
     (.mem ⟨some (.reg .rsi), none, .int64 3⟩ : RegOrMem .W8))),
   .instr (.regular .W32 .W64 (.movsx (.reg (.low .rbx .W64))
     (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W16⟩, .int64 3⟩ : RegOrMem .W16))),
   .instr (.regular .W32 .W32 (.movsx (.reg (.low .r15 .W32))
     (.mem ⟨some (.reg .rsi), none, .int64 3⟩ : RegOrMem .W8))),
   .instr (.regular .W32 .W32 (.movsx (.reg (.low .rdi .W32))
     (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W16⟩, .int64 3⟩ : RegOrMem .W16))),
   .instr (.regular .W32 .W64 (.movzx (.reg (.low .r9 .W64))
     (.mem ⟨some (.reg .rdi), none, .int64 3⟩ : RegOrMem .W8))),
   .instr (.regular .W32 .W64 (.movzx (.reg (.low .rax .W64))
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 (-4)⟩ : RegOrMem .W16))),
   .instr (.regular .W32 .W64 (.cmovcc .z (.low .rax .W64)
     (.mem ⟨some (.reg .rdi), none, .int64 0⟩))),
   .instr (.regular .W32 .W32 (.cmovcc .nz (.low .r11 .W32)
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 (-4)⟩))),
   .instr (.regular .W32 .W64 (.imul none (.reg (.low .rdx .W64)) (.regOrMem
     (.mem ⟨some (.reg .r13), none, .int64 (-8)⟩)))),
   .instr (.regular .W32 .W32 (.imul none (.reg (.low .rcx .W32)) (.regOrMem
     (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W16⟩, .int64 3⟩)))),
   .instr (.regular .W32 .W64 (.mul (.mem ⟨some (.reg .rdi), none, .int64 0⟩))),
   .instr (.regular .W32 .W32 (.mul (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 (-4)⟩))),
   .instr (.regular .W32 .W64 (.imul1 (.mem ⟨some (.reg .rbp), none, .int64 0⟩))),
   .instr (.regular .W32 .W32 (.imul1 (.mem ⟨some (.reg .r12), some ⟨.r9, .W64⟩, .int64 8⟩))),
   .instr (.regular .W32 .W64 (.adc (.reg (.low .rax .W64)) (.regOrMem
     (.mem ⟨some (.reg .rdi), none, .int64 0⟩)))),
   .instr (.regular .W32 .W64 (.sbb (.reg (.low .r14 .W64)) (.regOrMem
     (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 (-4)⟩)))),
   .instr (.regular .W32 .W64 (.movsx (.reg (.low .r15 .W64))
     (.mem ⟨some (.reg .rdi), none, .int64 3⟩ : RegOrMem .W32))),
   .instr (.regular .W32 .W64 (.jmp (.mem ⟨some (.reg .rdi), none, .int64 0⟩))),
   .instr (.regular .W32 .W64 (.call (.mem ⟨some (.reg .rsi), some ⟨.r8, .W32⟩, .int64 (-4)⟩))),
   .instr (.regular .W32 .W64 (.imul (some (.reg (.low .rdx .W64)))
     (.mem ⟨some (.reg .rdi), none, .int64 3⟩) (.imm (.int64 (-3))))),
   .instr (.regular .W32 .W32 (.imul (some (.reg (.low .r8 .W32)))
     (.mem ⟨some (.reg .rsi), some ⟨.r9, .W32⟩, .int64 (-4)⟩) (.imm (.int64 0x12345)))),
   .instr (.regular .W32 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem
     ⟨none, none, .int64 0x600000⟩)))),
   .instr (.regular .W32 .W32 (.mov (.reg (.low .r9 .W32)) (.regOrMem (.mem ⟨none, some
     ⟨.rbp, .W8⟩, .int64 0x600010⟩)))),
   .instr (.regular .W32 .W64 (.mov (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-16)⟩) (.regOrMem
     (.reg (.low .rbx .W64))))),
   .instr (.regular .W32 .W32 (.mov (.mem ⟨none, none, .int64 0x600000⟩) (.regOrMem (.reg
     (.low .r15 .W32))))),
   .instr (.regular .W32 .W16 (.mov (.mem ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩)
     (.regOrMem (.reg (.low .rdi .W16))))),
   .instr (.regular .W32 .W8 (.mov (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-16)⟩) (.regOrMem
     (.reg (.low .r11 .W8))))),
   .instr (.regular .W32 .W64 (.lea (.low .rax .W64) ⟨none, none, .int64 0x600000⟩)),
   .instr (.regular .W32 .W32 (.lea (.low .rdx .W32) ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩)),
   .instr (.regular .W32 .W64 (.xor (.reg (.low .r9 .W64)) (.regOrMem (.mem ⟨none, some
     ⟨.r13, .W32⟩, .int64 (-16)⟩)))),
   .instr (.regular .W32 .W64 (.xor (.mem ⟨none, none, .int64 0x600000⟩) (.regOrMem (.reg
     (.low .rbx .W64))))),
   .instr (.regular .W32 .W32 (.movzx (.reg (.low .r15 .W32)) (.mem ⟨none, some
     ⟨.rbp, .W8⟩, .int64 0x600010⟩ : RegOrMem .W8))),
   .instr (.regular .W32 .W32 (.movzx (.reg (.low .rdi .W32)) (.mem ⟨none, some
     ⟨.r13, .W32⟩, .int64 (-16)⟩ : RegOrMem .W16))),
   .instr (.regular .W32 .W64 (.movsx (.reg (.low .r11 .W64)) (.mem
     ⟨none, none, .int64 0x600000⟩ : RegOrMem .W8))),
   .instr (.regular .W32 .W64 (.movsx (.reg (.low .rax .W64)) (.mem ⟨none, some
     ⟨.rbp, .W8⟩, .int64 0x600010⟩ : RegOrMem .W16))),
   .instr (.regular .W32 .W32 (.movsx (.reg (.low .rdx .W32)) (.mem ⟨none, some
     ⟨.r13, .W32⟩, .int64 (-16)⟩ : RegOrMem .W8))),
   .instr (.regular .W32 .W32 (.movsx (.reg (.low .r9 .W32)) (.mem
     ⟨none, none, .int64 0x600000⟩ : RegOrMem .W16))),
   .instr (.regular .W32 .W64 (.movzx (.reg (.low .rbx .W64)) (.mem ⟨none, some
     ⟨.rbp, .W8⟩, .int64 0x600010⟩ : RegOrMem .W8))),
   .instr (.regular .W32 .W64 (.movzx (.reg (.low .r15 .W64)) (.mem ⟨none, some
     ⟨.r13, .W32⟩, .int64 (-16)⟩ : RegOrMem .W16))),
   .instr (.regular .W32 .W64 (.cmovcc .nz (.low .rdi .W64) (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W32 .W32 (.cmovcc .nz (.low .r11 .W32) (.mem ⟨none, some
     ⟨.rbp, .W8⟩, .int64 0x600010⟩))),
   .instr (.regular .W32 .W64 (.imul none (.reg (.low .rax .W64)) (.regOrMem (.mem
     ⟨none, some ⟨.r13, .W32⟩, .int64 (-16)⟩)))),
   .instr (.regular .W32 .W32 (.imul none (.reg (.low .rdx .W32)) (.regOrMem (.mem
     ⟨none, none, .int64 0x600000⟩)))),
   .instr (.regular .W32 .W64 (.mul (.mem ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩))),
   .instr (.regular .W32 .W32 (.mul (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-16)⟩))),
   .instr (.regular .W32 .W64 (.imul1 (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W32 .W32 (.imul1 (.mem ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩))),
   .instr (.regular .W32 .W64 (.adc (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨none, some
     ⟨.r13, .W32⟩, .int64 (-16)⟩)))),
   .instr (.regular .W32 .W64 (.sbb (.reg (.low .rax .W64)) (.regOrMem (.mem
     ⟨none, none, .int64 0x600000⟩)))),
   .instr (.regular .W32 .W64 (.movsx (.reg (.low .rdx .W64)) (.mem ⟨none, some
     ⟨.rbp, .W8⟩, .int64 0x600010⟩ : RegOrMem .W32))),
   .instr (.regular .W32 .W64 (.jmp (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-16)⟩))),
   .instr (.regular .W32 .W64 (.call (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W32 .W64 (.mov (.mem ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩) (.imm
     (.int64 7)))),
   .instr (.regular .W32 .W32 (.mov (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-16)⟩) (.imm
     (.int64 7)))),
   .instr (.regular .W32 .W16 (.mov (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 7)))),
   .instr (.regular .W32 .W8 (.mov (.mem ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩) (.imm
     (.int64 7)))),
   .instr (.regular .W32 .W8 (.xor (.mem ⟨none, some ⟨.r13, .W32⟩, .int64 (-16)⟩) (.imm
     (.int64 7)))),
   .instr (.regular .W32 .W8 (.cmp (.mem ⟨none, none, .int64 0x600000⟩) (.imm (.int64 7)))),
   .instr (.regular .W32 .W64 (.imul (some (.reg (.low .rbx .W64))) (.mem ⟨none, some
     ⟨.rbp, .W8⟩, .int64 0x600010⟩) (.imm (.int64 7)))),
   .instr (.regular .W32 .W32 (.imul (some (.reg (.low .r15 .W32))) (.mem ⟨none, some
     ⟨.r13, .W32⟩, .int64 (-16)⟩) (.imm (.int64 7)))),
   .instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) (.mem ⟨some .rip, none, .int64 0x100⟩))),
   .instr (.regular .W64 .W64 (.lzcnt (.low .rdx .W64) (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W64 .W64 (.popcnt (.low .r9 .W64)
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))),
   .instr (.regular .W64 .W64 (.bsr (.low .rbx .W64) (.mem ⟨some .rip, none, .int64 0x100⟩))),
   .instr (.regular .W64 .W32 (.tzcnt (.low .rax .W32) (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W64 .W32 (.lzcnt (.low .rdx .W32)
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))),
   .instr (.regular .W64 .W32 (.popcnt (.low .r9 .W32) (.mem ⟨some .rip, none, .int64 0x100⟩))),
   .instr (.regular .W64 .W32 (.bsr (.low .rbx .W32) (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W64 .W16 (.tzcnt (.low .rax .W16)
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩))),
   .instr (.regular .W64 .W16 (.lzcnt (.low .rdx .W16) (.mem ⟨some .rip, none, .int64 0x100⟩))),
   .instr (.regular .W64 .W16 (.popcnt (.low .r9 .W16) (.mem ⟨none, none, .int64 0x600000⟩))),
   .instr (.regular .W64 .W16 (.bsr (.low .rbx .W16)
     (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩)))]

/-- The classifier accepts every instruction of `addrAnyProg`. -/
theorem addrAnyProg_classified : allInstrs addrAnyB addrAnyProg = true := by decide +kernel

theorem addrAnyProg_progIn : ProgIn S_ext addrAnyProg :=
  progIn_ext_of_addrAny addrAnyProg_classified

/-- Every instruction of `addrAnyProg` has an encoding (none of them needs a label), so no form
of the batch is in `S_ext` only vacuously through `Encodable`. -/
theorem addrAnyProg_encodes :
    (addrAnyProg.all fun d => match d with
      | .instr i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isSome
      | _ => true) = true := by
  decide +kernel

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem addrAnyB_rejects :
    [Instr.regular .W32 .W64 (.movsx (.reg (.low .rax .W64))
       (.mem ⟨some .rip, none, .int64 0⟩ : RegOrMem .W8)),
     .regular .W32 .W32 (.movsx (.reg (.low .rax .W32))
       (.mem ⟨some .rip, none, .int64 0⟩ : RegOrMem .W16)),
     .regular .W32 .W64 (.movzx (.reg (.low .rax .W64))
       (.mem ⟨some .rip, none, .int64 0⟩ : RegOrMem .W8)),
     .regular .W32 .W64 (.mov (.reg (.low .rax .W64))
       (.regOrMem (.mem ⟨some .rip, none, .int64 0⟩))),
     .regular .W32 .W64 (.lea (.low .rax .W64) ⟨some .rip, none, .int64 0⟩),
     .regular .W16 .W32 (.mov (.reg (.low .rax .W32)) (.regOrMem (.mem ⟨none, none, .int64 0⟩))),
     .regular .W32 .W64 (.mul (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W32 .W16 (.cmovcc .z (.low .rax .W16) (.mem ⟨some (.reg .rbx), none, .int64 0⟩)),
     .regular .W64 .W64 (.xor (.mem ⟨some .rip, none, .int64 0⟩) (.imm (.int64 1))),
     .regular .W32 .W64 (.tzcnt (.low .rax .W64) (.mem ⟨some (.reg .rbx), none, .int64 0⟩)),
     .regular .W32 .W32 (.popcnt (.low .rax .W32) (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0⟩)),
     .regular .W64 .W8 (.lzcnt (.low .rax .W8) (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W64 .W64 (.btc (.reg (.low .rax .W64)) (.reg (.low .rcx .W64)))].all
      (fun i => !addrAnyB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
