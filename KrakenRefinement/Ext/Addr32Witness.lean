import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Addr32

/-!
# Stage E5 (`Addr32`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`addr32Host` lays out `addr32Prog` (one or more instructions of each `S_addr32` form) at
0x401000 with the bytes the encoder emits under the default hint (`addr32Image_check`, by kernel
evaluation):

```
0x401000  67 48 8d 43 08                  lea rax, [ebx + 8]
0x401005  67 46 8d 4c 21 ff               lea r9d, [ecx + r12d - 1]
0x40100b  67 49 8d 94 b5 78 56 34 12      lea rdx, [r13d + esi*4 + 0x12345678]
0x401014  67 8d 0c 24                     lea ecx, [esp]
0x401018  67 48 8b 44 cf 10               mov rax, [edi + ecx*8 + 16]
0x40101e  67 44 8b 55 00                  mov r10d, [ebp + 0]
0x401023  67 48 89 56 f8                  mov [esi - 8], rdx
0x401028  67 43 89 04 88                  mov [r8d + r9d*4], eax
0x40102d  67 66 89 4f 02                  mov [edi + 2], cx
0x401032  67 40 88 37                     mov [edi], sil
0x401036  67 48 c7 44 24 08 ff ff ff ff   mov qword [esp + 8], -1
0x401040  67 c7 44 58 04 44 33 22 11      mov dword [eax + ebx*2 + 4], 0x11223344
0x401049  67 66 41 c7 03 07 00            mov word [r11d], 7
0x401050  67 c6 42 01 5a                  mov byte [edx + 1], 0x5a
0x401055  67 0f b6 06                     movzx eax, byte [esi]
0x401059  67 46 0f b7 7c 73 40            movzx r15d, word [ebx + r14d*2 + 0x40]
0x401060  67 80 71 03 0f                  xor byte [ecx + 3], 0x0f
0x401065  67 41 80 3c 14 ff               cmp byte [r12d + edx], -1
0x40106b  67 4c 33 44 fe 80               xor r8, [esi + edi*8 - 0x80]
0x401071  67 49 31 45 00                  xor [r13d + 0], rax
0x401076  40 0f b6 ce                     movzx ecx, sil        (aw = .W32: no 67)
0x40107a  0f b6 d4                        movzx edx, ah         (aw = .W32: no 67)
0x40107d  44 0f b7 c8                     movzx r9d, ax         (aw = .W32: no 67)
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`addr32Prog_progIn`, from the
classifier), `Encodable` (`addr32_encodable`), `R` for the start state (`rTotal`), and a Kraken
run whose step is not `False`: `lea_first_step`, from `startLea` (rbx = 2^32 - 4, pc = directive
0), one step of `lea rax, [ebx + 8]` gives rax = 4 (the 32-bit sum wraps) at directive 1.
`headline_ext_lea_witness` applies `headline_ext` to it: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 4.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `addr32Prog` under the default hint. -/
def addr32Bytes : List (List Nat) :=
  [[0x67, 0x48, 0x8D, 0x43, 0x08], [0x67, 0x46, 0x8D, 0x4C, 0x21, 0xFF],
   [0x67, 0x49, 0x8D, 0x94, 0xB5, 0x78, 0x56, 0x34, 0x12], [0x67, 0x8D, 0x0C, 0x24],
   [0x67, 0x48, 0x8B, 0x44, 0xCF, 0x10], [0x67, 0x44, 0x8B, 0x55, 0x00],
   [0x67, 0x48, 0x89, 0x56, 0xF8], [0x67, 0x43, 0x89, 0x04, 0x88],
   [0x67, 0x66, 0x89, 0x4F, 0x02], [0x67, 0x40, 0x88, 0x37],
   [0x67, 0x48, 0xC7, 0x44, 0x24, 0x08, 0xFF, 0xFF, 0xFF, 0xFF],
   [0x67, 0xC7, 0x44, 0x58, 0x04, 0x44, 0x33, 0x22, 0x11],
   [0x67, 0x66, 0x41, 0xC7, 0x03, 0x07, 0x00], [0x67, 0xC6, 0x42, 0x01, 0x5A],
   [0x67, 0x0F, 0xB6, 0x06], [0x67, 0x46, 0x0F, 0xB7, 0x7C, 0x73, 0x40],
   [0x67, 0x80, 0x71, 0x03, 0x0F], [0x67, 0x41, 0x80, 0x3C, 0x14, 0xFF],
   [0x67, 0x4C, 0x33, 0x44, 0xFE, 0x80], [0x67, 0x49, 0x31, 0x45, 0x00],
   [0x40, 0x0F, 0xB6, 0xCE], [0x0F, 0xB6, 0xD4], [0x44, 0x0F, 0xB7, 0xC8]]

/-- `addr32Prog` at 0x401000, no GOT. -/
def addr32Image : Image := ⟨0x401000, addr32Prog, addr32Bytes, []⟩

theorem addr32_noWrap : addr32Image.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem addr32Image_check : addr32Image.check = true := by decide +kernel

/-- The `Host` of `addr32Prog`. -/
@[instance_reducible] def addr32Host : Host := addr32Image.host addr32_noWrap

section
attribute [local instance] addr32Host

theorem addr32_encodable : Encodable Enc.enc (fun _ => {}) :=
  addr32Image.encodable addr32_noWrap addr32Image_check

theorem addr32Host_progIn : ProgIn S_ext Host.prog := addr32Prog_progIn

private theorem addr32_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W32 .W64
      (.lea (.low .rax .W64) ⟨some (.reg .rbx), none, .int64 8⟩)) : Directive) := rfl

private theorem addr32_next_0 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem addr32_canonical (k : Nat) (hk : k ≤ 23) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state for the `lea` run: rbx = 2^32 - 4, at directive 0. -/
def startLea : MachineState := ⟨{ regs := { rbx := 0xFFFFFFFC } }, Host.addrOf 0⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem addr32_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 23) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne addr32_encodable (addr32Image.codeConsistent addr32_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (addr32_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `lea rax, [ebx + 8]` from rbx = 2^32 - 4: the 32-bit sum wraps to 4. -/
theorem lea_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 4#64 ∧ s.pc = Host.addrOf 1)
      startLea := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 4#64 ∧ s.pc = Host.addrOf 1) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect addr32_prog_0 rfl, lea64A_instrEffect]
  refine ⟨⟨?_, addr32_next_0⟩, ?_, ?_⟩
  · decide +kernel
  · rw [addr32_next_0]; exact addr32_canonical 1 (by omega)
  · decide +kernel

end

/-- `headline_ext` on `addr32Host` from `startLea`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 4 at directive 1. -/
theorem headline_ext_lea_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := addr32Host
    ∃ σ, R Enc.enc (fun _ => {}) startLea σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 4#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := addr32Host
  obtain ⟨σ, hR⟩ := addr32_start_R hne { rbx := 0xFFFFFFFC } 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startLea σ _ addr32Host_progIn addr32_encodable hR
      lea_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startLea σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
