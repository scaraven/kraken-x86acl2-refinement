import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.T3

/-!
# Stage T3 (`S_t3`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`t3Host` lays out `t3Prog` at 0x401000 with the bytes the encoder emits under the default hint
(`t3Image_check`, by kernel evaluation; GNU `as --64` emits the same bytes for these lines):

```
0x401000  88 dc               mov ah, bl
0x401002  4d 0f b7 ca         movzx r9, r10w
0x401006  66 0f be ce         movsx cx, dh
0x40100a  66 89 f3            mov bx, si
0x40100d  66 44 8b 44 24 08   mov r8w, [rsp + 8]
0x401013  48 0f b6 c6         movzx rax, sil
0x401017  66 0f b6 dc         movzx bx, ah
0x40101b  8a 04 8b            mov al, [rbx + rcx*4]
0x40101e  66 44 0f 45 d2      cmovne r10w, dx
0x401023  b4 80               mov ah, 0x80
0x401025  66 41 b9 ff ff      mov r9w, -1
0x40102a  66 44 0f b6 0d 10 00 00 00     movzx r9w, byte [rip + 16]
0x401033  66 42 0f be 04 ed f8 ff ff ff  movsx ax, byte [r13*8 - 8]
0x40103d  66 44 0f 42 5b 02   cmovb r11w, word [rbx + 2]
0x401043  66 41 0f a3 ca      bt r10w, cx
0x401048  66 0f ba e6 11      bt si, 17
0x40104d  66 8d 53 08         lea dx, [rbx + 8]
0x401051  0f 94 43 01         sete byte [rbx + 1]
0x401055  41 0f 92 04 4c      setb byte [r12 + rcx*2]
0x40105a  66 41 51            push r9w
0x40105d  66 5a               pop dx
0x40105f  88 63 04            mov byte [rbx + 4], ah
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`t3Prog_progIn`), `Encodable`
(`t3_encodable`), `R` for the start states (`rTotal`), and a Kraken run whose step is not
`False`:
* `movHigh_first_step`: from `startMovHigh` (directive 0), one step of `mov ah, bl` writes bl into
  bits 8..15 of rax and keeps the rest: rax = 0x1111111111112211, at directive 1;
* `movsxHigh_first_step`: from `startMovsx` (dh = 0x80, directive 2), one step of `movsx cx, dh`
  gives rcx = 0x333333333333ff80 at directive 3;
* `movImmHigh_first_step`: from `startMovImm` (directive 9), one step of `mov ah, 0x80` gives
  rax = 0x1111111111118011 at directive 10;
* `cmovNe_first_step`: from `startCmov` (zf clear, directive 8), one step of `cmovne r10w, dx`
  gives r10 = 0x5555555555551234 at directive 9.
`headline_ext_movHigh_witness`, `headline_ext_movsx_witness`, `headline_ext_movImm_witness` and
`headline_ext_cmov_witness` apply `headline_ext` to them. The start states have no data memory,
so no memory or stack form is stepped here.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.T3
open KrakenRefinement.Sim.NarrowMov KrakenRefinement.Sim.NarrowMovx

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `t3Prog` under the default hint. -/
def t3Bytes : List (List Nat) :=
  [[0x88, 0xDC], [0x4D, 0x0F, 0xB7, 0xCA], [0x66, 0x0F, 0xBE, 0xCE], [0x66, 0x89, 0xF3],
   [0x66, 0x44, 0x8B, 0x44, 0x24, 0x08], [0x48, 0x0F, 0xB6, 0xC6], [0x66, 0x0F, 0xB6, 0xDC],
   [0x8A, 0x04, 0x8B], [0x66, 0x44, 0x0F, 0x45, 0xD2], [0xB4, 0x80],
   [0x66, 0x41, 0xB9, 0xFF, 0xFF], [0x66, 0x44, 0x0F, 0xB6, 0x0D, 0x10, 0x00, 0x00, 0x00],
   [0x66, 0x42, 0x0F, 0xBE, 0x04, 0xED, 0xF8, 0xFF, 0xFF, 0xFF],
   [0x66, 0x44, 0x0F, 0x42, 0x5B, 0x02], [0x66, 0x41, 0x0F, 0xA3, 0xCA],
   [0x66, 0x0F, 0xBA, 0xE6, 0x11], [0x66, 0x8D, 0x53, 0x08],
   [0x0F, 0x94, 0x43, 0x01], [0x41, 0x0F, 0x92, 0x04, 0x4C],
   [0x66, 0x41, 0x51], [0x66, 0x5A], [0x88, 0x63, 0x04]]

/-- `t3Prog` at 0x401000, no GOT. -/
def t3Image : Image := ⟨0x401000, t3Prog, t3Bytes, []⟩

theorem t3_wf : t3Image.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem t3Image_check : t3Image.check = true := by decide +kernel

/-- The `Host` of `t3Prog`. -/
@[instance_reducible] def t3Host : Host := t3Image.host t3_wf

section
attribute [local instance] t3Host

theorem t3_encodable : Encodable Enc.enc (fun _ => {}) :=
  t3Image.encodable t3_wf t3Image_check

theorem t3Host_progIn : ProgIn S_ext Host.prog := t3Prog_progIn

private theorem t3_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8 (.mov (.reg .ah)
      (.regOrMem (.reg (.low .rbx .W8))))) : Directive) := rfl

private theorem t3_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W16 (.movsx (.reg (.low .rcx .W16))
      (.reg .dh : RegOrMem .W8))) : Directive) := rfl

private theorem t3_prog_9 :
    Host.prog[9]? = some (.instr (.regular .W64 .W8 (.mov (.reg .ah) (.imm (.int64 0x80)))) :
      Directive) := rfl

private theorem t3_next_9 :
    Host.addrOf 9 + Int64.ofNat (Host.layout.instrSize 9) = Host.addrOf 10 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem t3_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem t3_next_2 :
    Host.addrOf 2 + Int64.ofNat (Host.layout.instrSize 2) = Host.addrOf 3 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem t3_canonical (k : Nat) (hk : k ≤ 11) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
    decide +kernel
  | _ + 12, h => exact absurd h (by omega)

/-- Kraken's start state for the `mov ah, bl` run, directive 0. -/
def startMovHigh : MachineState :=
  ⟨{ regs := { rax := 0x1111111111111111, rbx := 0x2222222222222222 } }, Host.addrOf 0⟩

/-- Kraken's start state for the `movsx cx, dh` run: dh = 0x80, directive 2. -/
def startMovsx : MachineState :=
  ⟨{ regs := { rcx := 0x3333333333333333, rdx := 0x4444444444448044 } }, Host.addrOf 2⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem t3_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s)
    (st : StatusFlags) (k : Nat) (hk : k ≤ 11) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d, status := st }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne t3_encodable
    (t3Image.codeConsistent t3_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (t3_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `mov ah, bl`. -/
theorem movHigh_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x1111111111112211#64 ∧
      s.pc = Host.addrOf 1) startMovHigh := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x1111111111112211#64 ∧
    s.pc = Host.addrOf 1) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3_prog_0 rfl]
  refine (movRR_instrEffect 0 startMovHigh.data _ .W64 .ah (.low .rbx .W8)).2
    ⟨⟨?_, t3_next_0⟩, ?_, ?_⟩
  · dsimp only; decide +kernel
  · dsimp only
    rw [t3_next_0]; exact t3_canonical 1 (by omega)
  · dsimp only [rspOf]; decide +kernel

/-- Kraken: one step of `movsx cx, dh` from dh = 0x80. -/
theorem movsxHigh_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rcx = 0x333333333333ff80#64 ∧
      s.pc = Host.addrOf 3) startMovsx := by
  refine .step _ (fun s => s.data.regs.get64 .rcx = 0x333333333333ff80#64 ∧
    s.pc = Host.addrOf 3) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3_prog_2 rfl]
  refine (movsx8R16_instrEffect 2 .W64 startMovsx.data _ (.low .rcx .W16) .dh).2
    ⟨⟨?_, t3_next_2⟩, ?_, ?_⟩
  · dsimp only; decide +kernel
  · dsimp only
    rw [t3_next_2]; exact t3_canonical 3 (by omega)
  · dsimp only [rspOf]; decide +kernel

/-- Kraken's start state for the `mov ah, 0x80` run, directive 9. -/
def startMovImm : MachineState :=
  ⟨{ regs := { rax := 0x1111111111111111 } }, Host.addrOf 9⟩

/-- Kraken: one step of `mov ah, 0x80`. -/
theorem movImmHigh_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x1111111111118011#64 ∧
      s.pc = Host.addrOf 10) startMovImm := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x1111111111118011#64 ∧
    s.pc = Host.addrOf 10) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3_prog_9 rfl]
  refine (movRI_instrEffect 9 startMovImm.data _ .W64 .ah (.int64 0x80)).2
    ⟨⟨?_, t3_next_9⟩, ?_, ?_⟩
  · dsimp only; decide +kernel
  · dsimp only
    rw [t3_next_9]; exact t3_canonical 10 (by omega)
  · dsimp only [rspOf]; decide +kernel

private theorem t3_prog_8 :
    Host.prog[8]? = some (.instr (.regular .W64 .W16 (.cmovcc .nz (.low .r10 .W16)
      (.reg (.low .rdx .W16)))) : Directive) := rfl

private theorem t3_next_8 :
    Host.addrOf 8 + Int64.ofNat (Host.layout.instrSize 8) = Host.addrOf 9 := by
  simp only [Image.host_addrOf]; decide +kernel

/-- Kraken's start state for the `cmovne r10w, dx` run: zf clear, directive 8. -/
def startCmov : MachineState :=
  ⟨{ regs := { r10 := 0x5555555555555555, rdx := 0x4444444444441234 },
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false } },
   Host.addrOf 8⟩

/-- Kraken: one step of `cmovne r10w, dx` with zf clear moves dx into r10w. -/
theorem cmovNe_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .r10 = 0x5555555555551234#64 ∧
      s.pc = Host.addrOf 9) startCmov := by
  refine .step _ (fun s => s.data.regs.get64 .r10 = 0x5555555555551234#64 ∧
    s.pc = Host.addrOf 9) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3_prog_8 rfl]
  refine (cmov16RR_instrEffect 8 .W64 .nz (.low .r10 .W16) (.low .rdx .W16) startCmov.data _).2
    ⟨⟨?_, t3_next_8⟩, ?_, ?_⟩
  · dsimp only; decide +kernel
  · dsimp only
    rw [t3_next_8]; exact t3_canonical 9 (by omega)
  · dsimp only [rspOf]; decide +kernel

end

/-- `headline_ext` on `t3Host` from `startMovHigh`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 0x1111111111112211 at directive 1. -/
theorem headline_ext_movHigh_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startMovHigh σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x1111111111112211#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ := t3_start_R hne { rax := 0x1111111111111111, rbx := 0x2222222222222222 }
    startMovHigh.data.status 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMovHigh σ _ t3Host_progIn t3_encodable hR
      movHigh_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMovHigh σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startMovsx`: a model run of at least one step to a state
`R`-related to a Kraken state with rcx = 0x333333333333ff80 at directive 3. -/
theorem headline_ext_movsx_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startMovsx σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rcx = 0x333333333333ff80#64 ∧
        s'.pc = Host.addrOf 3 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ := t3_start_R hne { rcx := 0x3333333333333333, rdx := 0x4444444444448044 }
    startMovsx.data.status 2 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrcx, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMovsx σ _ t3Host_progIn t3_encodable hR
      movsxHigh_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrcx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMovsx σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrcx (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startMovImm`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 0x1111111111118011 at directive 10. -/
theorem headline_ext_movImm_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startMovImm σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x1111111111118011#64 ∧
        s'.pc = Host.addrOf 10 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ := t3_start_R hne { rax := 0x1111111111111111 } startMovImm.data.status 9
    (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMovImm σ _ t3Host_progIn t3_encodable hR
      movImmHigh_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMovImm σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startCmov`: a model run of at least one step to a state
`R`-related to a Kraken state with r10 = 0x5555555555551234 at directive 9. -/
theorem headline_ext_cmov_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startCmov σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .r10 = 0x5555555555551234#64 ∧
        s'.pc = Host.addrOf 9 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ := t3_start_R hne { r10 := 0x5555555555555555, rdx := 0x4444444444441234 }
    startCmov.data.status 8 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hr10, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startCmov σ _ t3Host_progIn t3_encodable hR
      cmovNe_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr10, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startCmov σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hr10 (by decide +kernel)

end KrakenRefinement.Ext
