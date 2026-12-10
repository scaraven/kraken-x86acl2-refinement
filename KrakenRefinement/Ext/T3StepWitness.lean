import KrakenRefinement.Ext.T3Witness
import KrakenRefinement.Ext.RepWitness

/-!
# Stage F: a Kraken step through `headline_ext` for each `S_t3` disjunct `T3Witness` does not step

`T3Witness` steps 4 of the 21 disjuncts of `S_t3` (`NarrowMovRR .W8`, `Movsx8R16`,
`NarrowMovRI .W8`, `Cmov16RR`). This file steps the other 17, each the same way: a start state, a
one-step Kraken run (`*_first_step`) whose post is false at the start state, and
`headline_ext_*_witness`, which applies `headline_ext` to it and shows the model run has at least
one step.

Sixteen of them run on `t3Host` (the bytes of `T3Witness`, checked there against GNU `as`), at the
directive of `t3Prog` that has the form (`dir  form  instruction`, then the start values and the
post), with the 16 data bytes `t3Data` at 0x600000 (`t3Mem`):

```
  5  Movzx8R64           movzx rax, sil
     start: sil = 0xF3; post: rax = 0xF3
  1  Movzx16R64          movzx r9, r10w
     start: r10w = 0x8001; post: r9 = 0x8001
  6  Movzx8R16           movzx bx, ah
     start: ah = 0xAB; post: bx = 0x00AB
  3  NarrowMovRR .W16    mov bx, si
     start: si = 0xBEEF; post: bx = 0xBEEF
  4  NarrowMovLoad .W16  mov r8w, [rsp + 8]
     start: rsp = 0x600000; post: r8w = 0x1A09
  7  NarrowMovLoad .W8   mov al, [rbx + rcx*4]
     start: rbx = 0x600000, rcx = 1; post: al = 0xC5
 10  NarrowMovRI .W16    mov r9w, -1
     start: -; post: r9w = 0xFFFF
 12  Movsx8M16           movsx ax, byte [r13*8 - 8]
     start: r13 = 0xC0001; post: ax = 0xFF81
 13  Cmov16M             cmovb r11w, word [rbx + 2]
     start: cf = 1, rbx = 0x600000; post: r11w = 0xB4A3
 14  Bt.BtRR16           bt r10w, cx
     start: r10w = 0x8000, cx = 0x1F; post: cf = 1
 15  Bt.BtRI16           bt si, 17
     start: si = 0x0002; post: cf = 1
 16  Lea16               lea dx, [rbx + 8]
     start: rbx = 0x12345678ABCDFFFC; post: dx = 0x0004
 17  SetccM              sete byte [rbx + 1]
     start: zf = 1, rbx = 0x600000; post: [0x600001] = 1
 19  Push16              push r9w
     start: rsp = 0x600010, r9w = 0xBEEF; post: [0x60000e] = ef be, rsp = 0x60000e
 20  Pop16               pop dx
     start: rsp = 0x600000; post: dx = 0x9281, rsp = 0x600002
 21  MovStore8R          mov byte [rbx + 4], ah
     start: ah = 0xAB, rbx = 0x600000; post: [0x600004] = 0xAB
```

The register posts state the whole 64-bit register (the upper bytes kept, or zeroed by `movzx r64`).
Every start state has cf = zf = 0 except where the table says otherwise.

The seventeenth, `Movzx8M16`, is directive 11 of `t3Prog`, `movzx r9w, byte [rip + 16]`: its
operand 0x401043 is a code byte of `t3Host`, which no data memory may contain (`CodeDisjoint`), so
Kraken cannot step it there. `t3RipHost` lays out the one-directive program `t3RipProg`:

```
0x401000  66 44 0f b6 0d f7 ef 1f 00     movzx r9w, byte [rip + 0x1feff7]
```

(GNU `as --64` emits the same bytes; `t3RipImage_check` checks the encoder's), whose operand is
0x401009 + 0x1feff7 = 0x600000: `movzxRip_first_step` loads the byte 0x81 there into r9w
(r9 = 0x9999999999990081), and `headline_ext_movzxRip_witness` applies `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.T3
open KrakenRefinement.Sim.NarrowMov KrakenRefinement.Sim.NarrowMovx KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.Rep KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Ext

/-- The 16 data bytes of every start state below. -/
def t3Data : List UInt8 :=
  [0x81, 0x92, 0xA3, 0xB4, 0xC5, 0xD6, 0xE7, 0xF8, 0x09, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E, 0x6F, 0x70]

/-- The data memory of every start state below: `t3Data` at 0x600000. -/
def t3Mem : DataMem := t3Data.At (0x600000 : BitVec 64)

local macro "mem_eval " s:ident : tactic => `(tactic| rep_mem_eval [$s:ident, t3Mem, t3Data])

/-- Closes the goals left after a step: the post's conjuncts, the next pc and `CanonSucc`. -/
local macro "t3m_close " s:ident : tactic => `(tactic| first
  | rfl
  | (simp only [Image.host_addrOf]; decide +kernel)
  | decide +kernel
  | exact (by decide +kernel : Canonical (rspOf ($s:ident).data))
  | (dsimp only; simp only [Image.host_addrOf]; decide +kernel)
  | (dsimp only [rspOf]; decide +kernel)
  | mem_eval $s)

theorem t3_end : t3Image.base + (t3Image.exeProg.map (·.size)).sum = 0x401062 := by
  decide +kernel

/-- No code byte of `t3Host` is in `t3Mem` (0x600000-0x60000f). -/
theorem t3Mem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    @CodeDisjoint t3Host Enc.enc hints t3Mem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt t3_wf t3_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [t3Data] at h2
    omega

section
attribute [local instance] t3Host

private theorem t3m_canonical (k : Nat) (hk : k ≤ 22) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ =>
    decide +kernel
  | _ + 23, h => exact absurd h (by omega)

/-- `R` holds for a start state with data memory `t3Mem` at a directive address of `t3Host`. -/
theorem t3m_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s)
    (st : StatusFlags) (k : Nat) (hk : k ≤ 21) :
    ∃ σ, R Enc.enc (fun _ => {})
      ⟨{ regs := d, status := st, dmem := t3Mem }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne t3_encodable (t3Image.codeConsistent t3_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [t3Data] at h
      exact canonical_of_lt (by omega))
    (t3m_canonical k (by omega)) (t3Mem_codeDisjoint _)

private theorem t3m_prog_5 :
    Host.prog[5]? = some (.instr
      (.regular .W64 .W64 (.movzx (.reg (.low .rax .W64)) (.reg (.low .rsi .W8) : RegOrMem .W8)))
          : Directive) := rfl

/-- Kraken's start state for the `movzx rax, sil` run (Movzx8R64), directive 5. -/
def startT3Movzx8R64 : MachineState :=
  ⟨{ regs := { rax := 0x1111111111111111, rsi := 0x22222222222222F3 },
     dmem := t3Mem }, Host.addrOf 5⟩

/-- The post of the `movzx rax, sil` run. -/
def t3Movzx8R64Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rax = 0xF3#64 ∧
    s.pc = Host.addrOf 6

/-- Kraken: one step of `movzx rax, sil` zero-extends sil = 0xF3: rax = 0xF3. -/
theorem movzx8R64_first_step : Eventually step1C t3Movzx8R64Post startT3Movzx8R64 := by
  refine .step _ t3Movzx8R64Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_5 rfl]
  refine (movzx8R64_instrEffect 5 .W64 startT3Movzx8R64.data _ .rax .rsi).2 ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3Movzx8R64

private theorem t3m_prog_1 :
    Host.prog[1]? = some (.instr
      (.regular .W64 .W64 (.movzx (.reg (.low .r9 .W64)) (.reg (.low .r10 .W16) : RegOrMem .W16)))
          : Directive) := rfl

/-- Kraken's start state for the `movzx r9, r10w` run (Movzx16R64), directive 1. -/
def startT3Movzx16R64 : MachineState :=
  ⟨{ regs := { r9 := 0x9999999999999999, r10 := 0xAAAAAAAAAAAA8001 },
     dmem := t3Mem }, Host.addrOf 1⟩

/-- The post of the `movzx r9, r10w` run. -/
def t3Movzx16R64Post (s : MachineState) : Prop :=
  s.data.regs.get64 .r9 = 0x8001#64 ∧
    s.pc = Host.addrOf 2

/-- Kraken: one step of `movzx r9, r10w` zero-extends r10w = 0x8001: r9 = 0x8001. -/
theorem movzx16R64_first_step : Eventually step1C t3Movzx16R64Post startT3Movzx16R64 := by
  refine .step _ t3Movzx16R64Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_1 rfl]
  refine (movzx16R64_instrEffect 1 .W64 startT3Movzx16R64.data _ .r9 .r10).2 ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3Movzx16R64

private theorem t3m_prog_6 :
    Host.prog[6]? = some (.instr
      (.regular .W64 .W16 (.movzx (.reg (.low .rbx .W16)) (.reg .ah : RegOrMem .W8))) : Directive)
          := rfl

/-- Kraken's start state for the `movzx bx, ah` run (Movzx8R16), directive 6. -/
def startT3Movzx8R16 : MachineState :=
  ⟨{ regs := { rax := 0x111111111111AB11, rbx := 0x3333333333333333 },
     dmem := t3Mem }, Host.addrOf 6⟩

/-- The post of the `movzx bx, ah` run. -/
def t3Movzx8R16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rbx = 0x33333333333300AB#64 ∧
    s.pc = Host.addrOf 7

/-- Kraken: one step of `movzx bx, ah` from ah = 0xAB writes bx = 0x00AB and keeps the rest of rbx.
-/
theorem movzx8R16_first_step : Eventually step1C t3Movzx8R16Post startT3Movzx8R16 := by
  refine .step _ t3Movzx8R16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_6 rfl]
  refine (movzx8R16_instrEffect 6 .W64 startT3Movzx8R16.data _ (.low .rbx .W16) .ah).2 ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3Movzx8R16

private theorem t3m_prog_3 :
    Host.prog[3]? = some (.instr
      (.regular .W64 .W16 (.mov (.reg (.low .rbx .W16)) (.regOrMem (.reg (.low .rsi .W16))))) :
          Directive) := rfl

/-- Kraken's start state for the `mov bx, si` run (NarrowMovRR .W16), directive 3. -/
def startT3MovRR16 : MachineState :=
  ⟨{ regs := { rbx := 0x3333333333333333, rsi := 0x666666666666BEEF },
     dmem := t3Mem }, Host.addrOf 3⟩

/-- The post of the `mov bx, si` run. -/
def t3MovRR16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rbx = 0x333333333333BEEF#64 ∧
    s.pc = Host.addrOf 4

/-- Kraken: one step of `mov bx, si` writes si into bx and keeps the rest of rbx. -/
theorem movRR16_first_step : Eventually step1C t3MovRR16Post startT3MovRR16 := by
  refine .step _ t3MovRR16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_3 rfl]
  refine (movRR_instrEffect 3 startT3MovRR16.data _ .W64 (.low .rbx .W16) (.low .rsi .W16)).2 ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3MovRR16

private theorem t3m_prog_4 :
    Host.prog[4]? = some (.instr
      (.regular .W64 .W16 (.mov (.reg (.low .r8 .W16)) (.regOrMem (.mem ⟨some (.reg .rsp), none,
          .int64 8⟩)))) : Directive) := rfl

/-- Kraken's start state for the `mov r8w, [rsp + 8]` run (NarrowMovLoad .W16), directive 4. -/
def startT3MovLoad16 : MachineState :=
  ⟨{ regs := { rsp := 0x600000, r8 := 0x8888888888888888 },
     dmem := t3Mem }, Host.addrOf 4⟩

/-- The post of the `mov r8w, [rsp + 8]` run. -/
def t3MovLoad16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .r8 = 0x8888888888881A09#64 ∧
    s.pc = Host.addrOf 5

/-- Kraken: one step of `mov r8w, [rsp + 8]` from rsp = 0x600000 loads `09 1a`: r8w = 0x1A09. -/
theorem movLoad16_first_step : Eventually step1C t3MovLoad16Post startT3MovLoad16 := by
  refine .step _ t3MovLoad16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_4 rfl]
  refine (movLoad_instrEffect 4 startT3MovLoad16.data _ (.low .r8 .W16) .rsp none (.int64 8)).2 ?_
  rw [show krAddrIx startT3MovLoad16.data.regs .rsp none (.int64 8)
      ⟨Host.addrOf 4, Host.addrOf 4 + Int64.ofNat (Host.layout.instrSize 4)⟩ = 0x600008#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0x09, 0x1A]) (by mem_eval startT3MovLoad16) ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3MovLoad16

private theorem t3m_prog_7 :
    Host.prog[7]? = some (.instr
      (.regular .W64 .W8 (.mov (.reg (.low .rax .W8)) (.regOrMem (.mem ⟨some (.reg .rbx), some
          ⟨.rcx, .W32⟩, .int64 0⟩)))) : Directive) := rfl

/-- Kraken's start state for the `mov al, [rbx + rcx*4]` run (NarrowMovLoad .W8), directive 7. -/
def startT3MovLoad8 : MachineState :=
  ⟨{ regs := { rax := 0x1111111111111111, rbx := 0x600000, rcx := 1 },
     dmem := t3Mem }, Host.addrOf 7⟩

/-- The post of the `mov al, [rbx + rcx*4]` run. -/
def t3MovLoad8Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rax = 0x11111111111111C5#64 ∧
    s.pc = Host.addrOf 8

/-- Kraken: one step of `mov al, [rbx + rcx*4]` from rbx = 0x600000, rcx = 1 loads the byte 0xC5 at
0x600004 into al. -/
theorem movLoad8_first_step : Eventually step1C t3MovLoad8Post startT3MovLoad8 := by
  refine .step _ t3MovLoad8Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_7 rfl]
  refine (movLoad_instrEffect 7
    startT3MovLoad8.data _ (.low .rax .W8) .rbx (some ⟨.rcx, .W32⟩) (.int64 0)).2 ?_
  rw [show krAddrIx startT3MovLoad8.data.regs .rbx (some ⟨.rcx, .W32⟩) (.int64 0)
      ⟨Host.addrOf 7, Host.addrOf 7 + Int64.ofNat (Host.layout.instrSize 7)⟩ = 0x600004#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0xC5]) (by mem_eval startT3MovLoad8) ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3MovLoad8

private theorem t3m_prog_10 :
    Host.prog[10]? = some (.instr
      (.regular .W64 .W16 (.mov (.reg (.low .r9 .W16)) (.imm (.int64 (-1))))) : Directive) := rfl

/-- Kraken's start state for the `mov r9w, -1` run (NarrowMovRI .W16), directive 10. -/
def startT3MovRI16 : MachineState :=
  ⟨{ regs := { r9 := 0x9999999999999999 },
     dmem := t3Mem }, Host.addrOf 10⟩

/-- The post of the `mov r9w, -1` run. -/
def t3MovRI16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .r9 = 0x999999999999FFFF#64 ∧
    s.pc = Host.addrOf 11

/-- Kraken: one step of `mov r9w, -1` writes 0xFFFF into r9w and keeps the rest of r9. -/
theorem movRI16_first_step : Eventually step1C t3MovRI16Post startT3MovRI16 := by
  refine .step _ t3MovRI16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_10 rfl]
  refine (movRI_instrEffect 10 startT3MovRI16.data _ .W64 (.low .r9 .W16) (.int64 (-1))).2 ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3MovRI16

private theorem t3m_prog_12 :
    Host.prog[12]? = some (.instr
      (.regular .W64 .W16 (.movsx (.reg (.low .rax .W16))
        (.mem ⟨none, some ⟨.r13, .W64⟩, .int64
          (-8)⟩ : RegOrMem .W8))) : Directive) := rfl

/-- Kraken's start state for the `movsx ax, byte [r13*8 - 8]` run (Movsx8M16), directive 12. -/
def startT3Movsx8M16 : MachineState :=
  ⟨{ regs := { rax := 0x1111111111111111, r13 := 0xC0001 },
     dmem := t3Mem }, Host.addrOf 12⟩

/-- The post of the `movsx ax, byte [r13*8 - 8]` run. -/
def t3Movsx8M16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rax = 0x111111111111FF81#64 ∧
    s.pc = Host.addrOf 13

/-- Kraken: one step of `movsx ax, byte [r13*8 - 8]` from r13 = 0xC0001 sign-extends the byte 0x81
at 0x600000: ax = 0xFF81. -/
theorem movsx8M16_first_step : Eventually step1C t3Movsx8M16Post startT3Movsx8M16 := by
  refine .step _ t3Movsx8M16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_12 rfl]
  refine (movsx8M16_instrEffect 12
    startT3Movsx8M16.data _ (.low .rax .W16) ⟨none, some ⟨.r13, .W64⟩, .int64 (-8)⟩).2 ?_
  rw [show krAddrAny startT3Movsx8M16.data.regs ⟨none, some ⟨.r13, .W64⟩, .int64 (-8)⟩
      ⟨Host.addrOf 12, Host.addrOf 12 + Int64.ofNat (Host.layout.instrSize 12)⟩ = 0x600000#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0x81]) (by mem_eval startT3Movsx8M16) ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3Movsx8M16

private theorem t3m_prog_13 :
    Host.prog[13]? = some (.instr
      (.regular .W64 .W16 (.cmovcc .c (.low .r11 .W16)
        (.mem ⟨some (.reg .rbx), none, .int64 2⟩)))
          : Directive) := rfl

/-- Kraken's start state for the `cmovb r11w, word [rbx + 2]` run (Cmov16M), directive 13. -/
def startT3Cmov16M : MachineState :=
  ⟨{ regs := { rbx := 0x600000, r11 := 0xBBBBBBBBBBBBBBBB },
     status := { cf := true, pf := false, af := false, zf := false, sf := false, of := false },
     dmem := t3Mem }, Host.addrOf 13⟩

/-- The post of the `cmovb r11w, word [rbx + 2]` run. -/
def t3Cmov16MPost (s : MachineState) : Prop :=
  s.data.regs.get64 .r11 = 0xBBBBBBBBBBBBB4A3#64 ∧
    s.pc = Host.addrOf 14

/-- Kraken: one step of `cmovb r11w, word [rbx + 2]` with cf set, rbx = 0x600000, loads `a3 b4`:
r11w = 0xB4A3. -/
theorem cmov16M_first_step : Eventually step1C t3Cmov16MPost startT3Cmov16M := by
  refine .step _ t3Cmov16MPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_13 rfl]
  refine (cmov16M_instrEffect 13 .c (.low .r11 .W16) ⟨some (.reg .rbx), none, .int64 2⟩
    startT3Cmov16M.data _).2 ?_
  rw [show krAddrAny startT3Cmov16M.data.regs ⟨some (.reg .rbx), none, .int64 2⟩
      ⟨Host.addrOf 13, Host.addrOf 13 + Int64.ofNat (Host.layout.instrSize 13)⟩ = 0x600002#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0xA3, 0xB4]) (by mem_eval startT3Cmov16M) ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3Cmov16M

private theorem t3m_prog_14 :
    Host.prog[14]? = some (.instr
      (.regular .W64 .W16 (.bt (.low .r10 .W16) (.reg (.low .rcx .W16)))) : Directive) := rfl

/-- Kraken's start state for the `bt r10w, cx` run (Bt.BtRR16), directive 14. -/
def startT3BtRR16 : MachineState :=
  ⟨{ regs := { rcx := 0xCCCCCCCCCCCC001F, r10 := 0xAAAAAAAAAAAA8000 },
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false },
     dmem := t3Mem }, Host.addrOf 14⟩

/-- The post of the `bt r10w, cx` run. -/
def t3BtRR16Post (s : MachineState) : Prop :=
  s.data.status.cf = true ∧
    s.pc = Host.addrOf 15

/-- Kraken: one step of `bt r10w, cx` with cx = 0x1F (bit 15) and r10w = 0x8000 sets cf. -/
theorem btRR16_first_step : Eventually step1C t3BtRR16Post startT3BtRR16 := by
  refine .step _ t3BtRR16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_14 rfl]
  refine (Bt.btRR16_instrEffect 14 .W64 .r10 .rcx startT3BtRR16.data _).2 fun st => ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3BtRR16

private theorem t3m_prog_15 :
    Host.prog[15]? = some (.instr
      (.regular .W64 .W16 (.bt (.low .rsi .W16) (.imm (.int64 17)))) : Directive) := rfl

/-- Kraken's start state for the `bt si, 17` run (Bt.BtRI16), directive 15. -/
def startT3BtRI16 : MachineState :=
  ⟨{ regs := { rsi := 0x6666666666660002 },
     status := { cf := false, pf := false, af := false, zf := false, sf := false, of := false },
     dmem := t3Mem }, Host.addrOf 15⟩

/-- The post of the `bt si, 17` run. -/
def t3BtRI16Post (s : MachineState) : Prop :=
  s.data.status.cf = true ∧
    s.pc = Host.addrOf 16

/-- Kraken: one step of `bt si, 17` (bit 17 mod 16 = 1) with si = 0x0002 sets cf. -/
theorem btRI16_first_step : Eventually step1C t3BtRI16Post startT3BtRI16 := by
  refine .step _ t3BtRI16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_15 rfl]
  refine (Bt.btRI16_instrEffect 15 .W64 .rsi (.int64 17) startT3BtRI16.data _).2 fun st => ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3BtRI16

private theorem t3m_prog_16 :
    Host.prog[16]? = some (.instr
      (.regular .W64 .W16 (.lea (.low .rdx .W16) ⟨some (.reg .rbx), none, .int64 8⟩)) :
        Directive)
          := rfl

/-- Kraken's start state for the `lea dx, [rbx + 8]` run (Lea16), directive 16. -/
def startT3Lea16 : MachineState :=
  ⟨{ regs := { rdx := 0x4444444444444444, rbx := 0x12345678ABCDFFFC },
     dmem := t3Mem }, Host.addrOf 16⟩

/-- The post of the `lea dx, [rbx + 8]` run. -/
def t3Lea16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rdx = 0x4444444444440004#64 ∧
    s.pc = Host.addrOf 17

/-- Kraken: one step of `lea dx, [rbx + 8]` from rbx = 0x12345678ABCDFFFC writes the low 16 bits of
the sum, 0x0004, into dx. -/
theorem lea16_first_step : Eventually step1C t3Lea16Post startT3Lea16 := by
  refine .step _ t3Lea16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_16 rfl]
  refine (lea16_instrEffect 16 (.low .rdx .W16) ⟨some (.reg .rbx), none, .int64 8⟩
    startT3Lea16.data _).2 ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3Lea16

private theorem t3m_prog_17 :
    Host.prog[17]? = some (.instr
      (.regular .W64 .W8 (.setcc .z (.mem ⟨some (.reg .rbx), none, .int64 1⟩))) : Directive) :=
    rfl

/-- Kraken's start state for the `sete byte [rbx + 1]` run (SetccM), directive 17. -/
def startT3SetccM : MachineState :=
  ⟨{ regs := { rbx := 0x600000 },
     status := { cf := false, pf := false, af := false, zf := true, sf := false, of := false },
     dmem := t3Mem }, Host.addrOf 17⟩

/-- The post of the `sete byte [rbx + 1]` run. -/
def t3SetccMPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600001 1 = some [1] ∧
    s.pc = Host.addrOf 18

/-- Kraken: one step of `sete byte [rbx + 1]` with zf set, rbx = 0x600000, stores 1 at 0x600001. -/
theorem setccM_first_step : Eventually step1C t3SetccMPost startT3SetccM := by
  refine .step _ t3SetccMPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_17 rfl]
  refine (setccM_instrEffect 17 .z ⟨some (.reg .rbx), none, .int64 1⟩ startT3SetccM.data _).2 ?_
  rw [show krAddrAny startT3SetccM.data.regs ⟨some (.reg .rbx), none, .int64 1⟩
      ⟨Host.addrOf 17, Host.addrOf 17 + Int64.ofNat (Host.layout.instrSize 17)⟩ = 0x600001#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine storeW_intro (bs := [0x92]) (by mem_eval startT3SetccM) ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3SetccM

private theorem t3m_prog_19 :
    Host.prog[19]? = some (.instr
      (.regular .W64 .W16 (.push (.regOrMem (.reg (.low .r9 .W16))))) : Directive) := rfl

/-- Kraken's start state for the `push r9w` run (Push16), directive 19. -/
def startT3Push16 : MachineState :=
  ⟨{ regs := { rsp := 0x600010, r9 := 0x999999999999BEEF },
     dmem := t3Mem }, Host.addrOf 19⟩

/-- The post of the `push r9w` run. -/
def t3Push16Post (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x60000E 2 = some [0xEF, 0xBE] ∧
    s.data.regs.get64 .rsp = 0x60000E#64 ∧
    s.pc = Host.addrOf 20

/-- Kraken: one step of `push r9w` from rsp = 0x600010 stores `ef be` at 0x60000e and gives rsp =
0x60000e. -/
theorem push16_first_step : Eventually step1C t3Push16Post startT3Push16 := by
  refine .step _ t3Push16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_19 rfl]
  refine (push16_instrEffect 19 .W64 .r9 startT3Push16.data _).2 ?_
  refine storeW_intro (bs := [0x6F, 0x70]) (by mem_eval startT3Push16) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3Push16

private theorem t3m_prog_20 :
    Host.prog[20]? = some (.instr
      (.regular .W64 .W16 (.pop (.reg (.low .rdx .W16)))) : Directive) := rfl

/-- Kraken's start state for the `pop dx` run (Pop16), directive 20. -/
def startT3Pop16 : MachineState :=
  ⟨{ regs := { rdx := 0x4444444444444444, rsp := 0x600000 },
     dmem := t3Mem }, Host.addrOf 20⟩

/-- The post of the `pop dx` run. -/
def t3Pop16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rdx = 0x4444444444449281#64 ∧
    s.data.regs.get64 .rsp = 0x600002#64 ∧
    s.pc = Host.addrOf 21

/-- Kraken: one step of `pop dx` from rsp = 0x600000 loads `81 92`: dx = 0x9281, rsp = 0x600002. -/
theorem pop16_first_step : Eventually step1C t3Pop16Post startT3Pop16 := by
  refine .step _ t3Pop16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_20 rfl]
  refine (pop16_instrEffect 20 .W64 .rdx startT3Pop16.data _).2 ?_
  refine load_intro (bs := [0x81, 0x92]) (by mem_eval startT3Pop16) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3Pop16

private theorem t3m_prog_21 :
    Host.prog[21]? = some (.instr
      (.regular .W64 .W8 (.mov (.mem ⟨some (.reg .rbx), none, .int64 4⟩)
        (.regOrMem (.reg .ah))))
          : Directive) := rfl

/-- Kraken's start state for the `mov byte [rbx + 4], ah` run (MovStore8R), directive 21. -/
def startT3MovStore8 : MachineState :=
  ⟨{ regs := { rax := 0x111111111111AB11, rbx := 0x600000 },
     dmem := t3Mem }, Host.addrOf 21⟩

/-- The post of the `mov byte [rbx + 4], ah` run. -/
def t3MovStore8Post (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600004 1 = some [0xAB] ∧
    s.pc = Host.addrOf 22

/-- Kraken: one step of `mov byte [rbx + 4], ah` from ah = 0xAB, rbx = 0x600000 stores 0xAB at
0x600004. -/
theorem movStore8_first_step : Eventually step1C t3MovStore8Post startT3MovStore8 := by
  refine .step _ t3MovStore8Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3m_prog_21 rfl]
  refine (movStore8R_instrEffect 21 .ah ⟨some (.reg .rbx), none, .int64 4⟩
    startT3MovStore8.data _).2 ?_
  rw [show krAddrAny startT3MovStore8.data.regs ⟨some (.reg .rbx), none, .int64 4⟩
      ⟨Host.addrOf 21, Host.addrOf 21 + Int64.ofNat (Host.layout.instrSize 21)⟩ = 0x600004#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine storeW_intro (bs := [0xC5]) (by mem_eval startT3MovStore8) ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3MovStore8

end

/-- `headline_ext` on `t3Host` from `startT3Movzx8R64` (Movzx8R64, `movzx rax, sil`): a model run of
at least one step to a state `R`-related to a Kraken state satisfying `t3Movzx8R64Post`. -/
theorem headline_ext_movzx8R64_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3Movzx8R64 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3Movzx8R64Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3Movzx8R64.data.regs startT3Movzx8R64.data.status 5 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3Movzx8R64 σ _ t3Host_progIn t3_encodable hR
      movzx8R64_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3Movzx8R64 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3Movzx16R64` (Movzx16R64, `movzx r9, r10w`): a model run
of at least one step to a state `R`-related to a Kraken state satisfying `t3Movzx16R64Post`. -/
theorem headline_ext_movzx16R64_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3Movzx16R64 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3Movzx16R64Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3Movzx16R64.data.regs startT3Movzx16R64.data.status 1 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3Movzx16R64 σ _ t3Host_progIn t3_encodable hR
      movzx16R64_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3Movzx16R64 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3Movzx8R16` (Movzx8R16, `movzx bx, ah`): a model run of
at least one step to a state `R`-related to a Kraken state satisfying `t3Movzx8R16Post`. -/
theorem headline_ext_movzx8R16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3Movzx8R16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3Movzx8R16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3Movzx8R16.data.regs startT3Movzx8R16.data.status 6 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3Movzx8R16 σ _ t3Host_progIn t3_encodable hR
      movzx8R16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3Movzx8R16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3MovRR16` (NarrowMovRR .W16, `mov bx, si`): a model run
of at least one step to a state `R`-related to a Kraken state satisfying `t3MovRR16Post`. -/
theorem headline_ext_movRR16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3MovRR16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3MovRR16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3MovRR16.data.regs startT3MovRR16.data.status 3 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3MovRR16 σ _ t3Host_progIn t3_encodable hR
      movRR16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3MovRR16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3MovLoad16` (NarrowMovLoad .W16, `mov r8w, [rsp + 8]`): a
model run of at least one step to a state `R`-related to a Kraken state satisfying
`t3MovLoad16Post`. -/
theorem headline_ext_movLoad16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3MovLoad16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3MovLoad16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3MovLoad16.data.regs startT3MovLoad16.data.status 4 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3MovLoad16 σ _ t3Host_progIn t3_encodable hR
      movLoad16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3MovLoad16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3MovLoad8` (NarrowMovLoad .W8, `mov al, [rbx + rcx*4]`):
a model run of at least one step to a state `R`-related to a Kraken state satisfying
`t3MovLoad8Post`. -/
theorem headline_ext_movLoad8_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3MovLoad8 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3MovLoad8Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3MovLoad8.data.regs startT3MovLoad8.data.status 7 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3MovLoad8 σ _ t3Host_progIn t3_encodable hR
      movLoad8_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3MovLoad8 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3MovRI16` (NarrowMovRI .W16, `mov r9w, -1`): a model run
of at least one step to a state `R`-related to a Kraken state satisfying `t3MovRI16Post`. -/
theorem headline_ext_movRI16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3MovRI16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3MovRI16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3MovRI16.data.regs startT3MovRI16.data.status 10 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3MovRI16 σ _ t3Host_progIn t3_encodable hR
      movRI16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3MovRI16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3Movsx8M16` (Movsx8M16, `movsx ax, byte [r13*8 - 8]`): a
model run of at least one step to a state `R`-related to a Kraken state satisfying
`t3Movsx8M16Post`. -/
theorem headline_ext_movsx8M16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3Movsx8M16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3Movsx8M16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3Movsx8M16.data.regs startT3Movsx8M16.data.status 12 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3Movsx8M16 σ _ t3Host_progIn t3_encodable hR
      movsx8M16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3Movsx8M16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3Cmov16M` (Cmov16M, `cmovb r11w, word [rbx + 2]`): a
model run of at least one step to a state `R`-related to a Kraken state satisfying `t3Cmov16MPost`.
-/
theorem headline_ext_cmov16M_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3Cmov16M σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3Cmov16MPost s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3Cmov16M.data.regs startT3Cmov16M.data.status 13 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3Cmov16M σ _ t3Host_progIn t3_encodable hR
      cmov16M_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3Cmov16M σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3BtRR16` (Bt.BtRR16, `bt r10w, cx`): a model run of at
least one step to a state `R`-related to a Kraken state satisfying `t3BtRR16Post`. -/
theorem headline_ext_btRR16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3BtRR16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3BtRR16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3BtRR16.data.regs startT3BtRR16.data.status 14 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3BtRR16 σ _ t3Host_progIn t3_encodable hR
      btRR16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3BtRR16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3BtRI16` (Bt.BtRI16, `bt si, 17`): a model run of at
least one step to a state `R`-related to a Kraken state satisfying `t3BtRI16Post`. -/
theorem headline_ext_btRI16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3BtRI16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3BtRI16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3BtRI16.data.regs startT3BtRI16.data.status 15 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3BtRI16 σ _ t3Host_progIn t3_encodable hR
      btRI16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3BtRI16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3Lea16` (Lea16, `lea dx, [rbx + 8]`): a model run of at
least one step to a state `R`-related to a Kraken state satisfying `t3Lea16Post`. -/
theorem headline_ext_lea16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3Lea16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3Lea16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3Lea16.data.regs startT3Lea16.data.status 16 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3Lea16 σ _ t3Host_progIn t3_encodable hR
      lea16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3Lea16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3SetccM` (SetccM, `sete byte [rbx + 1]`): a model run of
at least one step to a state `R`-related to a Kraken state satisfying `t3SetccMPost`. -/
theorem headline_ext_setccM_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3SetccM σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3SetccMPost s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3SetccM.data.regs startT3SetccM.data.status 17 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3SetccM σ _ t3Host_progIn t3_encodable hR
      setccM_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3SetccM σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by mem_eval startT3SetccM)

/-- `headline_ext` on `t3Host` from `startT3Push16` (Push16, `push r9w`): a model run of at least
one step to a state `R`-related to a Kraken state satisfying `t3Push16Post`. -/
theorem headline_ext_push16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3Push16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3Push16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3Push16.data.regs startT3Push16.data.status 19 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3Push16 σ _ t3Host_progIn t3_encodable hR
      push16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3Push16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by mem_eval startT3Push16)

/-- `headline_ext` on `t3Host` from `startT3Pop16` (Pop16, `pop dx`): a model run of at least one
step to a state `R`-related to a Kraken state satisfying `t3Pop16Post`. -/
theorem headline_ext_pop16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3Pop16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3Pop16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3Pop16.data.regs startT3Pop16.data.status 20 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3Pop16 σ _ t3Host_progIn t3_encodable hR
      pop16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3Pop16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `t3Host` from `startT3MovStore8` (MovStore8R, `mov byte [rbx + 4], ah`): a
model run of at least one step to a state `R`-related to a Kraken state satisfying
`t3MovStore8Post`. -/
theorem headline_ext_movStore8_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3Host
    ∃ σ, R Enc.enc (fun _ => {}) startT3MovStore8 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3MovStore8Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3Host
  obtain ⟨σ, hR⟩ :=
    t3m_start_R hne startT3MovStore8.data.regs startT3MovStore8.data.status 21 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3MovStore8 σ _ t3Host_progIn t3_encodable hR
      movStore8_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3MovStore8 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by mem_eval startT3MovStore8)

/-! ## `Movzx8M16` with a rip-relative operand that is data -/

/-- `movzx r9w, byte [rip + 0x1feff7]`: the operand is 0x600000 when the program is at 0x401000. -/
def t3RipProg : Program :=
  [.instr (.regular .W64 .W16 (.movzx (.reg (.low .r9 .W16))
      (.mem ⟨some .rip, none, .int64 0x1feff7⟩ : RegOrMem .W8)))]

theorem t3RipProg_progIn : ProgIn S_ext t3RipProg :=
  progIn_ext_of_t3 (by decide +kernel)

/-- `t3RipProg` at 0x401000, no GOT. -/
def t3RipImage : Image :=
  ⟨0x401000, t3RipProg, [[0x66, 0x44, 0x0F, 0xB6, 0x0D, 0xF7, 0xEF, 0x1F, 0x00]], []⟩

theorem t3Rip_wf : t3RipImage.WF := by decide +kernel

/-- The instruction encodes, at 0x401000, to exactly its bytes above. -/
theorem t3RipImage_check : t3RipImage.check = true := by decide +kernel

/-- The `Host` of `t3RipProg`. -/
@[instance_reducible] def t3RipHost : Host := t3RipImage.host t3Rip_wf

theorem t3Rip_end : t3RipImage.base + (t3RipImage.exeProg.map (·.size)).sum = 0x401009 := by
  decide +kernel

/-- No code byte of `t3RipHost` is in `t3Mem`. -/
theorem t3Rip_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    @CodeDisjoint t3RipHost Enc.enc hints t3Mem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt t3Rip_wf t3Rip_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [t3Data] at h2
    omega

section
attribute [local instance] t3RipHost

theorem t3Rip_encodable : Encodable Enc.enc (fun _ => {}) :=
  t3RipImage.encodable t3Rip_wf t3RipImage_check

theorem t3RipHost_progIn : ProgIn S_ext Host.prog := t3RipProg_progIn

private theorem t3Rip_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W16 (.movzx (.reg (.low .r9 .W16))
      (.mem ⟨some .rip, none, .int64 0x1feff7⟩ : RegOrMem .W8))) : Directive) := rfl

/-- Kraken's start state for the `movzx r9w, byte [rip + 0x1feff7]` run, directive 0. -/
def startT3MovzxRip : MachineState :=
  ⟨{ regs := { r9 := 0x9999999999999999 }, dmem := t3Mem }, Host.addrOf 0⟩

/-- The post of the rip-relative run. -/
def t3MovzxRipPost (s : MachineState) : Prop :=
  s.data.regs.get64 .r9 = 0x9999999999990081#64 ∧ s.pc = Host.addrOf 1

/-- Kraken: one step of `movzx r9w, byte [rip + 0x1feff7]` loads the byte 0x81 at 0x600000 and
zero-extends it into r9w. -/
theorem movzxRip_first_step : Eventually step1C t3MovzxRipPost startT3MovzxRip := by
  refine .step _ t3MovzxRipPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect t3Rip_prog_0 rfl]
  refine (movzx8M16_instrEffect 0 startT3MovzxRip.data _ (.low .r9 .W16)
    ⟨some .rip, none, .int64 0x1feff7⟩).2 ?_
  rw [show krAddrAny startT3MovzxRip.data.regs ⟨some .rip, none, .int64 0x1feff7⟩
      ⟨Host.addrOf 0, Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0)⟩ = 0x600000#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0x81]) (by mem_eval startT3MovzxRip) ?_
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> t3m_close startT3MovzxRip

/-- `R` holds for the rip-relative start state. -/
theorem t3Rip_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startT3MovzxRip σ :=
  rTotal Enc.enc (fun _ => {}) _ hne t3Rip_encodable (t3RipImage.codeConsistent t3Rip_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [t3Data] at h
      exact canonical_of_lt (by omega))
    (by show Canonical (Host.addrOf 0).toBitVec; simp only [Image.host_addrOf]; decide +kernel)
    (t3Rip_codeDisjoint _)

end

/-- `headline_ext` on `t3RipHost` from `startT3MovzxRip` (`Movzx8M16`, rip-relative): a model run
of at least one step to a state `R`-related to a Kraken state satisfying `t3MovzxRipPost`. -/
theorem headline_ext_movzxRip_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t3RipHost
    ∃ σ, R Enc.enc (fun _ => {}) startT3MovzxRip σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ t3MovzxRipPost s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := t3RipHost
  obtain ⟨σ, hR⟩ := t3Rip_start_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT3MovzxRip σ _ t3RipHost_progIn t3Rip_encodable hR
      movzxRip_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT3MovzxRip σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

end KrakenRefinement.Ext
