import KrakenRefinement.Ext.P1A32
import KrakenRefinement.Ext.P1Witness

/-!
# Stage P1 (`S_p1a32`): non-vacuity of `headline_ext` through the address-size-32 forms

`p1a32Host` lays out the first four directives of `p1a32Prog` at 0x401000 with the bytes the
encoder emits under the default hint (`p1a32Image_check`, by kernel evaluation; GNU `as --64`
emits the same bytes, with `addr32` on the absolute operand):

```
0x401000  67 ff 73 08                  push qword [ebx + 8]
0x401004  67 66 ff 34 25 04 00 60 00   push word [0x600004]
0x40100d  67 8f 04 24                  pop qword [esp]
0x401011  67 66 8f 04 4d 00 00 60 00   pop word [ecx*2 + 0x600000]
```

The data memory of every start state is `p1Mem` (`Ext/P1Witness.lean`: 24 bytes at 0x600000).
One Kraken step per cell of `S_p1a32`:

```
  0  PushM64A32  push qword [ebx + 8]
     start: rsp = 0x600018, rbx = 0xffffffff00600000; post: rsp = 0x600010,
     [0x600010] = 09 1a 2b 3c 4d 5e 6f 70
  1  PushM16A32  push word [0x600004]
     start: rsp = 0x600018; post: rsp = 0x600016, [0x600016] = c5 d6
  2  PopM64A32   pop qword [esp]
     start: rsp = 0x600000; post: rsp = 0x600008, [0x600008] = 81 92 a3 b4 c5 d6 e7 f8
  3  PopM16A32   pop word [ecx*2 + 0x600000]
     start: rsp = 0x600000, rcx = 0x100000005; post: rsp = 0x600002, [0x60000a] = 81 92
```

Directives 0 and 3 drop the upper half of the base or index register (address size 32);
directive 2 stores at the incremented rsp. `headline_ext_<cell>_witness` applies `headline_ext`
to each step and shows the model run has at least one step.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.PushPop
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.Rep KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Ext

/-- The first four directives of `p1a32Prog`. -/
def p1a32WProg : Program := p1a32Prog.take 4

theorem p1a32WProg_progIn : ProgIn S_ext p1a32WProg :=
  progIn_ext_of_p1a32 (by decide +kernel)

/-- The bytes of each directive of `p1a32WProg` under the default hint. -/
def p1a32Bytes : List (List Nat) :=
  [[0x67, 0xFF, 0x73, 0x08], [0x67, 0x66, 0xFF, 0x34, 0x25, 0x04, 0x00, 0x60, 0x00],
   [0x67, 0x8F, 0x04, 0x24], [0x67, 0x66, 0x8F, 0x04, 0x4D, 0x00, 0x00, 0x60, 0x00]]

/-- `p1a32WProg` at 0x401000, no GOT. -/
def p1a32Image : Image := ⟨0x401000, p1a32WProg, p1a32Bytes, []⟩

theorem p1a32_wf : p1a32Image.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem p1a32Image_check : p1a32Image.check = true := by decide +kernel

/-- The `Host` of `p1a32WProg`. -/
@[instance_reducible] def p1a32Host : Host := p1a32Image.host p1a32_wf

local macro "mem_eval " s:ident : tactic =>
  `(tactic| rep_mem_eval [$s:ident, p1Mem, p1Data, Image.host_addrOf])

/-- Closes the goals left after a step: the post's conjuncts, the next pc and `CanonSucc`. -/
local macro "p1_close " s:ident : tactic => `(tactic| first
  | rfl
  | (simp only [Image.host_addrOf]; decide +kernel)
  | decide +kernel
  | exact (by decide +kernel : Canonical (rspOf ($s:ident).data))
  | (dsimp only; simp only [Image.host_addrOf]; decide +kernel)
  | (dsimp only [rspOf]; decide +kernel)
  | mem_eval $s)

theorem p1a32_end : p1a32Image.base + (p1a32Image.exeProg.map (·.size)).sum = 0x40101a := by
  decide +kernel

/-- No code byte of `p1a32Host` is in `p1Mem` (0x600000-0x600017). -/
theorem p1a32Mem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    @CodeDisjoint p1a32Host Enc.enc hints p1Mem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt p1a32_wf p1a32_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [p1Data] at h2
    omega

section
attribute [local instance] p1a32Host

theorem p1a32_encodable : Encodable Enc.enc (fun _ => {}) :=
  p1a32Image.encodable p1a32_wf p1a32Image_check

theorem p1a32Host_progIn : ProgIn S_ext Host.prog := p1a32WProg_progIn

private theorem p1a32_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel
  | _ + 5, h => exact absurd h (by omega)

/-- `R` holds for a start state with data memory `p1Mem` at a directive address of `p1a32Host`. -/
theorem p1a32_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s)
    (st : StatusFlags) (k : Nat) (hk : k ≤ 3) :
    ∃ σ, R Enc.enc (fun _ => {})
      ⟨{ regs := d, status := st, dmem := p1Mem }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne p1a32_encodable (p1a32Image.codeConsistent p1a32_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [p1Data] at h
      exact canonical_of_lt (by omega))
    (p1a32_canonical k (by omega)) (p1a32Mem_codeDisjoint _)

private theorem p1a32_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W32 .W64 (.push (.regOrMem
      (.mem ⟨some (.reg .rbx), none, .int64 8⟩)))) : Directive) := rfl

/-- Kraken's start state for the `push qword [ebx + 8]` run (PushM64A32), directive 0. -/
def startP1PushM64A32 : MachineState :=
  ⟨{ regs := { rsp := 0x600018, rbx := 0xFFFFFFFF00600000 }, dmem := p1Mem }, Host.addrOf 0⟩

/-- The post of the `push qword [ebx + 8]` run. -/
def p1PushM64A32Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600010#64 ∧
    Mem.loadBytes s.data.dmem 0x600010 8 = some [0x09, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E, 0x6F, 0x70] ∧
    s.pc = Host.addrOf 1

/-- Kraken: one step of `push qword [ebx + 8]` reads at 0x600008 (ebx + 8: the upper half of rbx is
  dropped) and stores at 0x600010. -/
theorem pushM64A32_first_step : Eventually step1C p1PushM64A32Post startP1PushM64A32 := by
  refine .step _ p1PushM64A32Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1a32_prog_0 rfl]
  refine (pushM64A32_instrEffect 0 startP1PushM64A32.data _ ⟨some (.reg .rbx), none, .int64 8⟩).2 ?_
  rw [show krAddrAny32 startP1PushM64A32.data.regs ⟨some (.reg .rbx), none, .int64 8⟩
      ⟨Host.addrOf 0, Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0)⟩ = 0x600008#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0x09, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E, 0x6F, 0x70])
    (by mem_eval startP1PushM64A32) ?_
  refine storeW_intro (bs := [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88])
    (by mem_eval startP1PushM64A32) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PushM64A32

private theorem p1a32_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W32 .W16 (.push (.regOrMem
      (.mem ⟨none, none, .int64 0x600004⟩)))) : Directive) := rfl

/-- Kraken's start state for the `push word [0x600004]` run (PushM16A32), directive 1. -/
def startP1PushM16A32 : MachineState :=
  ⟨{ regs := { rsp := 0x600018 }, dmem := p1Mem }, Host.addrOf 1⟩

/-- The post of the `push word [0x600004]` run. -/
def p1PushM16A32Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600016#64 ∧
    Mem.loadBytes s.data.dmem 0x600016 2 = some [0xC5, 0xD6] ∧
    s.pc = Host.addrOf 2

/-- Kraken: one step of `push word [0x600004]` reads `c5 d6` at 0x600004 and stores it at
  0x600016. -/
theorem pushM16A32_first_step : Eventually step1C p1PushM16A32Post startP1PushM16A32 := by
  refine .step _ p1PushM16A32Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1a32_prog_1 rfl]
  refine (pushM16A32_instrEffect 1 startP1PushM16A32.data _ ⟨none, none, .int64 0x600004⟩).2 ?_
  rw [show krAddrAny32 startP1PushM16A32.data.regs ⟨none, none, .int64 0x600004⟩
      ⟨Host.addrOf 1, Host.addrOf 1 + Int64.ofNat (Host.layout.instrSize 1)⟩ = 0x600004#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0xC5, 0xD6])
    (by mem_eval startP1PushM16A32) ?_
  refine storeW_intro (bs := [0x77, 0x88])
    (by mem_eval startP1PushM16A32) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PushM16A32

private theorem p1a32_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W32 .W64 (.pop
      (.mem ⟨some (.reg .rsp), none, .int64 0⟩))) : Directive) := rfl

/-- Kraken's start state for the `pop qword [esp]` run (PopM64A32), directive 2. -/
def startP1PopM64A32 : MachineState :=
  ⟨{ regs := { rsp := 0x600000 }, dmem := p1Mem }, Host.addrOf 2⟩

/-- The post of the `pop qword [esp]` run. -/
def p1PopM64A32Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600008#64 ∧
    Mem.loadBytes s.data.dmem 0x600008 8 = some [0x81, 0x92, 0xA3, 0xB4, 0xC5, 0xD6, 0xE7, 0xF8] ∧
    s.pc = Host.addrOf 3

/-- Kraken: one step of `pop qword [esp]` loads at 0x600000 and stores at 0x600008, the low 32 bits
  of the incremented rsp. -/
theorem popM64A32_first_step : Eventually step1C p1PopM64A32Post startP1PopM64A32 := by
  refine .step _ p1PopM64A32Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1a32_prog_2 rfl]
  refine (popM64A32_instrEffect 2 startP1PopM64A32.data _ ⟨some (.reg .rsp), none, .int64 0⟩).2 ?_
  refine load_intro (bs := [0x81, 0x92, 0xA3, 0xB4, 0xC5, 0xD6, 0xE7, 0xF8])
    (by mem_eval startP1PopM64A32) ?_
  refine storeW_intro (bs := [0x09, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E, 0x6F, 0x70])
    (by mem_eval startP1PopM64A32) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PopM64A32

private theorem p1a32_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W32 .W16 (.pop
      (.mem ⟨none, some ⟨.rcx, .W16⟩, .int64 0x600000⟩))) : Directive) := rfl

/-- Kraken's start state for the `pop word [ecx*2 + 0x600000]` run (PopM16A32), directive 3. -/
def startP1PopM16A32 : MachineState :=
  ⟨{ regs := { rsp := 0x600000, rcx := 0x100000005 }, dmem := p1Mem }, Host.addrOf 3⟩

/-- The post of the `pop word [ecx*2 + 0x600000]` run. -/
def p1PopM16A32Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600002#64 ∧
    Mem.loadBytes s.data.dmem 0x60000A 2 = some [0x81, 0x92] ∧
    s.pc = Host.addrOf 4

/-- Kraken: one step of `pop word [ecx*2 + 0x600000]` loads `81 92` at 0x600000 and stores it at
  0x60000a (ecx*2 + 0x600000: the upper half of rcx is dropped). -/
theorem popM16A32_first_step : Eventually step1C p1PopM16A32Post startP1PopM16A32 := by
  refine .step _ p1PopM16A32Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1a32_prog_3 rfl]
  refine (popM16A32_instrEffect 3 startP1PopM16A32.data _ ⟨none, some ⟨.rcx, .W16⟩, .int64 0x600000⟩).2 ?_
  refine load_intro (bs := [0x81, 0x92])
    (by mem_eval startP1PopM16A32) ?_
  refine storeW_intro (bs := [0x2B, 0x3C])
    (by mem_eval startP1PopM16A32) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PopM16A32

end

/-- `headline_ext` on `p1a32Host` from `startP1PushM64A32` (PushM64A32, `push qword [ebx + 8]`): a
  model run of at least one step to a state `R`-related to a Kraken state satisfying
  `p1PushM64A32Post`. -/
theorem headline_ext_pushM64A32_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1a32Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PushM64A32 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PushM64A32Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1a32Host
  obtain ⟨σ, hR⟩ := p1a32_start_R hne startP1PushM64A32.data.regs startP1PushM64A32.data.status 0
    (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PushM64A32 σ _ p1a32Host_progIn p1a32_encodable hR
      pushM64A32_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PushM64A32 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `p1a32Host` from `startP1PushM16A32` (PushM16A32, `push word [0x600004]`): a
  model run of at least one step to a state `R`-related to a Kraken state satisfying
  `p1PushM16A32Post`. -/
theorem headline_ext_pushM16A32_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1a32Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PushM16A32 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PushM16A32Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1a32Host
  obtain ⟨σ, hR⟩ := p1a32_start_R hne startP1PushM16A32.data.regs startP1PushM16A32.data.status 1
    (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PushM16A32 σ _ p1a32Host_progIn p1a32_encodable hR
      pushM16A32_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PushM16A32 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `p1a32Host` from `startP1PopM64A32` (PopM64A32, `pop qword [esp]`): a model
  run of at least one step to a state `R`-related to a Kraken state satisfying `p1PopM64A32Post`. -/
theorem headline_ext_popM64A32_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1a32Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PopM64A32 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PopM64A32Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1a32Host
  obtain ⟨σ, hR⟩ := p1a32_start_R hne startP1PopM64A32.data.regs startP1PopM64A32.data.status 2
    (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PopM64A32 σ _ p1a32Host_progIn p1a32_encodable hR
      popM64A32_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PopM64A32 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `p1a32Host` from `startP1PopM16A32` (PopM16A32, `pop word [ecx*2 +
  0x600000]`): a model run of at least one step to a state `R`-related to a Kraken state satisfying
  `p1PopM16A32Post`. -/
theorem headline_ext_popM16A32_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1a32Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PopM16A32 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PopM16A32Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1a32Host
  obtain ⟨σ, hR⟩ := p1a32_start_R hne startP1PopM16A32.data.regs startP1PopM16A32.data.status 3
    (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PopM16A32 σ _ p1a32Host_progIn p1a32_encodable hR
      popM16A32_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PopM16A32 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

end KrakenRefinement.Ext
