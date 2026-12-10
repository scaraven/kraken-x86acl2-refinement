import KrakenRefinement.Ext.P1
import KrakenRefinement.Ext.RepWitness

/-!
# Stage P1 (`S_p1`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`p1Host` lays out the first eight directives of `p1Prog` at 0x401000 with the bytes the encoder
emits under the default hint (`p1Image_check`, by kernel evaluation; GNU `as --64` emits the same
bytes for these lines):

```
0x401000  6a 80               push -128
0x401002  68 78 56 34 12      push 0x12345678
0x401007  66 68 34 12         push word 0x1234
0x40100b  66 6a ff            push word -1
0x40100e  ff 74 24 08         push qword [rsp + 8]
0x401012  66 ff 74 4b 04      push word [rbx + rcx*2 + 4]
0x401017  8f 04 24            pop qword [rsp]
0x40101a  66 8f 43 02         pop word [rbx + 2]
```

The data memory of every start state is the 24 bytes `p1Data` at 0x600000 (`p1Mem`). One Kraken
step per cell of `S_p1` (`dir  cell  instruction`, then the start values and the post):

```
  0  PushI64     push -128
     start: rsp = 0x600018; post: rsp = 0x600010, [0x600010] = 80 ff ff ff ff ff ff ff
  2  PushI16     push word 0x1234
     start: rsp = 0x600018; post: rsp = 0x600016, [0x600016] = 34 12
  4  PushM64Any  push qword [rsp + 8]
     start: rsp = 0x600008; post: rsp = 0x600000, [0x600000] = 11 22 33 44 55 66 77 88
  5  PushM16Any  push word [rbx + rcx*2 + 4]
     start: rsp = 0x600018, rbx = 0x600000, rcx = 1; post: rsp = 0x600016, [0x600016] = e7 f8
  6  PopM64Any   pop qword [rsp]
     start: rsp = 0x600000; post: rsp = 0x600008, [0x600008] = 81 92 a3 b4 c5 d6 e7 f8
  7  PopM16Any   pop word [rbx + 2]
     start: rsp = 0x600000, rbx = 0x600008; post: rsp = 0x600002, [0x60000a] = 81 92
```

Directive 4 reads its operand at the old rsp + 8 (0x600010, not 0x600008); directive 6 stores at
the new rsp (0x600008, not 0x600000), as the CPU does (`test/hw/r4-P1`, rows `pushm64-stk8` and
`popm64-stk0`). `headline_ext_<cell>_witness` applies `headline_ext` to each step and shows the
model run has at least one step.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.PushPop
open KrakenRefinement.Sim.Rmw KrakenRefinement.Sim.Rep KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Ext

/-- The first eight directives of `p1Prog`. -/
def p1WProg : Program := p1Prog.take 8

theorem p1WProg_progIn : ProgIn S_ext p1WProg :=
  progIn_ext_of_p1 (by decide +kernel)

/-- The bytes of each directive of `p1WProg` under the default hint. -/
def p1Bytes : List (List Nat) :=
  [[0x6A, 0x80], [0x68, 0x78, 0x56, 0x34, 0x12], [0x66, 0x68, 0x34, 0x12], [0x66, 0x6A, 0xFF],
   [0xFF, 0x74, 0x24, 0x08], [0x66, 0xFF, 0x74, 0x4B, 0x04], [0x8F, 0x04, 0x24],
   [0x66, 0x8F, 0x43, 0x02]]

/-- `p1WProg` at 0x401000, no GOT. -/
def p1Image : Image := ⟨0x401000, p1WProg, p1Bytes, []⟩

theorem p1_wf : p1Image.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem p1Image_check : p1Image.check = true := by decide +kernel

/-- The `Host` of `p1WProg`. -/
@[instance_reducible] def p1Host : Host := p1Image.host p1_wf

/-- The 24 data bytes of every start state below. -/
def p1Data : List UInt8 :=
  [0x81, 0x92, 0xA3, 0xB4, 0xC5, 0xD6, 0xE7, 0xF8, 0x09, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E, 0x6F, 0x70,
   0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]

/-- The data memory of every start state below: `p1Data` at 0x600000. -/
def p1Mem : DataMem := p1Data.At (0x600000 : BitVec 64)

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

theorem p1_end : p1Image.base + (p1Image.exeProg.map (·.size)).sum = 0x40101e := by
  decide +kernel

/-- No code byte of `p1Host` is in `p1Mem` (0x600000-0x600017). -/
theorem p1Mem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    @CodeDisjoint p1Host Enc.enc hints p1Mem :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt p1_wf p1_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [p1Data] at h2
    omega

section
attribute [local instance] p1Host

theorem p1_encodable : Encodable Enc.enc (fun _ => {}) :=
  p1Image.encodable p1_wf p1Image_check

theorem p1Host_progIn : ProgIn S_ext Host.prog := p1WProg_progIn

private theorem p1_canonical (k : Nat) (hk : k ≤ 8) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide +kernel
  | _ + 9, h => exact absurd h (by omega)

/-- `R` holds for a start state with data memory `p1Mem` at a directive address of `p1Host`. -/
theorem p1_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s)
    (st : StatusFlags) (k : Nat) (hk : k ≤ 7) :
    ∃ σ, R Enc.enc (fun _ => {})
      ⟨{ regs := d, status := st, dmem := p1Mem }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne p1_encodable (p1Image.codeConsistent p1_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [p1Data] at h
      exact canonical_of_lt (by omega))
    (p1_canonical k (by omega)) (p1Mem_codeDisjoint _)

private theorem p1_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.push (.imm (.int64 (-128))))) :
      Directive) := rfl

/-- Kraken's start state for the `push -128` run (PushI64), directive 0. -/
def startP1PushI64 : MachineState :=
  ⟨{ regs := { rsp := 0x600018 }, dmem := p1Mem }, Host.addrOf 0⟩

/-- The post of the `push -128` run. -/
def p1PushI64Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600010#64 ∧
    Mem.loadBytes s.data.dmem 0x600010 8 = some [0x80, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF] ∧
    s.pc = Host.addrOf 1

/-- Kraken: one step of `push -128` from rsp = 0x600018 stores the immediate sign-extended to 64
bits at 0x600010. -/
theorem pushI64_first_step : Eventually step1C p1PushI64Post startP1PushI64 := by
  refine .step _ p1PushI64Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1_prog_0 rfl]
  refine (pushI64_instrEffect 0 startP1PushI64.data _ .W64 (.int64 (-128))).2 ?_
  refine storeW_intro (bs := [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88])
    (by mem_eval startP1PushI64) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PushI64

private theorem p1_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W16 (.push (.imm (.int64 0x1234)))) :
      Directive) := rfl

/-- Kraken's start state for the `push word 0x1234` run (PushI16), directive 2. -/
def startP1PushI16 : MachineState :=
  ⟨{ regs := { rsp := 0x600018 }, dmem := p1Mem }, Host.addrOf 2⟩

/-- The post of the `push word 0x1234` run. -/
def p1PushI16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600016#64 ∧
    Mem.loadBytes s.data.dmem 0x600016 2 = some [0x34, 0x12] ∧
    s.pc = Host.addrOf 3

/-- Kraken: one step of `push word 0x1234` from rsp = 0x600018 stores `34 12` at 0x600016. -/
theorem pushI16_first_step : Eventually step1C p1PushI16Post startP1PushI16 := by
  refine .step _ p1PushI16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1_prog_2 rfl]
  refine (pushI16_instrEffect 2 startP1PushI16.data _ .W64 (.int64 0x1234)).2 ?_
  refine storeW_intro (bs := [0x77, 0x88]) (by mem_eval startP1PushI16) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PushI16

private theorem p1_prog_4 :
    Host.prog[4]? = some (.instr (.regular .W64 .W64 (.push (.regOrMem
      (.mem ⟨some (.reg .rsp), none, .int64 8⟩)))) : Directive) := rfl

/-- Kraken's start state for the `push qword [rsp + 8]` run (PushM64Any), directive 4. -/
def startP1PushM64 : MachineState :=
  ⟨{ regs := { rsp := 0x600008 }, dmem := p1Mem }, Host.addrOf 4⟩

/-- The post of the `push qword [rsp + 8]` run. -/
def p1PushM64Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600000#64 ∧
    Mem.loadBytes s.data.dmem 0x600000 8 = some [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88] ∧
    s.pc = Host.addrOf 5

/-- Kraken: one step of `push qword [rsp + 8]` from rsp = 0x600008 reads at 0x600010 (the old
rsp + 8) and stores at 0x600000. -/
theorem pushM64_first_step : Eventually step1C p1PushM64Post startP1PushM64 := by
  refine .step _ p1PushM64Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1_prog_4 rfl]
  refine (pushM64Any_instrEffect 4 startP1PushM64.data _ ⟨some (.reg .rsp), none, .int64 8⟩).2 ?_
  rw [show krAddrAny startP1PushM64.data.regs ⟨some (.reg .rsp), none, .int64 8⟩
      ⟨Host.addrOf 4, Host.addrOf 4 + Int64.ofNat (Host.layout.instrSize 4)⟩ = 0x600010#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88])
    (by mem_eval startP1PushM64) ?_
  refine storeW_intro (bs := [0x81, 0x92, 0xA3, 0xB4, 0xC5, 0xD6, 0xE7, 0xF8])
    (by mem_eval startP1PushM64) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PushM64

private theorem p1_prog_5 :
    Host.prog[5]? = some (.instr (.regular .W64 .W16 (.push (.regOrMem
      (.mem ⟨some (.reg .rbx), some ⟨.rcx, .W16⟩, .int64 4⟩)))) : Directive) := rfl

/-- Kraken's start state for the `push word [rbx + rcx*2 + 4]` run (PushM16Any), directive 5. -/
def startP1PushM16 : MachineState :=
  ⟨{ regs := { rsp := 0x600018, rbx := 0x600000, rcx := 1 }, dmem := p1Mem }, Host.addrOf 5⟩

/-- The post of the `push word [rbx + rcx*2 + 4]` run. -/
def p1PushM16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600016#64 ∧
    Mem.loadBytes s.data.dmem 0x600016 2 = some [0xE7, 0xF8] ∧
    s.pc = Host.addrOf 6

/-- Kraken: one step of `push word [rbx + rcx*2 + 4]` reads `e7 f8` at 0x600006 and stores it at
0x600016. -/
theorem pushM16_first_step : Eventually step1C p1PushM16Post startP1PushM16 := by
  refine .step _ p1PushM16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1_prog_5 rfl]
  refine (pushM16Any_instrEffect 5 startP1PushM16.data _
    ⟨some (.reg .rbx), some ⟨.rcx, .W16⟩, .int64 4⟩).2 ?_
  rw [show krAddrAny startP1PushM16.data.regs ⟨some (.reg .rbx), some ⟨.rcx, .W16⟩, .int64 4⟩
      ⟨Host.addrOf 5, Host.addrOf 5 + Int64.ofNat (Host.layout.instrSize 5)⟩ = 0x600006#64 by
    simp only [Image.host_addrOf]; decide +kernel]
  refine load_intro (bs := [0xE7, 0xF8]) (by mem_eval startP1PushM16) ?_
  refine storeW_intro (bs := [0x77, 0x88]) (by mem_eval startP1PushM16) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PushM16

private theorem p1_prog_6 :
    Host.prog[6]? = some (.instr (.regular .W64 .W64 (.pop
      (.mem ⟨some (.reg .rsp), none, .int64 0⟩))) : Directive) := rfl

/-- Kraken's start state for the `pop qword [rsp]` run (PopM64Any), directive 6. -/
def startP1PopM64 : MachineState :=
  ⟨{ regs := { rsp := 0x600000 }, dmem := p1Mem }, Host.addrOf 6⟩

/-- The post of the `pop qword [rsp]` run. -/
def p1PopM64Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600008#64 ∧
    Mem.loadBytes s.data.dmem 0x600008 8 = some [0x81, 0x92, 0xA3, 0xB4, 0xC5, 0xD6, 0xE7, 0xF8] ∧
    s.pc = Host.addrOf 7

/-- Kraken: one step of `pop qword [rsp]` from rsp = 0x600000 loads at 0x600000 and stores at
0x600008, the incremented rsp. -/
theorem popM64_first_step : Eventually step1C p1PopM64Post startP1PopM64 := by
  refine .step _ p1PopM64Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1_prog_6 rfl]
  refine (popM64Any_instrEffect 6 startP1PopM64.data _ ⟨some (.reg .rsp), none, .int64 0⟩).2 ?_
  refine load_intro (bs := [0x81, 0x92, 0xA3, 0xB4, 0xC5, 0xD6, 0xE7, 0xF8])
    (by mem_eval startP1PopM64) ?_
  refine storeW_intro (bs := [0x09, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E, 0x6F, 0x70])
    (by mem_eval startP1PopM64) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PopM64

private theorem p1_prog_7 :
    Host.prog[7]? = some (.instr (.regular .W64 .W16 (.pop
      (.mem ⟨some (.reg .rbx), none, .int64 2⟩))) : Directive) := rfl

/-- Kraken's start state for the `pop word [rbx + 2]` run (PopM16Any), directive 7. -/
def startP1PopM16 : MachineState :=
  ⟨{ regs := { rsp := 0x600000, rbx := 0x600008 }, dmem := p1Mem }, Host.addrOf 7⟩

/-- The post of the `pop word [rbx + 2]` run. -/
def p1PopM16Post (s : MachineState) : Prop :=
  s.data.regs.get64 .rsp = 0x600002#64 ∧
    Mem.loadBytes s.data.dmem 0x60000A 2 = some [0x81, 0x92] ∧
    s.pc = Host.addrOf 8

/-- Kraken: one step of `pop word [rbx + 2]` from rsp = 0x600000 loads `81 92` and stores it at
0x60000a. -/
theorem popM16_first_step : Eventually step1C p1PopM16Post startP1PopM16 := by
  refine .step _ p1PopM16Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect p1_prog_7 rfl]
  refine (popM16Any_instrEffect 7 startP1PopM16.data _ ⟨some (.reg .rbx), none, .int64 2⟩).2 ?_
  refine load_intro (bs := [0x81, 0x92]) (by mem_eval startP1PopM16) ?_
  refine storeW_intro (bs := [0x2B, 0x3C]) (by mem_eval startP1PopM16) ?_
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> p1_close startP1PopM16

end

/-- `headline_ext` on `p1Host` from `startP1PushI64` (PushI64, `push -128`): a model run of at least
  one step to a state `R`-related to a Kraken state satisfying `p1PushI64Post`. -/
theorem headline_ext_pushI64_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PushI64 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PushI64Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1Host
  obtain ⟨σ, hR⟩ := p1_start_R hne startP1PushI64.data.regs startP1PushI64.data.status 0 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PushI64 σ _ p1Host_progIn p1_encodable hR
      pushI64_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PushI64 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `p1Host` from `startP1PushI16` (PushI16, `push word 0x1234`): a model run of
  at least one step to a state `R`-related to a Kraken state satisfying `p1PushI16Post`. -/
theorem headline_ext_pushI16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PushI16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PushI16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1Host
  obtain ⟨σ, hR⟩ := p1_start_R hne startP1PushI16.data.regs startP1PushI16.data.status 2 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PushI16 σ _ p1Host_progIn p1_encodable hR
      pushI16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PushI16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `p1Host` from `startP1PushM64` (PushM64Any, `push qword [rsp + 8]`): a model
  run of at least one step to a state `R`-related to a Kraken state satisfying `p1PushM64Post`. -/
theorem headline_ext_pushM64_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PushM64 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PushM64Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1Host
  obtain ⟨σ, hR⟩ := p1_start_R hne startP1PushM64.data.regs startP1PushM64.data.status 4 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PushM64 σ _ p1Host_progIn p1_encodable hR
      pushM64_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PushM64 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `p1Host` from `startP1PushM16` (PushM16Any, `push word [rbx + rcx*2 + 4]`): a
  model run of at least one step to a state `R`-related to a Kraken state satisfying
  `p1PushM16Post`. -/
theorem headline_ext_pushM16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PushM16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PushM16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1Host
  obtain ⟨σ, hR⟩ := p1_start_R hne startP1PushM16.data.regs startP1PushM16.data.status 5 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PushM16 σ _ p1Host_progIn p1_encodable hR
      pushM16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PushM16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `p1Host` from `startP1PopM64` (PopM64Any, `pop qword [rsp]`): a model run of
  at least one step to a state `R`-related to a Kraken state satisfying `p1PopM64Post`. -/
theorem headline_ext_popM64_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PopM64 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PopM64Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1Host
  obtain ⟨σ, hR⟩ := p1_start_R hne startP1PopM64.data.regs startP1PopM64.data.status 6 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PopM64 σ _ p1Host_progIn p1_encodable hR
      popM64_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PopM64 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

/-- `headline_ext` on `p1Host` from `startP1PopM16` (PopM16Any, `pop word [rbx + 2]`): a model run
  of at least one step to a state `R`-related to a Kraken state satisfying `p1PopM16Post`. -/
theorem headline_ext_popM16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := p1Host
    ∃ σ, R Enc.enc (fun _ => {}) startP1PopM16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ p1PopM16Post s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := p1Host
  obtain ⟨σ, hR⟩ := p1_start_R hne startP1PopM16.data.regs startP1PopM16.data.status 7 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startP1PopM16 σ _ p1Host_progIn p1_encodable hR
      popM16_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startP1PopM16 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

end KrakenRefinement.Ext
