import KrakenRefinement.Ext.RepWitness
import KrakenRefinement.Ext.MemIx

/-!
# Stage S2 (`MemIx`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`memIxHost` lays out `memIxProg` (one instruction of each new `S_memIx` form, each with a scaled
index register, bases `r12` and `r13`) at 0x401000 with the bytes the encoder emits under the
default hint (`memIxImage_check`, by kernel evaluation):

```
0x401000  41 8b 44 8c 04                  mov eax, [r12 + rcx*4 + 4]
0x401005  41 89 44 d5 00                  mov [r13 + rdx*8 + 0], eax
0x40100a  4b c7 44 c4 18 fe ff ff ff      mov qword [r12 + r8*8 + 0x18], -2
0x401013  41 c7 44 55 2c 44 33 22 11      mov dword [r13 + rdx*2 + 0x2c], 0x11223344
0x40101c  66 41 c7 44 0c 37 34 12         mov word [r12 + rcx*1 + 0x37], 0x1234
0x401024  41 c6 44 95 38 5a               mov byte [r13 + rdx*4 + 0x38], 0x5a
0x40102a  4b 31 44 c4 40                  xor [r12 + r8*8 + 0x40], rax
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`memIxProg_progIn`, from the
classifier), `Encodable` (`memIx_encodable`), `R` for the start state (`rTotal`), and a Kraken
run through all seven instructions in which no step is `False`: `memIx_seven_steps`, from
`startMemIx` (r12 = r13 = 0x600000, rcx = r8 = 1, rdx = 2, the 80 data bytes `01 .. 50` at
0x600000). Every address is base + index·scale + disp with a nonzero index: the load reads
`09 0a 0b 0c` at 0x600008 (rax = 0x0c0b0a09), the stores write at 0x600010, 0x600020, 0x600030,
0x600038 and 0x600040, and the `xor` reads and rewrites the 8 bytes at 0x600048
(`memIxPost`, `memIxMem7_bytes`). `headline_ext_memIx_witness` applies `headline_ext` to it: a
model run of at least one step to a state `R`-related to that Kraken state.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Rep
open KrakenRefinement.Sim.MemIx

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `memIxProg` under the default hint. -/
def memIxBytes : List (List Nat) :=
  [[0x41, 0x8B, 0x44, 0x8C, 0x04], [0x41, 0x89, 0x44, 0xD5, 0x00],
   [0x4B, 0xC7, 0x44, 0xC4, 0x18, 0xFE, 0xFF, 0xFF, 0xFF],
   [0x41, 0xC7, 0x44, 0x55, 0x2C, 0x44, 0x33, 0x22, 0x11],
   [0x66, 0x41, 0xC7, 0x44, 0x0C, 0x37, 0x34, 0x12], [0x41, 0xC6, 0x44, 0x95, 0x38, 0x5A],
   [0x4B, 0x31, 0x44, 0xC4, 0x40]]

/-- `memIxProg` at 0x401000, no GOT. -/
def memIxImage : Image := ⟨0x401000, memIxProg, memIxBytes, []⟩

theorem memIx_wf : memIxImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem memIxImage_check : memIxImage.check = true := by decide +kernel

/-- The `Host` of `memIxProg`. -/
@[instance_reducible] def memIxHost : Host := memIxImage.host memIx_wf

/-- The 80 data bytes `01 02 .. 50`. -/
def memIxData : List UInt8 := (List.range 80).map fun j => (j + 1).toUInt8

/-- The data memory of `startMemIx`: `memIxData` at 0x600000. -/
def memIxMem0 : DataMem := memIxData.At (0x600000 : BitVec 64)

/-- The data memory after each store of the run. -/
def memIxMem1 : DataMem := Mem.storeInt memIxMem0 0x600010#64 4 0x0c0b0a09
def memIxMem2 : DataMem := Mem.storeInt memIxMem1 0x600020#64 8 (-2)
def memIxMem3 : DataMem := Mem.storeInt memIxMem2 0x600030#64 4 0x11223344
def memIxMem4 : DataMem := Mem.storeInt memIxMem3 0x600038#64 2 0x1234
def memIxMem5 : DataMem := Mem.storeInt memIxMem4 0x600040#64 1 0x5a
def memIxMem6 : DataMem := Mem.storeInt memIxMem5 0x600048#64 8 0x504f4e4d40404040

/-- The general registers of `startMemIx`. -/
def memIxRegs0 : Reg64s := { r12 := 0x600000, r13 := 0x600000, rcx := 1, rdx := 2, r8 := 1 }

/-- The general registers after `mov eax, [r12 + rcx*4 + 4]`. -/
def memIxRegs1 : Reg64s := memIxRegs0.set64 .rax 0x0c0b0a09#64

section
attribute [local instance] memIxHost

theorem memIx_encodable : Encodable Enc.enc (fun _ => {}) :=
  memIxImage.encodable memIx_wf memIxImage_check

theorem memIxHost_progIn : ProgIn S_ext Host.prog := memIxProg_progIn

private theorem memIx_next (k : Nat) (hk : k ≤ 6) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide +kernel

private theorem memIx_canonical (k : Nat) (hk : k ≤ 7) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state, at directive 0. -/
def startMemIx : MachineState := ⟨{ regs := memIxRegs0, dmem := memIxMem0 }, Host.addrOf 0⟩

/-- The post of the run: rax loaded, every store done, at directive 7. -/
def memIxPost (s : MachineState) : Prop :=
  s.data.regs = memIxRegs1 ∧ s.data.dmem = memIxMem6 ∧ s.pc = Host.addrOf 7

local macro "mem_eval" : tactic =>
  `(tactic| rep_mem_eval [memIxMem6, memIxMem5, memIxMem4, memIxMem3, memIxMem2, memIxMem1,
    memIxMem0, memIxData])

private theorem memIx_prog (k : Nat) (hk : k < 7) :
    Host.prog[k]? = some (.instr (match memIxProg[k]? with
      | some (.instr i) => i | _ => .regular .W64 .W64 .ret) : Directive) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-- The state before directive `k`: registers `memIxRegs1`, data memory `m`. -/
def memIxAt (m : DataMem) (k : Nat) (s : MachineState) : Prop :=
  s.data.regs = memIxRegs1 ∧ s.data.dmem = m ∧ s.pc = Host.addrOf k

/-- `CanonSucc` of a state at directive `k + 1` whose registers are `memIxRegs1`. -/
private theorem memIx_canonSucc {s : MachineState} (k : Nat) (hk : k ≤ 6)
    (hpc : s.pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k))
    (hr : s.data.regs = memIxRegs1) : CanonSucc s := by
  refine ⟨by rw [hpc, memIx_next k hk]; exact memIx_canonical (k + 1) (by omega), ?_⟩
  rw [rspOf, hr]
  decide +kernel

/-- Directive 0, `mov eax, [r12 + rcx*4 + 4]`: loads `09 0a 0b 0c` from 0x600008. -/
theorem memIx_step0 : step1C startMemIx (memIxAt memIxMem0 1) := by
  unfold step1C
  rw [step1_eq_instrEffect (memIx_prog 0 (by omega)) rfl]
  dsimp only [memIxProg, List.getElem?_cons_zero]
  rw [movLoad32Ix_instrEffect]
  have ha : ∀ p, NarrowMem.krAddrIx memIxRegs0 .r12 (some ⟨.rcx, .W32⟩) (.int64 4) p =
      0x600008#64 := fun _ => rfl
  simp only [startMemIx, ha]
  refine load_intro (bs := [9, 10, 11, 12]) (by mem_eval) ?_
  have hr : memIxRegs0.set64 .rax ((BitVec.ofInt 32 (Int.ofBytes [9, 10, 11, 12])).zeroExtend 64) =
      memIxRegs1 := by decide +kernel
  exact ⟨⟨hr, rfl, memIx_next 0 (by omega)⟩, memIx_canonSucc 0 (by omega) rfl hr⟩

private theorem storeInt_congr {m : DataMem} {a : BitVec 64} {n n' : Nat} {v v' : Int}
    (hn : n = n') (hv : v = v') : Mem.storeInt m a n v = Mem.storeInt m a n' v' := by
  subst hn hv; rfl

/-- Directive 1, `mov [r13 + rdx*8 + 0], eax`: stores `09 0a 0b 0c` at 0x600010. -/
theorem memIx_step1 {s : MachineState} (h : memIxAt memIxMem0 1 s) :
    step1C s (memIxAt memIxMem1 2) := by
  obtain ⟨hr, hm, hp⟩ := h
  unfold step1C
  rw [step1_eq_instrEffect (memIx_prog 1 (by omega)) hp]
  dsimp only [memIxProg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [movStore32Ix_instrEffect, hr]
  have ha : ∀ p, NarrowMem.krAddrIx memIxRegs1 .r13 (some ⟨.rdx, .W64⟩) (.int64 0) p =
      0x600010#64 := fun _ => rfl
  simp only [ha]
  refine store_intro (bs := [17, 18, 19, 20]) (by rw [hm]; mem_eval) ?_
  exact ⟨⟨hr, by rw [hm]; exact storeInt_congr rfl (by decide +kernel),
    memIx_next 1 (by omega)⟩, memIx_canonSucc 1 (by omega) rfl hr⟩

/-- Directive 2, `mov qword [r12 + r8*8 + 0x18], -2`: stores `fe ff ff ff ff ff ff ff` at
0x600020. -/
theorem memIx_step2 {s : MachineState} (h : memIxAt memIxMem1 2 s) :
    step1C s (memIxAt memIxMem2 3) := by
  obtain ⟨hr, hm, hp⟩ := h
  unfold step1C
  rw [step1_eq_instrEffect (memIx_prog 2 (by omega)) hp]
  dsimp only [memIxProg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [movMI64Ix_instrEffect, hr]
  have ha : ∀ p, NarrowMem.krAddrIx memIxRegs1 .r12 (some ⟨.r8, .W64⟩) (.int64 0x18) p =
      0x600020#64 := fun _ => rfl
  simp only [ha]
  refine store_intro (bs := [33, 34, 35, 36, 37, 38, 39, 40]) (by rw [hm]; mem_eval) ?_
  exact ⟨⟨hr, by rw [hm]; exact storeInt_congr rfl (by decide +kernel),
    memIx_next 2 (by omega)⟩, memIx_canonSucc 2 (by omega) rfl hr⟩

/-- Directive 3, `mov dword [r13 + rdx*2 + 0x2c], 0x11223344`: stores `44 33 22 11` at 0x600030. -/
theorem memIx_step3 {s : MachineState} (h : memIxAt memIxMem2 3 s) :
    step1C s (memIxAt memIxMem3 4) := by
  obtain ⟨hr, hm, hp⟩ := h
  unfold step1C
  rw [step1_eq_instrEffect (memIx_prog 3 (by omega)) hp]
  dsimp only [memIxProg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [movMI32Ix_instrEffect, hr]
  have ha : ∀ p, NarrowMem.krAddrIx memIxRegs1 .r13 (some ⟨.rdx, .W16⟩) (.int64 0x2c) p =
      0x600030#64 := fun _ => rfl
  simp only [ha]
  refine store_intro (bs := [49, 50, 51, 52]) (by rw [hm]; mem_eval) ?_
  exact ⟨⟨hr, by rw [hm]; exact storeInt_congr rfl (by decide +kernel),
    memIx_next 3 (by omega)⟩, memIx_canonSucc 3 (by omega) rfl hr⟩

/-- Directive 4, `mov word [r12 + rcx*1 + 0x37], 0x1234`: stores `34 12` at 0x600038. -/
theorem memIx_step4 {s : MachineState} (h : memIxAt memIxMem3 4 s) :
    step1C s (memIxAt memIxMem4 5) := by
  obtain ⟨hr, hm, hp⟩ := h
  unfold step1C
  rw [step1_eq_instrEffect (memIx_prog 4 (by omega)) hp]
  dsimp only [memIxProg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [movMI16Ix_instrEffect, hr]
  have ha : ∀ p, NarrowMem.krAddrIx memIxRegs1 .r12 (some ⟨.rcx, .W8⟩) (.int64 0x37) p =
      0x600038#64 := fun _ => rfl
  simp only [ha]
  refine store_intro (bs := [57, 58]) (by rw [hm]; mem_eval) ?_
  exact ⟨⟨hr, by rw [hm]; exact storeInt_congr rfl (by decide +kernel),
    memIx_next 4 (by omega)⟩, memIx_canonSucc 4 (by omega) rfl hr⟩

/-- Directive 5, `mov byte [r13 + rdx*4 + 0x38], 0x5a`: stores `5a` at 0x600040. -/
theorem memIx_step5 {s : MachineState} (h : memIxAt memIxMem4 5 s) :
    step1C s (memIxAt memIxMem5 6) := by
  obtain ⟨hr, hm, hp⟩ := h
  unfold step1C
  rw [step1_eq_instrEffect (memIx_prog 5 (by omega)) hp]
  dsimp only [memIxProg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [movMI8Ix_instrEffect, hr]
  have ha : ∀ p, NarrowMem.krAddrIx memIxRegs1 .r13 (some ⟨.rdx, .W32⟩) (.int64 0x38) p =
      0x600040#64 := fun _ => rfl
  simp only [ha]
  refine store_intro (bs := [65]) (by rw [hm]; mem_eval) ?_
  exact ⟨⟨hr, by rw [hm]; exact storeInt_congr rfl (by decide +kernel),
    memIx_next 5 (by omega)⟩, memIx_canonSucc 5 (by omega) rfl hr⟩

/-- Directive 6, `xor [r12 + r8*8 + 0x40], rax`: reads `49 .. 50` at 0x600048, writes the xor with
rax = 0x0c0b0a09 back, for every value of the undefined AF. -/
theorem memIx_step6 {s : MachineState} (h : memIxAt memIxMem5 6 s) :
    step1C s memIxPost := by
  obtain ⟨hr, hm, hp⟩ := h
  unfold step1C
  rw [step1_eq_instrEffect (memIx_prog 6 (by omega)) hp]
  dsimp only [memIxProg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [xorMR64Ix_instrEffect, hr]
  have ha : ∀ p, NarrowMem.krAddrIx memIxRegs1 .r12 (some ⟨.r8, .W64⟩) (.int64 0x40) p =
      0x600048#64 := fun _ => rfl
  simp only [ha]
  refine load_intro (bs := [73, 74, 75, 76, 77, 78, 79, 80]) (by rw [hm]; mem_eval) ?_
  intro af
  dsimp only
  rw [hr, ha]
  refine store_intro (bs := [73, 74, 75, 76, 77, 78, 79, 80]) (by rw [hm]; mem_eval) ?_
  exact ⟨⟨rfl, by rw [hm]; exact storeInt_congr rfl (by decide +kernel),
    memIx_next 6 (by omega)⟩, memIx_canonSucc 6 (by omega) rfl rfl⟩

/-- Kraken: from `startMemIx`, the seven instructions of `memIxProg` reach `memIxPost`. -/
theorem memIx_seven_steps : Eventually step1C memIxPost startMemIx :=
  .step _ _ memIx_step0 fun _ h1 => .step _ _ (memIx_step1 h1) fun _ h2 =>
  .step _ _ (memIx_step2 h2) fun _ h3 => .step _ _ (memIx_step3 h3) fun _ h4 =>
  .step _ _ (memIx_step4 h4) fun _ h5 => .step _ _ (memIx_step5 h5) fun _ h6 =>
  .step _ _ (memIx_step6 h6) fun _ h => .done _ h

/-- The bytes the run's stores leave in the data memory. -/
theorem memIxMem6_bytes :
    Mem.loadBytes memIxMem6 0x600010#64 4 = some [0x09, 0x0a, 0x0b, 0x0c] ∧
    Mem.loadBytes memIxMem6 0x600020#64 8 =
      some [0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] ∧
    Mem.loadBytes memIxMem6 0x600030#64 4 = some [0x44, 0x33, 0x22, 0x11] ∧
    Mem.loadBytes memIxMem6 0x600038#64 2 = some [0x34, 0x12] ∧
    Mem.loadBytes memIxMem6 0x600040#64 1 = some [0x5a] ∧
    Mem.loadBytes memIxMem6 0x600048#64 8 =
      some [0x40, 0x40, 0x40, 0x40, 0x4d, 0x4e, 0x4f, 0x50] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> mem_eval

theorem memIx_end : memIxImage.base + (memIxImage.exeProg.map (·.size)).sum = 0x40102f := by
  decide +kernel

/-- No code byte is in `memIxMem0` (0x600000-0x60004f). -/
theorem memIxMem0_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    CodeDisjoint Enc.enc hints memIxMem0 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt memIx_wf memIx_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp [memIxData] at h2
    omega

/-- `R` holds for `startMemIx`. -/
theorem startMemIx_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startMemIx σ :=
  rTotal Enc.enc (fun _ => {}) _ hne memIx_encodable (memIxImage.codeConsistent memIx_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp [memIxData] at h
      exact canonical_of_lt (by omega))
    (memIx_canonical 0 (by omega)) (memIxMem0_codeDisjoint _)

end

/-- `headline_ext` on `memIxHost` from `startMemIx`: a model run of at least one step to a state
`R`-related to the Kraken state after the seven `S_memIx` instructions (rax = 0x0c0b0a09, the
data memory `memIxMem6`, at directive 7). -/
theorem headline_ext_memIx_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := memIxHost
    ∃ σ, R Enc.enc (fun _ => {}) startMemIx σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ memIxPost s' ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  letI := memIxHost
  obtain ⟨σ, hR⟩ := startMemIx_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startMemIx σ _ memIxHost_progIn memIx_encodable hR
      memIx_seven_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startMemIx σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by decide +kernel)

end KrakenRefinement.Ext
