import KrakenRefinement.Ext.XchgWitness

/-!
# Stage T1 (`Xchg`, pass 2): non-vacuity of `headline_ext` through the memory form at the other
operands

`xchgAnyHost` lays out `xchgAnyProg` (`Ext/Xchg.lean`: the memory form at every width,
rip-relative, absolute and index-only at address size 64, and a base register, base and index,
absolute and index-only at address size 32) at 0x401000 with the bytes the encoder emits under
the default hint (`xchgAnyImage_check`, by kernel evaluation; the same bytes as GNU `as` on the
AT&T listing, Intel syntax as `objdump -M intel` prints it):

```
0x401000  48 87 05 f9 ef 1f 00           xchg QWORD PTR [rip+0x1feff9],rax
0x401007  86 14 25 00 00 60 00           xchg BYTE PTR ds:0x600000,dl
0x40100e  66 87 0c 0d f8 ff ff ff        xchg WORD PTR [rcx*1-0x8],cx
0x401016  46 87 0c ed 10 00 00 00        xchg DWORD PTR [r13*8+0x10],r9d
0x40101e  67 40 86 7f 03                 xchg BYTE PTR [edi+0x3],dil
0x401023  67 66 46 87 44 86 fc           xchg WORD PTR [esi+r8d*4-0x4],r8w
0x40102a  67 87 04 25 00 00 60 00        xchg DWORD PTR [eiz*1+0x600000],eax
0x401032  67 48 87 2c 2d 10 00 60 00     xchg QWORD PTR [ebp*1+0x600010],rbp
```

Every premise of `headline_ext` holds on it (`ProgIn S_ext`, `Encodable`, `R` for the start
states with the eight data bytes `01 .. 08` at 0x600000), and a Kraken run whose step is not
`False`:
* `xchgRip_first_step`: from `startXchgRip` (rax = 0x1111111111111111, directive 0), one step of
  the rip-relative `xchg` (0x401007 + 0x1feff9 = 0x600000) stores `11 × 8` at 0x600000 and gives
  rax = 0x0807060504030201 at directive 1;
* `xchgA32_first_step`: from `startXchgA32` (rbp = 0xfffffffffffffff0, directive 7), one step of
  `xchg [ebp*1 + 0x600010], rbp` (address size 32, the register is the index; the 32-bit sum
  0xfffffff0 + 0x600010 wraps to 0x600000) stores `f0 ff ff ff ff ff ff ff` at 0x600000 and
  gives rbp = 0x0807060504030201 at directive 8.
`headline_ext_xchgRip_witness` and `headline_ext_xchgA32_witness` apply `headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Xchg KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `xchgAnyProg` under the default hint. -/
def xchgAnyBytes : List (List Nat) :=
  [[0x48, 0x87, 0x05, 0xF9, 0xEF, 0x1F, 0x00], [0x86, 0x14, 0x25, 0x00, 0x00, 0x60, 0x00],
   [0x66, 0x87, 0x0C, 0x0D, 0xF8, 0xFF, 0xFF, 0xFF], [0x46, 0x87, 0x0C, 0xED, 0x10, 0x00, 0x00, 0x00],
   [0x67, 0x40, 0x86, 0x7F, 0x03], [0x67, 0x66, 0x46, 0x87, 0x44, 0x86, 0xFC],
   [0x67, 0x87, 0x04, 0x25, 0x00, 0x00, 0x60, 0x00],
   [0x67, 0x48, 0x87, 0x2C, 0x2D, 0x10, 0x00, 0x60, 0x00]]

/-- `xchgAnyProg` at 0x401000, no GOT. -/
def xchgAnyImage : Image := ⟨0x401000, xchgAnyProg, xchgAnyBytes, []⟩

theorem xchgAny_wf : xchgAnyImage.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem xchgAnyImage_check : xchgAnyImage.check = true := by decide +kernel

/-- The `Host` of `xchgAnyProg`. -/
@[instance_reducible] def xchgAnyHost : Host := xchgAnyImage.host xchgAny_wf

/-- The data memory of both start states: `01 .. 08` at 0x600000. -/
def xchgMem8 : DataMem := ([1, 2, 3, 4, 5, 6, 7, 8] : List UInt8).At (0x600000 : BitVec 64)

section
attribute [local instance] xchgAnyHost

theorem xchgAny_encodable : Encodable Enc.enc (fun _ => {}) :=
  xchgAnyImage.encodable xchgAny_wf xchgAnyImage_check

theorem xchgAnyHost_progIn : ProgIn S_ext Host.prog := xchgAnyProg_progIn

private theorem xchgAny_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64
      (.xchg (.mem ⟨some .rip, none, .int64 0x1feff9⟩) (.low .rax .W64))) : Directive) := rfl

private theorem xchgAny_prog_7 :
    Host.prog[7]? = some (.instr (.regular .W32 .W64
      (.xchg (.mem ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩) (.low .rbp .W64))) :
        Directive) := rfl

private theorem xchgAny_next_0 :
    Host.addrOf 0 + Int64.ofNat (Host.layout.instrSize 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem xchgAny_next_7 :
    Host.addrOf 7 + Int64.ofNat (Host.layout.instrSize 7) = Host.addrOf 8 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem xchgAny_canonical (k : Nat) (hk : k ≤ 8) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide +kernel
  | _ + 9, h => exact absurd h (by omega)

/-- Kraken's start state for the rip-relative run: rax = 0x1111111111111111, directive 0. -/
def startXchgRip : MachineState :=
  ⟨{ regs := { rax := 0x1111111111111111 }, dmem := xchgMem8 }, Host.addrOf 0⟩

/-- Kraken's start state for the address-size-32 run: rbp = 0xfffffffffffffff0, directive 7. -/
def startXchgA32 : MachineState :=
  ⟨{ regs := { rbp := 0xfffffffffffffff0 }, dmem := xchgMem8 }, Host.addrOf 7⟩

/-- The post of the rip-relative run: `11 × 8` at 0x600000, rax = 0x0807060504030201, directive 1. -/
def xchgRipPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 8 = some [0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11] ∧
    s.data.regs.get64 .rax = 0x0807060504030201#64 ∧ s.pc = Host.addrOf 1

/-- The post of the address-size-32 run: `f0 ff × 7` at 0x600000, rbp = 0x0807060504030201,
directive 8. -/
def xchgA32Post (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600000 8 = some [0xF0, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF] ∧
    s.data.regs.get64 .rbp = 0x0807060504030201#64 ∧ s.pc = Host.addrOf 8

private theorem xchgRip_addr :
    krAddrAny startXchgRip.data.regs ⟨some .rip, none, .int64 0x1feff9⟩ ⟨Host.addrOf 0, nxt 0⟩ =
      0x600000#64 := by
  decide +kernel

private theorem xchgA32_addr :
    krAddrAny32 startXchgA32.data.regs ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩
      ⟨Host.addrOf 7, nxt 7⟩ = 0x600000#64 := by
  decide +kernel

/-- Kraken: one step of the rip-relative `xchg` from `startXchgRip`. -/
theorem xchgRip_first_step : Eventually step1C xchgRipPost startXchgRip := by
  refine .step _ xchgRipPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect xchgAny_prog_0 rfl]
  have hl : Mem.loadBytes startXchgRip.data.dmem (krAddrAny startXchgRip.data.regs
      ⟨some .rip, none, .int64 0x1feff9⟩ ⟨Host.addrOf 0, nxt 0⟩) Width.W64.bytes =
        some [1, 2, 3, 4, 5, 6, 7, 8] := by
    rw [xchgRip_addr]; rep_mem_eval [startXchgRip, xchgMem8]
  refine xchg_mA_intro 0 ⟨some .rip, none, .int64 0x1feff9⟩ (.low .rax .W64) _ _ hl ?_
  refine storeW_intro hl ?_
  refine ⟨⟨?_, ?_, xchgAny_next_0⟩, ?_, ?_⟩
  · rw [xchgRip_addr]; rep_mem_eval [startXchgRip, xchgMem8]
  · decide +kernel
  · show Canonical (nxt 0).toBitVec
    rw [nxt, xchgAny_next_0]
    exact xchgAny_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (startXchgRip.data.regs.get64 .rsp))

/-- Kraken: one step of `xchg [ebp*1 + 0x600010], rbp` (address size 32) from `startXchgA32`. -/
theorem xchgA32_first_step : Eventually step1C xchgA32Post startXchgA32 := by
  refine .step _ xchgA32Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect xchgAny_prog_7 rfl]
  have hl : Mem.loadBytes startXchgA32.data.dmem (krAddrAny32 startXchgA32.data.regs
      ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩ ⟨Host.addrOf 7, nxt 7⟩) Width.W64.bytes =
        some [1, 2, 3, 4, 5, 6, 7, 8] := by
    rw [xchgA32_addr]; rep_mem_eval [startXchgA32, xchgMem8]
  refine xchg_mA32_intro 7 ⟨none, some ⟨.rbp, .W8⟩, .int64 0x600010⟩ (.low .rbp .W64) _ _ hl ?_
  refine storeW_intro hl ?_
  refine ⟨⟨?_, ?_, xchgAny_next_7⟩, ?_, ?_⟩
  · rw [xchgA32_addr]; rep_mem_eval [startXchgA32, xchgMem8]
  · decide +kernel
  · show Canonical (nxt 7).toBitVec
    rw [nxt, xchgAny_next_7]
    exact xchgAny_canonical 8 (by omega)
  · exact (by decide +kernel : Canonical (startXchgA32.data.regs.get64 .rsp))

theorem xchgAny_end :
    xchgAnyImage.base + (xchgAnyImage.exeProg.map (·.size)).sum = 0x40103b := by
  decide +kernel

/-- No code byte is in `xchgMem8` (0x600000-0x600007). -/
theorem xchgMem8_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    CodeDisjoint Enc.enc hints xchgMem8 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddr_lt xchgAny_wf xchgAny_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for a start state with data memory `xchgMem8` at a directive address. -/
theorem xchgAny_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 8) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d, dmem := xchgMem8 }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne xchgAny_encodable
    (xchgAnyImage.codeConsistent xchgAny_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (xchgAny_canonical k hk) (xchgMem8_codeDisjoint _)

end

/-- `headline_ext` on `xchgAnyHost` from `startXchgRip`: a model run of at least one step to a
state `R`-related to a Kraken state in which the rip-relative `xchg` has stored `11 × 8` at
0x600000 and loaded 0x0807060504030201 into rax, at directive 1. -/
theorem headline_ext_xchgRip_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := xchgAnyHost
    ∃ σ, R Enc.enc (fun _ => {}) startXchgRip σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ xchgRipPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := xchgAnyHost
  obtain ⟨σ, hR⟩ := xchgAny_start_R hne { rax := 0x1111111111111111 } 0 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startXchgRip σ _ xchgAnyHost_progIn xchgAny_encodable hR
      xchgRip_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startXchgRip σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startXchgRip, xchgMem8])

/-- `headline_ext` on `xchgAnyHost` from `startXchgA32`: a model run of at least one step to a
state `R`-related to a Kraken state in which `xchg [ebp*1 + 0x600010], rbp` has stored
`f0 ff × 7` at 0x600000 and loaded 0x0807060504030201 into rbp, at directive 8. -/
theorem headline_ext_xchgA32_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := xchgAnyHost
    ∃ σ, R Enc.enc (fun _ => {}) startXchgA32 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ xchgA32Post s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := xchgAnyHost
  obtain ⟨σ, hR⟩ := xchgAny_start_R hne { rbp := 0xfffffffffffffff0 } 7 (by omega)
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startXchgA32 σ _ xchgAnyHost_progIn xchgAny_encodable hR
      xchgA32_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startXchgA32 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.1 (by rep_mem_eval [startXchgA32, xchgMem8])

end KrakenRefinement.Ext
