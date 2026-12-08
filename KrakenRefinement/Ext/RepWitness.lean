import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Rep

/-!
# Stage E6 (`String`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`stringHost` lays out `stringProg` (all 32 `S_string` forms) at 0x401000 with the bytes the
encoder emits under the default hint (`stringImage_check`, by kernel evaluation):

```
0x401000  f3 a4         rep movsb          0x401020  67 f3 a4      rep movsb  (aw 32)
0x401002  66 f3 a5      rep movsw          0x401023  67 66 f3 a5   rep movsw  (aw 32)
0x401005  f3 a5         rep movsd          0x401027  67 f3 a5      rep movsd  (aw 32)
0x401007  f3 48 a5      rep movsq          0x40102a  67 f3 48 a5   rep movsq  (aw 32)
0x40100a  a4            movsb              0x40102e  67 a4         movsb  (aw 32)
0x40100b  66 a5         movsw              0x401030  67 66 a5      movsw  (aw 32)
0x40100d  a5            movsd              0x401033  67 a5         movsd  (aw 32)
0x40100e  48 a5         movsq              0x401035  67 48 a5      movsq  (aw 32)
0x401010  f3 aa         rep stosb          0x401038  67 f3 aa      rep stosb  (aw 32)
0x401012  66 f3 ab      rep stosw          0x40103b  67 66 f3 ab   rep stosw  (aw 32)
0x401015  f3 ab         rep stosd          0x40103f  67 f3 ab      rep stosd  (aw 32)
0x401017  f3 48 ab      rep stosq          0x401042  67 f3 48 ab   rep stosq  (aw 32)
0x40101a  aa            stosb              0x401046  67 aa         stosb  (aw 32)
0x40101b  66 ab         stosw              0x401048  67 66 ab      stosw  (aw 32)
0x40101d  ab            stosd              0x40104b  67 ab         stosd  (aw 32)
0x40101e  48 ab         stosq              0x40104d  67 48 ab      stosq  (aw 32)
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`stringProg_progIn`, from the
classifier), `Encodable` (`string_encodable`), `R` for the start state (`rTotal`), and a Kraken
run whose step is not `False`: `repMovsb_first_step`, from `startRep` (rsi = 0x600000,
rdi = 0x600002, rcx = 2, the four data bytes `11 22 00 00` at 0x600000), one step of `rep movsb`
copies two bytes, so 0x600002 holds `11 22`, rcx = 0, and the pc is at directive 1.
`headline_ext_repMovsb_witness` applies `headline_ext` to it: a model run of at least one step
to a state `R`-related to that Kraken state.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Rep

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `stringProg` under the default hint. -/
def stringBytes : List (List Nat) :=
  [[0xF3, 0xA4], [0x66, 0xF3, 0xA5], [0xF3, 0xA5], [0xF3, 0x48, 0xA5], [0xA4], [0x66, 0xA5],
   [0xA5], [0x48, 0xA5], [0xF3, 0xAA], [0x66, 0xF3, 0xAB], [0xF3, 0xAB], [0xF3, 0x48, 0xAB],
   [0xAA], [0x66, 0xAB], [0xAB], [0x48, 0xAB],
   [0x67, 0xF3, 0xA4], [0x67, 0x66, 0xF3, 0xA5], [0x67, 0xF3, 0xA5], [0x67, 0xF3, 0x48, 0xA5],
   [0x67, 0xA4], [0x67, 0x66, 0xA5], [0x67, 0xA5], [0x67, 0x48, 0xA5],
   [0x67, 0xF3, 0xAA], [0x67, 0x66, 0xF3, 0xAB], [0x67, 0xF3, 0xAB], [0x67, 0xF3, 0x48, 0xAB],
   [0x67, 0xAA], [0x67, 0x66, 0xAB], [0x67, 0xAB], [0x67, 0x48, 0xAB]]

/-- `stringProg` at 0x401000, no GOT. -/
def stringImage : Image := ⟨0x401000, stringProg, stringBytes, []⟩

theorem string_noWrap : stringImage.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem stringImage_check : stringImage.check = true := by decide +kernel

/-- The `Host` of `stringProg`. -/
@[instance_reducible] def stringHost : Host := stringImage.host string_noWrap

/-- The data memory of `startRep`: `11 22 00 00` at 0x600000. -/
def repMem : DataMem := ([0x11, 0x22, 0, 0] : List UInt8).At (0x600000 : BitVec 64)

section
attribute [local instance] stringHost

theorem string_encodable : Encodable Enc.enc (fun _ => {}) :=
  stringImage.encodable string_noWrap stringImage_check

theorem stringHost_progIn : ProgIn S_ext Host.prog := stringProg_progIn

private theorem string_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8 (.movs true)) : Directive) := rfl

private theorem string_next_0 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem string_canonical (k : Nat) (hk : k ≤ 32) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- Kraken's start state for the `rep movsb` run, at directive 0. -/
def startRep : MachineState :=
  ⟨{ regs := { rsi := 0x600000, rdi := 0x600002, rcx := 2 }, dmem := repMem }, Host.addrOf 0⟩

/-- The post of the run: the two bytes copied, the count zero, at directive 1. -/
def repPost (s : MachineState) : Prop :=
  Mem.loadBytes s.data.dmem 0x600002 2 = some [0x11, 0x22] ∧ s.data.regs.get64 .rcx = 0 ∧
    s.pc = Host.addrOf 1

theorem load_intro {d : MachineData} {addr : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (hl : Mem.loadBytes d.dmem addr w.bytes = some bs)
    (h : (ret (BitVec.ofInt w.bits (Int.ofBytes bs)) d).All P) : (d.load addr w ret).All P := by
  unfold MachineData.load
  rw [Effects.All_require_read_access]
  simp only [Mem.loadInt, hl]
  exact h

theorem store_intro {d : MachineData} {addr : BitVec 64} {w : Width} {v : w.type}
    {ret : MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (hl : Mem.loadBytes d.dmem addr w.bytes = some bs)
    (h : (ret { d with dmem := Mem.storeInt d.dmem addr w.bytes v.toInt }).All P) :
    (d.store addr (w := w) v ret).All P := by
  unfold MachineData.store
  rw [Effects.All_require_write_access]
  simp only [Mem.loadInt, hl]
  exact h

/-- Evaluates a `Mem.loadBytes` of the stores into `repMem` to a literal: the lookups become
list indexing (`get?_At`), then the kernel decides the closed goal. -/
local macro "mem_eval" : tactic => `(tactic| (
  simp (disch := decide) only [startRep, repMem, MachineData.stepString, Mem.loadBytes, Mem.storeInt, Mem.storeBytes,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.get?_eq_getElem?,
    get?_At, List.range_succ, List.range_zero]
  decide +kernel))

/-- Kraken: one step of `rep movsb` from `startRep` copies `11 22` from 0x600000 to 0x600002. -/
theorem repMovsb_first_step : Eventually step1C repPost startRep := by
  refine .step _ repPost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect string_prog_0 rfl, movs_instrEffect]
  simp only [↓reduceIte]
  unfold MachineData.repString
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (by decide +kernel),
    show (startRep.data.regs.get (.low .rcx .W64)).toNat = 2 from by decide +kernel]
  simp only [MachineData.repeatString, movsStep]
  refine load_intro (bs := [0x11]) (by mem_eval) ?_
  refine store_intro (bs := [0]) (by mem_eval) ?_
  refine load_intro (bs := [0x22]) (by mem_eval) ?_
  refine store_intro (bs := [0]) (by mem_eval) ?_
  refine ⟨⟨by mem_eval, by decide +kernel, string_next_0⟩, ?_, by decide +kernel⟩
  show Canonical (Host.addrOf 0 + _).toBitVec
  rw [string_next_0]
  exact string_canonical 1 (by omega)

theorem string_end : stringImage.base + (stringImage.exeProg.map (·.size)).sum = 0x401050 := by
  decide +kernel

/-- Every code byte of `stringHost` lies below `0x401050`, the end of `stringProg`. -/
theorem string_byteAddr_lt (hints : Nat → Enc.enc.Hint) {k j : Nat}
    (hj : j < (codeBytes Enc.enc hints k).length) : (byteAddr k j).toNat < 0x401050 := by
  have htot :
      Host.exe.sizeBefore Host.exe.program.length = (stringImage.exeProg.map (·.size)).sum := by
    simp only [Kraken.Executable.sizeBefore, List.take_length]
    rw [show Host.exe.program = stringImage.exeProg from stringImage.apply_program]
  have hst : Host.exe.startAddr.toBitVec.toNat = stringImage.base := by
    show (Int64.ofNat stringImage.base).toBitVec.toNat = _
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := string_end; omega)
  have hend := string_end
  have := byteAddr_toNat_lt (enc_codeBytes_le hints) (by rw [htot, hst]; omega) hj
  rw [htot, hst] at this
  omega

/-- No code byte is in `repMem` (0x600000-0x600003). -/
theorem repMem_codeDisjoint (hints : Nat → Enc.enc.Hint) : CodeDisjoint Enc.enc hints repMem :=
  fun _ _ hj hm => by
    have h1 := string_byteAddr_lt hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startRep`. -/
theorem startRep_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startRep σ :=
  rTotal Enc.enc (fun _ => {}) _ hne string_encodable (stringImage.codeConsistent string_noWrap _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (string_canonical 0 (by omega)) (repMem_codeDisjoint _)

end

/-- `headline_ext` on `stringHost` from `startRep`: a model run of at least one step to a state
`R`-related to a Kraken state in which `rep movsb` has copied `11 22` to 0x600002, with rcx = 0
at directive 1. -/
theorem headline_ext_repMovsb_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := stringHost
    ∃ σ, R Enc.enc (fun _ => {}) startRep σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ repPost s' ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := stringHost
  obtain ⟨σ, hR⟩ := startRep_R hne
  obtain ⟨n, σ', s', hrun, hpost, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startRep σ _ stringHost_progIn string_encodable hR
      repMovsb_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hpost, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startRep σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hpost.2.1 (by decide +kernel)

end KrakenRefinement.Ext
