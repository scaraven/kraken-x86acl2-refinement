import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.NarrowRI

/-!
# Stage E11 (`NarrowRI`): non-vacuity of `headline_ext` through the new forms (§2.3 (4))

`narrowRIHost` lays out `narrowRIProg` at 0x401000 with the bytes the encoder emits under the
default hint (`narrowRIImage_check`, by kernel evaluation; the 57 bytes equal GNU `as` output):

```
0x401000  04 05              add al,5          0x40101f  80 cf 01           or bh,1
0x401002  66 41 81 c9 34 12  or r9w,0x1234     0x401022  66 25 00 ff        and ax,0xff00
0x401008  80 e4 0f           and ah,0xf        0x401026  41 80 eb 7f        sub r11b,0x7f
0x40100b  66 83 e9 fd        sub cx,-3         0x40102a  66 83 f2 f0        xor dx,0xfff0
0x40100f  40 80 f6 80        xor sil,0x80      0x40102e  80 fd 00           cmp ch,0
0x401013  66 3d 00 10        cmp ax,0x1000     0x401031  66 41 f7 c5 01 80  test r13w,0x8001
0x401017  f6 c6 40           test dh,0x40      0x401037  a8 81              test al,0x81
0x40101a  66 41 83 c2 07     add r10w,7
```

The 15 directives cover every (operation, width) form of the batch, so `narrowRIImage_check` also
shows that the encoder accepts every form.

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`narrowRIProg_progIn`), `Encodable`
(`narrowRI_encodable`), `R` for the start state (`rTotal`), and a Kraken run whose step is not
`False`: `addAl_first_step`, from `startAddAl` (rax = 0x1_0000_00FE, pc = directive 0), one step of
`add al, 5` gives rax = 0x1_0000_0003 (bits 8..63 kept, the carry out of bit 7 dropped) at
directive 1. `headline_ext_addAl_witness` applies `headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `narrowRIProg` under the default hint. -/
def narrowRIBytes : List (List Nat) :=
  [[0x04, 0x05], [0x66, 0x41, 0x81, 0xC9, 0x34, 0x12], [0x80, 0xE4, 0x0F],
   [0x66, 0x83, 0xE9, 0xFD], [0x40, 0x80, 0xF6, 0x80], [0x66, 0x3D, 0x00, 0x10],
   [0xF6, 0xC6, 0x40], [0x66, 0x41, 0x83, 0xC2, 0x07], [0x80, 0xCF, 0x01],
   [0x66, 0x25, 0x00, 0xFF], [0x41, 0x80, 0xEB, 0x7F], [0x66, 0x83, 0xF2, 0xF0],
   [0x80, 0xFD, 0x00], [0x66, 0x41, 0xF7, 0xC5, 0x01, 0x80], [0xA8, 0x81]]

/-- `narrowRIProg` at 0x401000, no GOT. -/
def narrowRIImage : Image := ⟨0x401000, narrowRIProg, narrowRIBytes, []⟩

theorem narrowRI_noWrap : narrowRIImage.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem narrowRIImage_check : narrowRIImage.check = true := by decide +kernel

/-- The `Host` of `narrowRIProg`. -/
@[instance_reducible] def narrowRIHost : Host := narrowRIImage.host narrowRI_noWrap

section
attribute [local instance] narrowRIHost

theorem narrowRI_encodable : Encodable Enc.enc (fun _ => {}) :=
  narrowRIImage.encodable narrowRI_noWrap narrowRIImage_check

theorem narrowRIHost_progIn : ProgIn S_ext Host.prog := narrowRIProg_progIn

private theorem narrowRI_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8
      (BOp.add.mk (.reg (.low .rax .W8)) (.imm (.int64 5)))) : Directive) := rfl

private theorem narrowRI_next_0 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrowRI_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `add al, 5` run: rax = 0x1_0000_00FE, at directive 0. -/
def startAddAl : MachineState := ⟨{ regs := { rax := 0x1000000FE } }, Host.addrOf 0⟩

/-- `R` holds for the start state. -/
theorem narrowRI_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startAddAl σ :=
  rTotal Enc.enc (fun _ => {}) _ hne narrowRI_encodable
    (narrowRIImage.codeConsistent narrowRI_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (narrowRI_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `add al, 5` from rax = 0x1_0000_00FE. -/
theorem addAl_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x100000003#64 ∧ s.pc = Host.addrOf 1)
      startAddAl := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x100000003#64 ∧ s.pc = Host.addrOf 1) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrowRI_prog_0 rfl, bop_imm_instrEffect]
  intro af
  refine ⟨⟨?_, narrowRI_next_0⟩, ?_, ?_⟩
  · revert af; decide +kernel
  · show Canonical (Host.addrOf 0 + _).toBitVec
    rw [narrowRI_next_0]; exact narrowRI_canonical 1 (by omega)
  · revert af; decide +kernel

end

/-- `headline_ext` on `narrowRIHost` from `startAddAl`: a model run of at least one step to a
state `R`-related to a Kraken state with rax = 0x1_0000_0003 at directive 1. -/
theorem headline_ext_addAl_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowRIHost
    ∃ σ, R Enc.enc (fun _ => {}) startAddAl σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x100000003#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowRIHost
  obtain ⟨σ, hR⟩ := narrowRI_start_R hne
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startAddAl σ _ narrowRIHost_progIn narrowRI_encodable hR
      addAl_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startAddAl σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
