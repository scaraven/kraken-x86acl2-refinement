import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Narrow

/-!
# Stage E8 (`Narrow`): non-vacuity of `headline_ext` through the new forms (EXTEND-ABC §2.3 (4))

`narrowHost` lays out `narrowProg` at 0x401000 with the bytes the encoder emits under the default
hint (`narrowImage_check`, by kernel evaluation; the 63 bytes equal GNU `as` output):

```
0x401000  00 dc         add ah,bl         0x40101f  66 01 d0      add ax,dx
0x401002  66 44 29 c9   sub cx,r9w        0x401022  28 f5         sub ch,dh
0x401006  84 ee         test dh,ch        0x401024  66 41 85 dd   test r13w,bx
0x401008  44 30 d6      xor sil,r10b      0x401028  66 31 c0      xor ax,ax
0x40100b  fe c7         inc bh            0x40102b  66 41 09 d8   or r8w,bx
0x40100d  66 f7 d8      neg ax            0x40102f  20 fc         and ah,bh
0x401010  66 41 f7 d4   not r12w          0x401031  66 41 39 cb   cmp r11w,cx
0x401014  40 fe cf      dec dil           0x401035  66 ff c0      inc ax
0x401017  08 e8         or al,ch          0x401038  f6 de         neg dh
0x401019  66 41 21 d0   and r8w,dx        0x40103a  f6 d5         not ch
0x40101d  38 e7         cmp bh,ah         0x40103c  66 ff c9      dec cx
```

The 22 directives are one per (operation, width) form of the batch, so `narrowImage_check` also
shows that the encoder accepts every form.

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`narrowProg_progIn`, from the
classifier), `Encodable` (`narrow_encodable`), `R` for the start states (`rTotal`), and a Kraken
run whose step is not `False`:
* `addAh_first_step`: from `startAddAh` (rax = 0x0102, rbx = 5, pc = directive 0), one step of
  `add ah, bl` gives rax = 0x0602 (only bits 8..15 change) at directive 1;
* `negAx_first_step`: from `startNegAx` (rax = 0x1_0000_0005, pc = directive 5), one step of
  `neg ax` gives rax = 0x1_0000_FFFB (bits 16..63 kept) at directive 6.
`headline_ext_addAh_witness` and `headline_ext_negAx_witness` apply `headline_ext` to them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `narrowProg` under the default hint. -/
def narrowBytes : List (List Nat) :=
  [[0x00, 0xDC], [0x66, 0x44, 0x29, 0xC9], [0x84, 0xEE], [0x44, 0x30, 0xD6], [0xFE, 0xC7],
   [0x66, 0xF7, 0xD8], [0x66, 0x41, 0xF7, 0xD4], [0x40, 0xFE, 0xCF], [0x08, 0xE8],
   [0x66, 0x41, 0x21, 0xD0], [0x38, 0xE7],
   [0x66, 0x01, 0xD0], [0x28, 0xF5], [0x66, 0x41, 0x85, 0xDD], [0x66, 0x31, 0xC0],
   [0x66, 0x41, 0x09, 0xD8], [0x20, 0xFC], [0x66, 0x41, 0x39, 0xCB], [0x66, 0xFF, 0xC0],
   [0xF6, 0xDE], [0xF6, 0xD5], [0x66, 0xFF, 0xC9]]

/-- `narrowProg` at 0x401000, no GOT. -/
def narrowImage : Image := ⟨0x401000, narrowProg, narrowBytes, []⟩

theorem narrow_noWrap : narrowImage.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem narrowImage_check : narrowImage.check = true := by decide +kernel

/-- The `Host` of `narrowProg`. -/
@[instance_reducible] def narrowHost : Host := narrowImage.host narrow_noWrap

section
attribute [local instance] narrowHost

theorem narrow_encodable : Encodable Enc.enc (fun _ => {}) :=
  narrowImage.encodable narrow_noWrap narrowImage_check

theorem narrowHost_progIn : ProgIn S_ext Host.prog := narrowProg_progIn

private theorem narrow_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W8
      (BOp.add.mk (.reg .ah) (.regOrMem (.reg (.low .rbx .W8))))) : Directive) := rfl

private theorem narrow_prog_5 :
    Host.prog[5]? = some (.instr (.regular .W64 .W16 (UOp.neg.mk (.reg (.low .rax .W16)))) :
      Directive) := rfl

private theorem narrow_next_0 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrow_next_5 :
    Host.addrOf 5 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 5) = Host.addrOf 6 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem narrow_canonical (k : Nat) (hk : k ≤ 22) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ =>
    decide +kernel
  | _ + 23, h => exact absurd h (by omega)

/-- Kraken's start state for the `add ah, bl` run: rax = 0x0102, rbx = 5, at directive 0. -/
def startAddAh : MachineState := ⟨{ regs := { rax := 0x0102, rbx := 5 } }, Host.addrOf 0⟩

/-- Kraken's start state for the `neg ax` run: rax = 0x1_0000_0005, at directive 5. -/
def startNegAx : MachineState := ⟨{ regs := { rax := 0x100000005 } }, Host.addrOf 5⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem narrow_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : Reg64s) (k : Nat)
    (hk : k ≤ 22) :
    ∃ σ, R Enc.enc (fun _ => {}) ⟨{ regs := d }, Host.addrOf k⟩ σ :=
  rTotal Enc.enc (fun _ => {}) _ hne narrow_encodable (narrowImage.codeConsistent narrow_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (narrow_canonical k hk) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `add ah, bl` from rax = 0x0102, rbx = 5, whatever the AF draw. -/
theorem addAh_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x0602#64 ∧ s.pc = Host.addrOf 1)
      startAddAh := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x0602#64 ∧ s.pc = Host.addrOf 1) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrow_prog_0 rfl, bop_reg_instrEffect]
  intro af
  refine ⟨⟨?_, narrow_next_0⟩, ?_, ?_⟩
  · revert af; decide +kernel
  · show Canonical (Host.addrOf 0 + _).toBitVec
    rw [narrow_next_0]; exact narrow_canonical 1 (by omega)
  · revert af; decide +kernel

/-- Kraken: one step of `neg ax` from rax = 0x1_0000_0005. -/
theorem negAx_first_step :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 0x10000FFFB#64 ∧ s.pc = Host.addrOf 6)
      startNegAx := by
  refine .step _ (fun s => s.data.regs.get64 .rax = 0x10000FFFB#64 ∧ s.pc = Host.addrOf 6) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect narrow_prog_5 rfl, uop_instrEffect]
  refine ⟨⟨?_, narrow_next_5⟩, ?_, ?_⟩
  · decide +kernel
  · show Canonical (Host.addrOf 5 + _).toBitVec
    rw [narrow_next_5]; exact narrow_canonical 6 (by omega)
  · decide +kernel

end

/-- `headline_ext` on `narrowHost` from `startAddAh`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 0x0602 at directive 1. -/
theorem headline_ext_addAh_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowHost
    ∃ σ, R Enc.enc (fun _ => {}) startAddAh σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x0602#64 ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowHost
  obtain ⟨σ, hR⟩ := narrow_start_R hne { rax := 0x0102, rbx := 5 } 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startAddAh σ _ narrowHost_progIn narrow_encodable hR
      addAh_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startAddAh σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

/-- `headline_ext` on `narrowHost` from `startNegAx`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 0x1_0000_FFFB at directive 6. -/
theorem headline_ext_negAx_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := narrowHost
    ∃ σ, R Enc.enc (fun _ => {}) startNegAx σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 0x10000FFFB#64 ∧
        s'.pc = Host.addrOf 6 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := narrowHost
  obtain ⟨σ, hR⟩ := narrow_start_R hne { rax := 0x100000005 } 5 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startNegAx σ _ narrowHost_progIn narrow_encodable hR
      negAx_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startNegAx σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
