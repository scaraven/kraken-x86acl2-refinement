import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.Bt

/-!
# Stage E11 (`Bt`): non-vacuity of `headline_ext` through the new forms (§2.3 (4))

`btHost` lays out `btProg` at 0x401000 with the bytes the encoder emits under the default hint
(`btImage_check`, by kernel evaluation; the 30 bytes equal GNU `as` output):

```
0x401000  48 0f a3 c8        bt rax,rcx        0x40100b  49 0f ba e0 3f     bt r8,0x3f
0x401004  45 0f a3 d1        bt r9d,r10d       0x401010  0f ba e2 1f        bt edx,0x1f
0x401008  0f a3 da           bt edx,ebx        0x401014  48 0f ba e3 46     bt rbx,0x46
                                               0x401019  0f ba e6 00        bt esi,0x0
```

The 7 directives cover every form of the batch, so `btImage_check` also shows that the encoder
accepts every form.

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`btProg_progIn`), `Encodable`
(`bt_encodable`), `R` for the start state (`rTotal`), and a Kraken run whose step is not `False`:
`btRax_first_step`, from `startBtRax` (rax = 2, rcx = 65, CF clear, pc = directive 0), one step of
`bt rax, rcx` sets CF (bit 65 mod 64 = 1 of rax) and reaches directive 1, for every choice of
the undefined flags. `headline_ext_btRax_witness` applies `headline_ext` to it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Bt

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `btProg` under the default hint. -/
def btBytes : List (List Nat) :=
  [[0x48, 0x0F, 0xA3, 0xC8], [0x45, 0x0F, 0xA3, 0xD1], [0x0F, 0xA3, 0xDA],
   [0x49, 0x0F, 0xBA, 0xE0, 0x3F], [0x0F, 0xBA, 0xE2, 0x1F], [0x48, 0x0F, 0xBA, 0xE3, 0x46],
   [0x0F, 0xBA, 0xE6, 0x00]]

/-- `btProg` at 0x401000, no GOT. -/
def btImage : Image := ⟨0x401000, btProg, btBytes, []⟩

theorem bt_noWrap : btImage.NoWrap := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem btImage_check : btImage.check = true := by decide +kernel

/-- The `Host` of `btProg`. -/
@[instance_reducible] def btHost : Host := btImage.host bt_noWrap

section
attribute [local instance] btHost

theorem bt_encodable : Encodable Enc.enc (fun _ => {}) :=
  btImage.encodable bt_noWrap btImage_check

theorem btHost_progIn : ProgIn S_ext Host.prog := btProg_progIn

private theorem bt_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64
      (.bt (.low .rax .W64) (.reg (.low .rcx .W64)))) : Directive) := rfl

private theorem bt_next_0 :
    Host.addrOf 0 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 0) = Host.addrOf 1 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem bt_canonical (k : Nat) (hk : k ≤ 1) :
    Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ => decide +kernel
  | _ + 2, h => exact absurd h (by omega)

/-- Kraken's start state for the `bt rax, rcx` run: rax = 2, rcx = 65, CF clear, at
directive 0. -/
def startBtRax : MachineState := ⟨{ regs := { rax := 2, rcx := 65 } }, Host.addrOf 0⟩

/-- `R` holds for the start state. -/
theorem bt_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startBtRax σ :=
  rTotal Enc.enc (fun _ => {}) _ hne bt_encodable
    (btImage.codeConsistent bt_noWrap _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (bt_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Kraken: one step of `bt rax, rcx` from rax = 2, rcx = 65 sets CF. -/
theorem btRax_first_step :
    Eventually step1C (fun s => s.data.status.cf = true ∧ s.pc = Host.addrOf 1) startBtRax := by
  refine .step _ (fun s => s.data.status.cf = true ∧ s.pc = Host.addrOf 1) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect bt_prog_0 rfl, btRR64_instrEffect]
  intro st
  refine ⟨⟨rfl, bt_next_0⟩, ?_, ?_⟩
  · show Canonical (Host.addrOf 0 + _).toBitVec
    rw [bt_next_0]; exact bt_canonical 1 (by omega)
  · exact (by decide +kernel : Canonical (rspOf startBtRax.data))

end

/-- `headline_ext` on `btHost` from `startBtRax`: a model run of at least one step to a
state `R`-related to a Kraken state with CF set at directive 1. -/
theorem headline_ext_btRax_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := btHost
    ∃ σ, R Enc.enc (fun _ => {}) startBtRax σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.status.cf = true ∧
        s'.pc = Host.addrOf 1 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := btHost
  obtain ⟨σ, hR⟩ := bt_start_R hne
  obtain ⟨n, σ', s', hrun, ⟨hcf, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startBtRax σ _ btHost_progIn bt_encodable hR
      btRax_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hcf, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startBtRax σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hcf (by decide +kernel)

end KrakenRefinement.Ext
