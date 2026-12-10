import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.T4Shxd16

/-!
# Stage T4 (round 3, `S_t4Shxd16`): non-vacuity of `headline_ext` through every cell

`t4Shxd16Host` lays out `t4Shxd16Prog` (`Ext/T4Shxd16.lean`) at 0x401000 with the bytes the
encoder emits under the default hint (`t4Shxd16Image_check`, by kernel evaluation; GNU
`as --64` emits the same 19 bytes for these four lines):

```
0x401000  66 0f a4 c8 04     shld ax, cx, 4
0x401005  66 0f a5 f2        shld dx, si, cl
0x401009  66 0f ad d3        shrd bx, dx, cl
0x40100d  66 45 0f ac d1 14  shrd r9w, r10w, 20
```

Every premise of `headline_ext` holds on it: `ProgIn S_ext` (`t4Shxd16Prog_progIn`),
`Encodable`, `R` for the start state (`rTotal`, no data memory), and a Kraken run through all
four directives whose steps are not `False`: `t4Shxd16_run` goes from `startT4Shxd16` (`cl` =
0x21, masked to 1) through each cell, for every choice of the flags the instructions leave
undefined, and, at the last directive (masked count 20, above 16), for every status and every
low word of r9 (Kraken's `undefined` result). It ends at directive 4 with the registers
`t4xRegs 3` except r9's low word. The values were computed independently (Python,
`test/hw/t4/wit2/w.py`) from the x86 definitions. `headline_ext_t4Shxd16_witness` applies
`headline_ext`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.T4
  KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Rot816

namespace KrakenRefinement.Ext

/-- The bytes of each directive of `t4Shxd16Prog` under the default hint. -/
def t4Shxd16Bytes : List (List Nat) :=
  [[0x66, 0x0F, 0xA4, 0xC8, 0x04], [0x66, 0x0F, 0xA5, 0xF2], [0x66, 0x0F, 0xAD, 0xD3],
   [0x66, 0x45, 0x0F, 0xAC, 0xD1, 0x14]]

/-- `t4Shxd16Prog` at 0x401000, no GOT. -/
def t4Shxd16Image : Image := ⟨0x401000, t4Shxd16Prog, t4Shxd16Bytes, []⟩

theorem t4Shxd16_wf : t4Shxd16Image.WF := by decide +kernel

/-- Every instruction encodes, at its address, to exactly its bytes above. -/
theorem t4Shxd16Image_check : t4Shxd16Image.check = true := by decide +kernel

/-- The `Host` of `t4Shxd16Prog`. -/
@[instance_reducible] def t4Shxd16Host : Host := t4Shxd16Image.host t4Shxd16_wf

/-- The general registers before directive `k` of the run (`k ≤ 3`). -/
def t4xRegs : Nat → Reg64s
  | 0 => { rax := 0x11111111111181F3, rcx := 0xCCCCCCCCCCCC0021, rdx := 0xDDDDDDDDDDDDA5C3,
           rbx := 0xBBBBBBBBBBBB7001, rsi := 0x123456789ABC4DE7, r9 := 0x9999999999993C5A,
           r10 := 0xAAAAAAAAAAAA0F0F }
  | 1 => { rax := 0x1111111111111F30, rcx := 0xCCCCCCCCCCCC0021, rdx := 0xDDDDDDDDDDDDA5C3,
           rbx := 0xBBBBBBBBBBBB7001, rsi := 0x123456789ABC4DE7, r9 := 0x9999999999993C5A,
           r10 := 0xAAAAAAAAAAAA0F0F }
  | 2 => { rax := 0x1111111111111F30, rcx := 0xCCCCCCCCCCCC0021, rdx := 0xDDDDDDDDDDDD4B86,
           rbx := 0xBBBBBBBBBBBB7001, rsi := 0x123456789ABC4DE7, r9 := 0x9999999999993C5A,
           r10 := 0xAAAAAAAAAAAA0F0F }
  | _ => { rax := 0x1111111111111F30, rcx := 0xCCCCCCCCCCCC0021, rdx := 0xDDDDDDDDDDDD4B86,
           rbx := 0xBBBBBBBBBBBB3800, rsi := 0x123456789ABC4DE7, r9 := 0x9999999999993C5A,
           r10 := 0xAAAAAAAAAAAA0F0F }

section
attribute [local instance] t4Shxd16Host

/-- Kraken's start state, at directive 0. -/
def startT4Shxd16 : MachineState := ⟨{ regs := t4xRegs 0 }, Host.addrOf 0⟩

theorem t4Shxd16_encodable : Encodable Enc.enc (fun _ => {}) :=
  t4Shxd16Image.encodable t4Shxd16_wf t4Shxd16Image_check

theorem t4Shxd16Host_progIn : ProgIn S_ext Host.prog := t4Shxd16Prog_progIn

private theorem t4x_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W16 (.shld (.reg (.low .rax .W16))
      (.low .rcx .W16) (.imm8 (.int64 4)))) : Directive) := rfl

private theorem t4x_prog_1 :
    Host.prog[1]? = some (.instr (.regular .W64 .W16 (.shld (.reg (.low .rdx .W16))
      (.low .rsi .W16) .cl)) : Directive) := rfl

private theorem t4x_prog_2 :
    Host.prog[2]? = some (.instr (.regular .W64 .W16 (.shrd (.reg (.low .rbx .W16))
      (.low .rdx .W16) .cl)) : Directive) := rfl

private theorem t4x_prog_3 :
    Host.prog[3]? = some (.instr (.regular .W64 .W16 (.shrd (.reg (.low .r9 .W16))
      (.low .r10 .W16) (.imm8 (.int64 20)))) : Directive) := rfl

private theorem t4x_next (k : Nat) (hk : k ≤ 3) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

private theorem t4x_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  revert k
  decide +kernel

/-- `R` holds for `startT4Shxd16`. -/
theorem startT4Shxd16_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startT4Shxd16 σ :=
  rTotal Enc.enc (fun _ => {}) _ hne t4Shxd16_encodable
    (t4Shxd16Image.codeConsistent t4Shxd16_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (t4x_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- Before directive `k` (`k ≤ 3`): the registers `t4xRegs k`. -/
def t4xAt (k : Nat) (s : MachineState) : Prop := s.data.regs = t4xRegs k ∧ s.pc = Host.addrOf k

/-- After the last directive: `t4xRegs 3` with any low word of r9. -/
def t4xEnd (s : MachineState) : Prop :=
  (∃ w : BitVec 16, s.data.regs =
    (t4xRegs 3).set64 .r9 (((t4xRegs 3).get64 .r9).replaceLow w)) ∧ s.pc = Host.addrOf 4

/-- The post of directive `k` (`k ≤ 2`). -/
private theorem t4x_post {k : Nat} (hk : k ≤ 2) {d : MachineData} {pc : Int64}
    (hpc : pc = Host.addrOf k + Int64.ofNat (Host.layout.instrSize k))
    (hr : d.regs = t4xRegs (k + 1)) (hrsp : Canonical ((t4xRegs (k + 1)).get64 .rsp)) :
    t4xAt (k + 1) ⟨d, pc⟩ ∧ CanonSucc ⟨d, pc⟩ := by
  subst hpc
  refine ⟨⟨hr, t4x_next k (by omega)⟩, ?_, ?_⟩
  · dsimp only
    rw [t4x_next k (by omega)]
    exact t4x_canonical (k + 1) (by omega)
  · change Canonical (d.regs.get64 .rsp)
    rw [hr]; exact hrsp

/-- Directive 0, `shld ax, cx, 4`. -/
theorem t4x_step_0 : ∀ s, t4xAt 0 s → step1C s (t4xAt 1) := by
  intro s ⟨hr, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect t4x_prog_0 hp]
  refine (shxd16_eff_mid 0 .W64 true .rax .rcx (.imm8 (.int64 (4 : Int64))) s.data _ (n := 4)
    (by simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!]; decide)
    (by decide) (by decide)).2 ?_
  intro _ _
  exact t4x_post (k := 0) (by omega) rfl (by rw [hr]; dsimp only; decide +kernel) (by decide +kernel)

/-- Directive 1, `shld dx, si, cl` (`cl` = 0x21, masked to 1). -/
theorem t4x_step_1 : ∀ s, t4xAt 1 s → step1C s (t4xAt 2) := by
  intro s ⟨hr, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect t4x_prog_1 hp]
  refine (shxd16_eff_one 1 .W64 true .rdx .rsi .cl s.data _ (n := 1)
    (by simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, hr]; decide +kernel)
    rfl).2 ?_
  intro _
  exact t4x_post (k := 1) (by omega) rfl (by rw [hr]; dsimp only; decide +kernel) (by decide +kernel)

/-- Directive 2, `shrd bx, dx, cl` (`cl` = 0x21, masked to 1). -/
theorem t4x_step_2 : ∀ s, t4xAt 2 s → step1C s (t4xAt 3) := by
  intro s ⟨hr, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect t4x_prog_2 hp]
  refine (shxd16_eff_one 2 .W64 false .rbx .rdx .cl s.data _ (n := 1)
    (by simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, hr]; decide +kernel)
    rfl).2 ?_
  intro _
  exact t4x_post (k := 2) (by omega) rfl (by rw [hr]; dsimp only; decide +kernel) (by decide +kernel)

/-- Directive 3, `shrd r9w, r10w, 20`: the masked count is 20, so Kraken's status and r9's low
word are `undefined` (every value). -/
theorem t4x_step_3 : ∀ s, t4xAt 3 s → step1C s t4xEnd := by
  intro s ⟨hr, hp⟩
  unfold step1C
  rw [step1_eq_instrEffect t4x_prog_3 hp]
  refine (shxd16_eff_big 3 .W64 false .r9 .r10 (.imm8 (.int64 (20 : Int64))) s.data _ (n := 20)
    (by simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!]; decide)
    (by decide)).2 ?_
  intro _ w
  refine ⟨⟨⟨w, by simp only [hr]⟩, t4x_next 3 (by omega)⟩, ?_, ?_⟩
  · dsimp only
    rw [t4x_next 3 (by omega)]
    exact t4x_canonical 4 (by omega)
  · change Canonical ((s.data.regs.set64 .r9 _).get64 .rsp)
    rw [hr]; decide +kernel +revert

/-- Kraken: from `startT4Shxd16`, the four directives reach `t4xEnd`. -/
theorem t4Shxd16_run : Eventually step1C t4xEnd startT4Shxd16 :=
  .step _ _ (t4x_step_0 _ ⟨rfl, rfl⟩) fun s h =>
  .step _ _ (t4x_step_1 s h) fun s h =>
  .step _ _ (t4x_step_2 s h) fun s h =>
  .step _ _ (t4x_step_3 s h) fun _ h =>
  .done _ h

end

/-- `headline_ext` on `t4Shxd16Host` from `startT4Shxd16`: a model run of at least one step to a
state `R`-related to a Kraken state at directive 4 with the registers `t4xRegs 3` except r9's low
word. -/
theorem headline_ext_t4Shxd16_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := t4Shxd16Host
    ∃ σ, R Enc.enc (fun _ => {}) startT4Shxd16 σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧
        (∃ w : BitVec 16, s'.data.regs =
          (t4xRegs 3).set64 .r9 (((t4xRegs 3).get64 .r9).replaceLow w)) ∧
        s'.pc = Host.addrOf 4 ∧ R Enc.enc (fun _ => {}) s' σ' := by
  letI := t4Shxd16Host
  obtain ⟨σ, hR⟩ := startT4Shxd16_R hne
  obtain ⟨n, σ', s', hrun, ⟨hr, hpc⟩, hR', -, hd⟩ :=
    headline_ext (hints := fun _ => {}) startT4Shxd16 σ _ t4Shxd16Host_progIn t4Shxd16_encodable
      hR t4Shxd16_run
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hr, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.enc (fun _ => {}) s' startT4Shxd16 σ hR' hR fun a => (hd a).symm
  subst this
  obtain ⟨w, hw⟩ := hr
  have h : (t4xRegs 0).get64 .rax = (t4xRegs 3).get64 .rax := by
    have := congrArg (fun m : Reg64s => m.get64 .rax) hw
    rw [get64_set64_ne _ _ (by decide : Reg64.r9 ≠ Reg64.rax)] at this
    exact this
  exact absurd h (by decide +kernel)

end KrakenRefinement.Ext
