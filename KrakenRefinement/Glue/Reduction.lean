import KrakenRefinement.Glue.Fetch
import KrakenRefinement.Statement.Main

/-!
# `StepSimFor` from a per-instruction obligation (DESIGN §2.2)

`InstrSimFor E S` is the obligation for one instruction `i ∈ S` sitting at one directive index `k`
of the program, with Kraken's pc at `Host.addrOf k`: Kraken's effect for that instruction
(`instrEffect k i`, built exactly as `Executable.step` builds it) is matched by model steps.

`stepSim_of_instrSim : InstrSimFor E S → StepSimFor E S` discharges everything about the program:
pcs where no directive of positive size starts (no-op step, `n = 0`), size-`0` directives in front
of the instruction (inert), and non-empty data directives (`unimplemented`, so `step1` is `False`).

`InstrSimProgFor` is the same obligation with `ProgIn S Host.prog` in place of `S i ∧ ¬ PopToRsp i`.
It is equivalent to `StepSimFor` (`stepSim_iff_instrSimProg`), so the decomposition loses nothing;
`InstrSimFor` implies it and, unlike `StepSimFor`, is closed under unions of instruction sets
(`instrSim_or`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement

section Kraken
variable [Host]

/-- Kraken's effect for instruction `i` at directive `k`, from data `d`: what `Executable.step`
computes at pc `Host.addrOf k`. `next` falls through to the address after the instruction; `jmp`
goes to its target. -/
def instrEffect (k : Nat) (i : Instr) (d : MachineData) : Effects :=
  i.interp d ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
    (fun pc d' => .done ⟨d', pc⟩)

/-- At a pc where a directive `c` of positive size starts, `step1` is that directive's
interpretation. -/
theorem step1_eq_directive {k : Nat} {c : Kraken.Sized Directive}
    (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) {s : MachineState}
    (hpc : s.pc = Host.addrOf k) (P : MachineState → Prop) :
    step1 Host.exe Host.gotSlot s P =
      (c.directive.interp s.data ⟨s.pc, s.pc + .ofNat c.size⟩
        (fun d => .done ⟨d, s.pc + .ofNat c.size⟩) (fun pc d => .done ⟨d, pc⟩)).All P := by
  rw [step1, Glue.step_eq_directive hc hpos s hpc]

/-- The key unfolding: at the address of instruction directive `k`, `step1` is `instrEffect`. -/
theorem step1_eq_instrEffect {k : Nat} {i : Instr}
    (hk : Host.prog[k]? = some (.instr i : Directive)) {s : MachineState}
    (hpc : s.pc = Host.addrOf k) (P : MachineState → Prop) :
    step1 Host.exe Host.gotSlot s P = (instrEffect k i s.data).All P := by
  have hc : Host.exe.program[k]? =
      some ⟨.instr i, Host.layout.instrSize k⟩ := by
    rw [Host.exe_getElem?_of hk, Host.size_instr hk]
  rw [step1_eq_directive hc (Host.layout.instrSize_pos k) hpc, hpc]
  rfl

/-- Where no directive of positive size starts, `step1` is the no-op step. -/
theorem step1_eq_of_forall_size_eq_zero {s : MachineState}
    (h : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0) (P : MachineState → Prop) :
    step1 Host.exe Host.gotSlot s P = P s := by
  rw [step1, Glue.step_eq_ret_of_forall_size_eq_zero s _ h]
  rfl

end Kraken

/-! ## The obligations -/

/-- The per-instruction obligation for instruction set `S`: one instruction `i ∈ S` at directive
`k`, Kraken's pc at its address, `R`-related states, and Kraken's effect for `i` (with `CanonSucc`
in the postcondition, as in `step1C`) give `n` model steps re-establishing `R`, `Frame` and
`SameDom`. `n` is free (`.nopalign` padding, `rep`). -/
def InstrSimFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (k : Nat) (i : Instr) (s : MachineState)
    (σ : XState) (Q : MachineState → Prop),
    Host.prog[k]? = some (.instr i : Directive) → S i → ¬ PopToRsp i →
    s.pc = Host.addrOf k → Encodable E hints → R E hints s σ →
    (instrEffect k i s.data).All (fun s' => Q s' ∧ CanonSucc s') →
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-- `InstrSimFor` with the whole-program hypothesis `ProgIn S Host.prog`; equivalent to
`StepSimFor E S`. -/
def InstrSimProgFor (E : Encoder) (S : Instr → Prop) : Prop :=
  ∀ [Host] [SailChoice] (hints : Nat → E.Hint) (k : Nat) (i : Instr) (s : MachineState)
    (σ : XState) (Q : MachineState → Prop),
    Host.prog[k]? = some (.instr i : Directive) → ProgIn S Host.prog →
    s.pc = Host.addrOf k → Encodable E hints → R E hints s σ →
    (instrEffect k i s.data).All (fun s' => Q s' ∧ CanonSucc s') →
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s'

/-! ## The reduction -/

/-- The local obligation implies the `ProgIn` variant (`ProgIn` gives `S i ∧ ¬ PopToRsp i`). -/
theorem instrSimProg_of_instrSim {E : Encoder} {S : Instr → Prop} (h : InstrSimFor E S) :
    InstrSimProgFor E S := fun hints k i s σ Q hk hp hpc he hR hstep =>
  h hints k i s σ Q hk (hp k i hk).1 (hp k i hk).2 hpc he hR hstep

/-- The program-level glue: the per-instruction obligation (with `ProgIn`) gives `StepSimFor`. -/
theorem stepSim_of_instrSimProg {E : Encoder} {S : Instr → Prop} (h : InstrSimProgFor E S) :
    StepSimFor E S := by
  intro _ _ hints s σ Q hp he hR hstep
  rw [step1C] at hstep
  by_cases hz : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0
  · -- no directive of positive size starts at `s.pc`: Kraken's step is a no-op
    rw [step1_eq_of_forall_size_eq_zero hz] at hstep
    exact ⟨0, σ, s, rfl, hstep.1, hR, frame_refl hR.flags, fun _ => Iff.rfl⟩
  · obtain ⟨c, hc, hpos⟩ : ∃ c ∈ Host.exe.directivesAtAddress s.pc, c.size ≠ 0 := by
      simpa using hz
    obtain ⟨k, hck, hpc⟩ := Glue.exists_index_of_mem_directivesAtAddress hc
    obtain ⟨dir, hdir, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? k ▸ hck)
    cases dir with
    | instr i =>
      rw [step1_eq_instrEffect hdir hpc.symm] at hstep
      exact h hints k i s σ Q hdir hp hpc.symm he hR hstep
    | label l => exact absurd (Host.size_label hdir) hpos
    | byteArray bs =>
      rw [step1_eq_directive hck (Nat.pos_of_ne_zero hpos) hpc.symm] at hstep
      have hne : bs.isEmpty = false := by
        simpa [ByteArray.isEmpty, Host.size_byteArray hdir] using hpos
      simp only [Directive.interp, hne, Bool.false_eq_true, ↓reduceIte, Effects.All] at hstep
    | word n e =>
      have hn : n ≠ 0 := Host.size_word hdir ▸ hpos
      rw [step1_eq_directive hck (Nat.pos_of_ne_zero hpos) hpc.symm] at hstep
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [Directive.interp, Nat.succ_eq_add_one, Effects.All] at hstep

/-- **The reduction**: the per-instruction obligation gives `StepSimFor`. -/
theorem stepSim_of_instrSim {E : Encoder} {S : Instr → Prop} (h : InstrSimFor E S) :
    StepSimFor E S :=
  stepSim_of_instrSimProg (instrSimProg_of_instrSim h)

/-- The converse: `StepSimFor` restricted to one instruction directive is the obligation. -/
theorem instrSimProg_of_stepSim {E : Encoder} {S : Instr → Prop} (h : StepSimFor E S) :
    InstrSimProgFor E S := by
  intro _ _ hints k i s σ Q hk hp hpc he hR hstep
  refine h hints s σ Q hp he hR ?_
  rw [step1C, step1_eq_instrEffect hk hpc]
  exact hstep

/-- The decomposition loses nothing. -/
theorem stepSim_iff_instrSimProg (E : Encoder) (S : Instr → Prop) :
    StepSimFor E S ↔ InstrSimProgFor E S :=
  ⟨instrSimProg_of_stepSim, stepSim_of_instrSimProg⟩

/-! ## Combining per-form results -/

/-- The obligation is antitone in the instruction set: proving it for `S` proves it for `T ⊆ S`. -/
theorem instrSim_mono {E : Encoder} {S T : Instr → Prop} (hTS : ∀ i, T i → S i)
    (h : InstrSimFor E S) : InstrSimFor E T :=
  fun hints k i s σ Q hk hT hpop hpc he hR hstep =>
    h hints k i s σ Q hk (hTS i hT) hpop hpc he hR hstep

/-- Per-form results combine: obligations for `S` and `T` give the obligation for `S ∪ T`. -/
theorem instrSim_or {E : Encoder} {S T : Instr → Prop} (hS : InstrSimFor E S)
    (hT : InstrSimFor E T) : InstrSimFor E (fun i => S i ∨ T i) :=
  fun hints k i s σ Q hk hST hpop hpc he hR hstep => hST.elim
    (fun h => hS hints k i s σ Q hk h hpop hpc he hR hstep)
    (fun h => hT hints k i s σ Q hk h hpop hpc he hR hstep)

/-! ## Non-vacuity anchor: programs without instructions -/

/-- The obligation holds trivially for the empty instruction set. -/
theorem instrSim_empty (E : Encoder) : InstrSimFor E (fun _ => False) :=
  fun _ _ _ _ _ _ _ hS => hS.elim

/-- `StepSimFor` holds for programs with no instructions (labels and data only): the no-op and
data-directive cases of the glue, with nothing assumed. -/
theorem stepSim_empty (E : Encoder) : StepSimFor E (fun _ => False) :=
  stepSim_of_instrSim (instrSim_empty E)

end KrakenRefinement
