import Compose.Callees

/-!
# Non-vacuity: concrete start states meet every hypothesis of the composed callee theorems

At `verifyHost` (the leanVM-built ELF layout), the start states `startMemcpy` and `startMemset` of
`Programs3a20/Start.lean` (a 32 KiB stack with the return address `0x2014b0` at rsp, the GOT
words, an 8 KiB zero argument buffer, the ELF's `.rodata`) satisfy, jointly, every hypothesis of
`memcpy_refines` and `memset_refines`: leanVM's precondition (`MemcpyPre`: copy 64 bytes from
`buf2` to `buf`; `MemsetPre`: set 64 bytes at `buf`), the lift's margin and canonical return
address, and `R` for some model state (for every choice source with an inhabited state type). So
the composed theorems' conclusions are reached from these configurations (`memcpy_reached`,
`memset_reached`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement KrakenRefinement.Lift KrakenRefinement.Programs3a20

namespace KrakenCompose

/-! ## Memory facts about `startMem` -/

theorem isSome_of_mem {d : DataMem} {a : BitVec 64} (h : a ∈ d) : (d.get? a).isSome := by
  rw [Std.ExtHashMap.get?_eq_getElem?]
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.mp h

theorem startMem_stack {a : BitVec 64} (h₁ : 0x7FFF_0000_0000 ≤ a.toNat)
    (h₂ : a.toNat < 0x7FFF_0000_8000) : a ∈ startMem := by
  simp only [startMem, Std.ExtHashMap.mem_union_iff]
  exact Or.inl <| Or.inl <| Or.inl <| Programs.mem_At_of_range
    (by rw [stackBytes_length]; decide) (by rw [stackBase_toNat]; omega)
    (by rw [stackBytes_length, stackBase_toNat]; omega)

/-- `n` bytes from `a` inside the stack region are mapped. -/
theorem mapped_stack {a : BitVec 64} {n : Nat} (h₁ : 0x7FFF_0000_0000 ≤ a.toNat)
    (h₂ : a.toNat + n ≤ 0x7FFF_0000_8000) : NativeRustcX64.Mapped startMem a n := fun i hi =>
  isSome_of_mem (startMem_stack (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `n` bytes from `a` inside the argument buffer are mapped. -/
theorem mapped_buf {a : BitVec 64} {n : Nat} (h₁ : 0x1000_0000 ≤ a.toNat)
    (h₂ : a.toNat + n ≤ 0x1000_2000) : NativeRustcX64.Mapped startMem a n := fun i hi =>
  isSome_of_mem (startMem_buf (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The return address at the start rsp is `0x2014b0`, canonical. -/
theorem start_retOf (m : MachineData) (hm : m.dmem = startMem) (hsp : m.regs.rsp = startRsp) :
    NativeRustcX64.retOf m = 0x2014b0 := by
  have h : Mem.loadInt m.dmem (NativeRustcX64.rspOf m) 8 = some ((0x2014b0#64).toNat : Int) := by
    rw [hm, show NativeRustcX64.rspOf m = startRsp.toBitVec by
      simp [NativeRustcX64.rspOf, Reg64s.get64, hsp]]
    exact startMem_ret_load
  rw [NativeRustcX64.retOf_of_loadInt h]
  rfl

theorem start_retOf_canonical (m : MachineData) (hm : m.dmem = startMem)
    (hsp : m.regs.rsp = startRsp) : Canonical (NativeRustcX64.retOf m).toBitVec := by
  rw [start_retOf m hm hsp]
  decide

/-- leanVM's `StackOk m n` for a start state, for every `n` up to 28 KiB. -/
theorem start_stackOk (m : MachineData) (hm : m.dmem = startMem) (hsp : m.regs.rsp = startRsp)
    {n : Nat} (hn : n ≤ 0x7000) : NativeRustcX64.StackOk m n := by
  have hr : (NativeRustcX64.rspOf m).toNat = 0x7FFF_0000_7000 := by
    simp [NativeRustcX64.rspOf, Reg64s.get64, hsp, startRsp]
  refine ⟨by omega, by omega, ?_⟩
  rw [hm]
  apply mapped_stack <;>
  · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hr, BitVec.toNat_ofNat]; omega), hr,
      BitVec.toNat_ofNat]
    omega

/-! ## memcpy and memset -/

theorem noWrap {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) :
    NativeRustcX64.NoWrap a n := h

theorem startMemcpy_pre : NativeRustcX64.MemcpyPre startMemcpy.data := by
  refine ⟨start_stackOk _ rfl rfl (by decide), mapped_buf (by decide) (by decide),
    mapped_buf (by decide) (by decide), noWrap (by decide), noWrap (by decide), Or.inl (by decide),
    Or.inl (by decide)⟩

theorem startMemset_pre : NativeRustcX64.MemsetPre startMemset.data :=
  ⟨start_stackOk _ rfl rfl (by decide), mapped_buf (by decide) (by decide), noWrap (by decide),
    Or.inl (by decide)⟩

section
attribute [local instance] verifyHost

theorem memcpy_start_eq :
    (⟨startMemcpy.data, label NativeRustcX64.Common.Memcpy.entryLabel⟩ : MachineState) =
      startMemcpy := by
  have := congrArg List.head? entries_starts
  simp only [List.head?_cons, List.map_cons, starts, Option.some.injEq] at this
  rw [this]

theorem memset_start_eq :
    (⟨startMemset.data, label NativeRustcX64.Common.Memset.entryLabel⟩ : MachineState) =
      startMemset := by
  have := congrArg (·[1]?) entries_starts
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.map_cons, starts,
    Option.some.injEq] at this
  rw [this]

/-- Every hypothesis of `memcpy_refines` holds, jointly, at `startMemcpy` (copy 64 bytes from
`buf2` to `buf`), for some model state `σ`. -/
theorem memcpy_nonvacuous [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ (m : MachineData) (σ : XState), m = startMemcpy.data ∧
      (NativeRustcX64.reg m .rdx).toNat = 64 ∧
      NativeRustcX64.MemcpyPre m ∧ DomMargin m.dmem ∧
      Canonical (NativeRustcX64.retOf m).toBitVec ∧
      R Enc.enc (fun _ => {}) ⟨m, label NativeRustcX64.Common.Memcpy.entryLabel⟩ σ := by
  obtain ⟨σ, hR⟩ := start_R hne startMemcpy (by simp [starts])
  exact ⟨_, σ, rfl, rfl, startMemcpy_pre, startMem990_domMargin,
    start_retOf_canonical _ rfl rfl, memcpy_start_eq ▸ hR⟩

/-- Every hypothesis of `memset_refines` holds, jointly, at `startMemset` (set 64 bytes at `buf`
to 0), for some model state `σ`. -/
theorem memset_nonvacuous [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ (m : MachineData) (σ : XState), m = startMemset.data ∧
      (NativeRustcX64.reg m .rdx).toNat = 64 ∧
      NativeRustcX64.MemsetPre m ∧ DomMargin m.dmem ∧
      Canonical (NativeRustcX64.retOf m).toBitVec ∧
      R Enc.enc (fun _ => {}) ⟨m, label NativeRustcX64.Common.Memset.entryLabel⟩ σ := by
  obtain ⟨σ, hR⟩ := start_R hne startMemset (by simp [starts])
  exact ⟨_, σ, rfl, rfl, startMemset_pre, startMem990_domMargin,
    start_retOf_canonical _ rfl rfl, memset_start_eq ▸ hR⟩

/-- `memcpy_refines`'s conclusion, reached from `startMemcpy`: the model copies the 64 bytes. -/
theorem memcpy_reached [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startMemcpy σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧
        (s'.pc = 0x2014b0 ∧
          NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf startMemcpy.data + 8#64 ∧
          NativeRustcX64.MemcpyPost startMemcpy.data s'.data) ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨m, σ, rfl, -, hP, hm, hr, hR⟩ := memcpy_nonvacuous hne
  obtain ⟨n, σ', s', hrun, ⟨hpc, hsp, hQ⟩, hR', -, -⟩ := memcpy_refines hP hm hr hR
  refine ⟨σ, memcpy_start_eq ▸ hR, n, σ', s', hrun, ⟨?_, hsp, hQ⟩, hR'⟩
  rw [hpc, start_retOf _ rfl rfl]

/-- `memset_refines`'s conclusion, reached from `startMemset`. -/
theorem memset_reached [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startMemset σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧
        (s'.pc = 0x2014b0 ∧
          NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf startMemset.data + 8#64 ∧
          NativeRustcX64.MemsetPost startMemset.data s'.data) ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨m, σ, rfl, -, hP, hm, hr, hR⟩ := memset_nonvacuous hne
  obtain ⟨n, σ', s', hrun, ⟨hpc, hsp, hQ⟩, hR', -, -⟩ := memset_refines hP hm hr hR
  refine ⟨σ, memset_start_eq ▸ hR, n, σ', s', hrun, ⟨?_, hsp, hQ⟩, hR'⟩
  rw [hpc, start_retOf _ rfl rfl]

end

end KrakenCompose
