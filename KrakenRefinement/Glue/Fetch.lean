import KrakenRefinement.Statement.Defs

/-!
# What one Kraken step fetches (program-level glue, Kraken side)

`Executable.step e s` interprets `e.directivesAtAddress s.pc`, the first maximal run of
directives whose start address is `s.pc`. Under `Host` this file shows:

* every directive of size `0` in `Host.exe` is inert (`Directive.interp … = next s`);
* if no directive of positive size starts at `s.pc`, the step is the no-op `ret s.pc s.data`
  (`step_eq_ret_of_forall_size_eq_zero`);
* otherwise some index `k` with `Host.addrOf k = s.pc` holds a directive of positive size, and
  the step is exactly that directive's `Directive.interp` with the `next`/`jmp` continuations
  `Executable.step` builds (`step_eq_directive`).

It also restates, under `Host`, three facts Kraken's fork stated about `Host` and upstream states
about `Program.toExecutable` (`Host.exe_getElem?`, `Host.addrOf_succ`,
`Host.directivesAtAddress_addrOf`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)

/-! ## `Host` facts, restated from Kraken's `Program.toExecutable` lemmas -/

section HostFacts
variable [Host]

/-- Directive `i` of `Host.exe` is directive `i` of `Host.prog` with its layout size. -/
theorem Host.exe_getElem? (i : Nat) :
    Host.exe.program[i]? = Host.prog[i]?.map (fun d => {directive := d, size := Host.size i}) :=
  Kraken.Layout.apply_getElem? Host.prog i

/-- The layout size of an instruction directive. -/
theorem Host.size_instr {k : Nat} {i : Instr} (hk : Host.prog[k]? = some (.instr i : Directive)) :
    Host.size k = Host.layout.instrSize k := by
  simp only [Host.size, Kraken.Layout.size, hk]

/-- A label takes no bytes. -/
theorem Host.size_label {k : Nat} {l : Label} (hk : Host.prog[k]? = some (.label l : Directive)) :
    Host.size k = 0 := by
  simp only [Host.size, Kraken.Layout.size, hk]

/-- A byte array takes its length. -/
theorem Host.size_byteArray {k : Nat} {bs : ByteArray}
    (hk : Host.prog[k]? = some (.byteArray bs : Directive)) : Host.size k = bs.size := by
  simp only [Host.size, Kraken.Layout.size, hk]

/-- A data word takes its byte count. -/
theorem Host.size_word {k n : Nat} {e : ConstExpr}
    (hk : Host.prog[k]? = some (.word n e : Directive)) : Host.size k = n := by
  simp only [Host.size, Kraken.Layout.size, hk]

/-- Directive `k` of `Host.exe`, from directive `k` of the program. -/
theorem Host.exe_getElem?_of {k : Nat} {d : Directive} (hk : Host.prog[k]? = some d) :
    Host.exe.program[k]? = some {directive := d, size := Host.size k} := by
  rw [Host.exe_getElem?, hk]; rfl

/-- The address after directive `k` is its address plus its layout size. -/
theorem Host.addrOf_succ {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) :
    Host.addrOf (k + 1) = Host.addrOf k + .ofNat (Host.size k) :=
  Kraken.Executable.addrOf_succ _ (c := {directive := d, size := Host.size k})
    (by rw [Host.exe_getElem?, hd]; rfl)

/-- The directives at the address of a directive of positive size: a run of size-`0` directives,
then that directive. -/
theorem Host.directivesAtAddress_addrOf {k : Nat} {c : Kraken.Sized Directive}
    (hc : Host.exe.program[k]? = some c) (hz : 0 < c.size) :
    ∃ pre : List (Kraken.Sized Directive), Host.exe.directivesAtAddress (Host.addrOf k) = pre ++ [c] ∧
      ∀ c ∈ pre, c.size = 0 := by
  rw [Host.exe_getElem?] at hc
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact Kraken.Program.directivesAtAddress_addrOf Host.prog hd hz

/-- A directive of `Host.exe` at address `a` is a directive of the program. -/
theorem Host.mem_of_mem_directivesAtAddress {a : Int64} {c : Kraken.Sized Directive}
    (h : c ∈ Host.exe.directivesAtAddress a) : c ∈ Host.exe.program := by
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress Host.prog h
  rw [List.mem_iff_getElem?]
  exact ⟨i, by rw [Host.exe_getElem?, List.getElem?_eq_getElem i.isLt]; rfl⟩

end HostFacts

namespace KrakenRefinement.Glue

/-- Interpreting a prefix of size-`0` inert directives changes nothing. -/
theorem interp_append_of_inert [Labels] {pre : List (Kraken.Sized Directive)}
    (h : ∀ c ∈ pre, c.size = 0 ∧
      ∀ d p (next : MachineData → Effects) jmp, c.directive.interp d p next jmp = next d)
    (ds : List (Kraken.Sized Directive)) (d : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) :
    Directives.interp (pre ++ ds) d pc ret = Directives.interp ds d pc ret := by
  induction pre with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨hz, hinert⟩ := h c (List.mem_cons_self ..)
    obtain ⟨dir, sz⟩ := c
    simp only at hz
    subst hz
    rw [List.cons_append, Directives.interp, hinert]
    simp only [Int64.reduceOfNat, Int64.add_zero]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- An element of `e.directivesAtAddress a` is the directive at some index whose address is
`a`. -/
theorem exists_index_of_mem_directivesAtAddress {e : Executable} {a : Int64}
    {c : Kraken.Sized Directive} (hc : c ∈ e.directivesAtAddress a) :
    ∃ k, e.program[k]? = some c ∧ e.addrOf k = a := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  have hxa : x.addr = a := by simpa using List.all_eq_true.mp List.all_takeWhile x hx
  have hxw : x ∈ e.withAddresses :=
    (List.dropWhile_sublist _).subset ((List.takeWhile_sublist _).subset hx)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hxw
  rw [Kraken.Executable.getElem?_withAddresses_eq] at hk
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hk
  exact ⟨k, hc', hxa⟩

section Host
variable [Host]

/-- A size-`0` directive of `Host.exe` is inert: labels, empty byte arrays, `word 0`. -/
theorem inert_of_mem_exe {c : Kraken.Sized Directive} (hc : c ∈ Host.exe.program) (hz : c.size = 0)
    (d : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    c.directive.interp d p next jmp = next d := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  rw [Host.exe_getElem?] at hi
  obtain ⟨dir, hdir, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact inert_of_size_zero hdir hz d p next jmp

/-- If every directive starting at `s.pc` has size `0`, the step returns `s` unchanged. -/
theorem step_eq_ret_of_forall_size_eq_zero (s : MachineState) (ret : MachineState → Effects)
    (h : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0) :
    Host.exe.step s ret (Host.exe.labels Host.gotSlot) = ret s :=
  (List.append_nil _ ▸ interp_append_of_inert (pre := Host.exe.directivesAtAddress s.pc)
    (fun c hc => ⟨h c hc,
      inert_of_mem_exe (Host.mem_of_mem_directivesAtAddress hc) (h c hc)⟩)
    [] s.data s.pc (fun pc d => ret ⟨d, pc⟩) :)

/-- The step at the address of directive `k`, when that directive has positive size, is that
directive's interpretation with `Executable.step`'s continuations: `next` goes to the address
right after directive `k`, `jmp` to the given target. -/
theorem step_eq_directive {k : Nat} {c : Kraken.Sized Directive}
    (hc : Host.exe.program[k]? = some c) (hpos : 0 < c.size) (s : MachineState)
    (hpc : s.pc = Host.addrOf k) (ret : MachineState → Effects) :
    Host.exe.step s ret (Host.exe.labels Host.gotSlot) =
      c.directive.interp s.data ⟨s.pc, s.pc + .ofNat c.size⟩
        (fun d => ret ⟨d, s.pc + .ofNat c.size⟩) (fun pc d => ret ⟨d, pc⟩) := by
  obtain ⟨pre, hpre, hz⟩ := Host.directivesAtAddress_addrOf hc hpos
  have hpre' : Host.exe.directivesAtAddress s.pc = pre ++ [c] := by rw [hpc]; exact hpre
  have hmem : ∀ c' ∈ pre, c' ∈ Host.exe.program := fun c' h' =>
    Host.mem_of_mem_directivesAtAddress (hpre ▸ List.mem_append_left _ h')
  show Directives.interp _ _ _ _ = _
  rw [hpre', interp_append_of_inert
    (fun c' h' => ⟨hz c' h', inert_of_mem_exe (hmem c' h') (hz c' h')⟩)]
  rfl

/-- At most one directive of positive size starts at each address (from
`Host.sizeBefore_eq_of_addrOf_eq`, i.e. the layout's `no_overflow`). -/
theorem eq_of_addrOf_eq {k k' : Nat} {c c' : Kraken.Sized Directive}
    (hc : Host.exe.program[k]? = some c) (hc' : Host.exe.program[k']? = some c')
    (hpos : 0 < c.size) (hpos' : 0 < c'.size) (h : Host.addrOf k = Host.addrOf k') : k = k' := by
  have hs := Host.sizeBefore_eq_of_addrOf_eq h
  have h1 := Host.exe.sizeBefore_succ hc
  have h2 := Host.exe.sizeBefore_succ hc'
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have := Host.exe.sizeBefore_mono (show k + 1 ≤ k' by omega)
    omega
  · exact heq
  · have := Host.exe.sizeBefore_mono (show k' + 1 ≤ k by omega)
    omega

end Host

end KrakenRefinement.Glue
