import KrakenRefinement.Statement.Defs

/-!
# `UserMode64` is satisfiable: the literal user register file (DESIGN §3.3, review r2-F F-1)

The register file is built from `userInitVal` by a fold of `insert` over the list of all 40
registers, and its lookups are given in closed form by `get?_userInitRegs`, proved once by
induction. No hash is evaluated by the kernel. `userMode64_userState` then shows `UserMode64`
for every choice source with an inhabited state type.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement

/-- All registers of the model. -/
def allRegisters : List Register :=
  [.haltAddrReg, .ssr_hidden_attrs, .ssr_hidden_limits, .ssr_hidden_bases, .ssr_visibles, .strs,
   .zmms, .seg_hidden_limits, .seg_hidden_bases, .seg_hidden_attrs, .r15, .r14, .r13, .r12, .r11,
   .r10, .r9, .r8, .rbp, .rsp, .rdi, .rsi, .rdx, .rcx, .rbx, .rax, .msrs, .seg_visibles, .rflags,
   .ctrs, .fault_reg, .ms_reg, .log_register_writes, .handle_exceptions, .enable_peripherals,
   .inhibit_interrupts_one_instruction, .implicit_supervisor_access, .marking_view, .app_view,
   .rip]

theorem mem_allRegisters (r : Register) : r ∈ allRegisters := by
  cases r <;> simp [allRegisters]

/-- The register file holding `f r` in every register of `l`. -/
def regsOf (f : (r : Register) → RegisterType r) (l : List Register) :
    Std.ExtDHashMap Register RegisterType :=
  l.foldr (fun r m => m.insert r (f r)) ∅

theorem get?_regsOf (f : (r : Register) → RegisterType r) :
    ∀ (l : List Register) (r : Register), r ∈ l → (regsOf f l).get? r = some (f r)
  | q :: l, r, h => by
    rw [regsOf, List.foldr_cons, Std.ExtDHashMap.get?_insert]
    by_cases hq : q = r
    · subst hq; simp
    · have : r ∈ l := by simpa [Ne.symm hq] using h
      simpa [hq, regsOf] using get?_regsOf f l r this

/-- The literal user-mode register file. -/
def userInitRegs : Std.ExtDHashMap Register RegisterType := regsOf userInitVal allRegisters

theorem get?_userInitRegs (r : Register) : userInitRegs.get? r = some (userInitVal r) :=
  get?_regsOf userInitVal allRegisters r (mem_allRegisters r)

/-- A user-mode model state: the literal register file, no memory. -/
def userState [SailChoice] (c : SailChoice.src.α) : XState :=
  { regs := userInitRegs, choiceState := c, mem := ∅, tags := (), cycleCount := 0,
    sailOutput := #[] }

/-- Non-vacuity of `UserMode64`. -/
theorem userMode64_userState [SailChoice] (c : SailChoice.src.α) : UserMode64 (userState c) :=
  ⟨fun r _ => get?_userInitRegs r,
   ⟨_, get?_userInitRegs .msrs, by decide⟩,
   ⟨_, get?_userInitRegs .seg_hidden_bases, by decide, by decide, by decide, by decide⟩,
   ⟨_, get?_userInitRegs .rflags, by decide, by decide, by decide⟩⟩

/-- The CS attribute word is 0x2FA: R, code, S, DPL 3, P, L. -/
theorem csAttr_eq : csAttr = 0x2FA := by decide

end KrakenRefinement
