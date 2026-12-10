import KrakenRefinement.Manual.Sim.Common
import KrakenRefinement.Model.Lib.Vex

/-!
# Stage U2: the model has no semantics for any EVEX instruction

`evex_0f_execute`, `evex_0f38_execute` and `evex_0f3a_execute` end, in every branch, in
`x86_model_error "Opcode Unimplemented in x86isa!"` or in a fault (`AlwaysErr`): x86isa
implements no EVEX instruction (`ext_evex_*_execute`, the model's extension hooks, are `false`).
Hence `evex_decode_and_execute` fails in every state and for every argument.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Manual

variable [SailChoice]

/-- `m` fails in every state. -/
def AlwaysErr {α : Type} (m : SailM α) : Prop :=
  ∀ σ : XState, ∃ e σ', m.run σ = .error e σ'

theorem AlwaysErr.bind_right {α β : Type} (m : SailM α) {f : α → SailM β}
    (h : ∀ a, AlwaysErr (f a)) : AlwaysErr (m >>= f) := fun σ => by
  rw [run_bind]
  cases hm : m.run σ with
  | ok a s => exact h a s
  | error e s => exact ⟨_, _, rfl⟩

theorem AlwaysErr.bind_left {α β : Type} {m : SailM α} (h : AlwaysErr m) (f : α → SailM β) :
    AlwaysErr (m >>= f) := fun σ => by
  obtain ⟨e, s, hm⟩ := h σ
  rw [run_bind, hm]
  exact ⟨_, _, rfl⟩

theorem AlwaysErr.ite {α : Type} {c : Prop} [Decidable c] {t e : SailM α} (ht : AlwaysErr t)
    (he : AlwaysErr e) : AlwaysErr (if c then t else e) := by
  split
  · exact ht
  · exact he

theorem AlwaysErr.fault {α : Type} (msg : String) : AlwaysErr (x86_fault msg : SailM α) :=
  fun _ => ⟨_, _, rfl⟩

theorem AlwaysErr.model_error {α : Type} (msg : String) :
    AlwaysErr (x86_model_error msg : SailM α) :=
  fun _ => ⟨_, _, rfl⟩

/-- Closes `AlwaysErr` of a dispatcher body whose every leaf is a fault or a model error. -/
macro "always_err" : tactic => `(tactic| repeat' first
    | with_reducible apply AlwaysErr.ite
    | (with_reducible apply AlwaysErr.bind_right; intro _)
    | with_reducible exact AlwaysErr.fault _
    | with_reducible exact AlwaysErr.model_error _)

set_option maxRecDepth 100000 in
theorem evex_0f_err (pm sr tr pf rex ep op modrm sib) :
    AlwaysErr (evex_0f_execute pm sr tr pf rex ep op modrm sib) := by
  unfold evex_0f_execute
  simp only [ext_evex_0f_execute, Bool.false_eq_true, ↓reduceIte]
  always_err

set_option maxRecDepth 100000 in
theorem evex_0f38_err (pm sr tr pf rex ep op modrm sib) :
    AlwaysErr (evex_0f38_execute pm sr tr pf rex ep op modrm sib) := by
  unfold evex_0f38_execute
  simp only [ext_evex_0f38_execute, Bool.false_eq_true, ↓reduceIte]
  always_err

set_option maxRecDepth 100000 in
theorem evex_0f3a_err (pm sr tr pf rex ep op modrm sib) :
    AlwaysErr (evex_0f3a_execute pm sr tr pf rex ep op modrm sib) := by
  unfold evex_0f3a_execute
  simp only [ext_evex_0f3a_execute, Bool.false_eq_true, ↓reduceIte]
  always_err

/-- The model's EVEX decoder fails in every state, for every argument. -/
theorem evex_decode_err (pm sr tr pf rex ep) :
    AlwaysErr (evex_decode_and_execute pm sr tr pf rex ep) := by
  unfold evex_decode_and_execute
  repeat' first
    | with_reducible apply AlwaysErr.ite
    | (with_reducible apply AlwaysErr.bind_right; intro _)
    | with_reducible exact AlwaysErr.fault _
    | with_reducible exact AlwaysErr.model_error _
    | with_reducible exact evex_0f_err _ _ _ _ _ _ _ _ _
    | with_reducible exact evex_0f38_err _ _ _ _ _ _ _ _ _
    | with_reducible exact evex_0f3a_err _ _ _ _ _ _ _ _ _

/-- The model's fetch and decode on a prefix scan ending at `62` (EVEX) reaches
`evex_decode_and_execute`. -/
theorem fde_evex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p + 2 ≤ 15)
    (hc : ∀ k ≤ p + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {rex b1 : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = 0x62#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 1))]? = some b1) :
    (x86_fetch_decode_execute ()).run σ =
      (evex_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (p + 2)).setWidth 48) pf rex
        (_update_evex_prefixes_byte1 (_update_evex_prefixes_byte0 (Mk_evex_prefixes 0#32) 0x62#8)
          b1)).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, hnum, hnxt]
  rw [show (1 + BitVec.toNatInt (BitVec.ofNat 4 p) : Int) = ((p + 1 : Nat) : Int) by
      simp [BitVec.toNatInt, Nat.mod_eq_of_lt (show p < 2 ^ 4 by omega)]; omega,
    bits_of_int_natCast, add_to_iptr_run σ (p + 1) hc0 (by omega) (hc (p + 1) (by omega))]
  simp only [run_bind, BitVec.reduceBEq, Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb1, Bool.true_and, Bool.true_or, Bool.false_and,
    add_to_iptr_off σ pc (p + 1) 1 (hc (p + 1) (by omega)) (by decide) (hc (p + 2) (by omega)),
    show p + 1 + 1 = p + 2 by omega]
  cases (evex_decode_and_execute .Mode_64bit (pc.setWidth 48)
    ((pc + BitVec.ofNat 64 (p + 2)).setWidth 48) pf rex
    (_update_evex_prefixes_byte1 (_update_evex_prefixes_byte0 (Mk_evex_prefixes 0#32) 0x62#8)
      b1)).run σ <;> rfl

/-- The model fails on an instruction whose first byte is `62` (no prefix before it). -/
theorem xstep_none_evex {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0x62#8) {b1 : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some b1) : xstep σ = none := by
  have hpre := NarrowMem.pre_none_run h hrip (op := 0x62#8) hb0 (by decide) (by decide)
  have hf := fde_evex_run h hrip 0 (by omega) hc hpre (pfOf_num _ _) (pfOf_nxt _ _) hb1
  obtain ⟨e, σ', he⟩ := evex_decode_err _ _ _ _ _ _ σ
  exact xstep_none_of_error (hf.trans he)

end KrakenRefinement.Manual
