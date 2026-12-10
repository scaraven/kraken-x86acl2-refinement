import KrakenRefinement.Model.Monad
import KrakenRefinement.Statement.UserInit

/-!
# What `UserMode64` tells the model (DESIGN §3.3)

`UserMode64 σ` pins every non-tracked register to `userInitVal`. This file turns the pin into the
facts the model checks on every step: `ms`/`fault` clear, app view, 64-bit mode, CPL 3, alignment
checking off (rflags.AC = 0), no register-write logging. Which updates keep `UserMode64` is in
`Preserve.lean`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem _root_.KrakenRefinement.UserMode64.pinned {σ : XState} (h : UserMode64 σ) {r : Register}
    (hr : Pinned r) :
    σ.regs.get? r = some (userInitVal r) := h.1 r hr

section Pins
variable {σ : XState} (h : UserMode64 σ)
include h

theorem _root_.KrakenRefinement.UserMode64.ms_reg : σ.regs.get? .ms_reg = some false :=
  h.pinned (r := .ms_reg) (by simp [Pinned, tracked])
theorem _root_.KrakenRefinement.UserMode64.fault_reg : σ.regs.get? .fault_reg = some false :=
  h.pinned (r := .fault_reg) (by simp [Pinned, tracked])
theorem _root_.KrakenRefinement.UserMode64.app_view : σ.regs.get? .app_view = some true :=
  h.pinned (r := .app_view) (by simp [Pinned, tracked])
theorem _root_.KrakenRefinement.UserMode64.log_register_writes :
    σ.regs.get? .log_register_writes = some false :=
  h.pinned (r := .log_register_writes) (by simp [Pinned, tracked])
theorem _root_.KrakenRefinement.UserMode64.inhibit :
    σ.regs.get? .inhibit_interrupts_one_instruction = some false :=
  h.pinned (r := .inhibit_interrupts_one_instruction) (by simp [Pinned, tracked])
theorem _root_.KrakenRefinement.UserMode64.seg_hidden_attrs :
    σ.regs.get? .seg_hidden_attrs = some #v[0, csAttr, 0, 0, 0, 0] :=
  h.pinned (r := .seg_hidden_attrs) (by simp [Pinned, tracked])
theorem _root_.KrakenRefinement.UserMode64.seg_visibles :
    σ.regs.get? .seg_visibles = some #v[0, 0x33, 0x2B, 0, 0, 0] :=
  h.pinned (r := .seg_visibles) (by simp [Pinned, tracked])
theorem _root_.KrakenRefinement.UserMode64.ctrs : σ.regs.get? .ctrs =
    some #v[0x8005_0033, 0, 0, 0, 0x4_0620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2E7] :=
  h.pinned (r := .ctrs) (by simp [Pinned, tracked])

end Pins

theorem ms_run {σ : XState} (h : UserMode64 σ) : (ms ()).run σ = .ok false σ :=
  readReg_run h.ms_reg

theorem fault_run {σ : XState} (h : UserMode64 σ) : (fault ()).run σ = .ok false σ :=
  readReg_run h.fault_reg

theorem x86_operation_mode_run {σ : XState} (h : UserMode64 σ) :
    (x86_operation_mode ()).run σ = .ok .Mode_64bit σ := by
  have hA := h.seg_hidden_attrs
  obtain ⟨-, ⟨m, hm, hm0⟩, -, -⟩ := h
  simp only [x86_operation_mode, n64_bit_modep, read_msr, run_bind, run_pure, readReg_run hm,
    readReg_run hA]
  simp +decide [hm0, csAttr_eq]

/-- Alignment checking is off: CR0.AM = 1 and CPL = 3, but rflags.AC = 0. -/
theorem alignment_checking_enabled_p_run {σ : XState} (h : UserMode64 σ) :
    (alignment_checking_enabled_p ()).run σ = .ok false σ := by
  have hC := h.ctrs
  have hV := h.seg_visibles
  obtain ⟨-, -, -, ⟨f, hf, -, -, hf18⟩⟩ := h
  simp only [alignment_checking_enabled_p, run_bind, run_pure, readReg_run hC,
    readReg_run hf, readReg_run hV]
  have : _get_rflagsbits_ac f = 0#1 := by
    simp only [_get_rflagsbits_ac, Sail.BitVec.extractLsb]
    ext i hi
    obtain rfl : i = 0 := by omega
    simp [hf18]
  simp [this]

end KrakenRefinement.Model
