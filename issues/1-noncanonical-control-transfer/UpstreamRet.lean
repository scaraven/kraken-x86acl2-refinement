import Kraken.X64.OmniSemantics

/-! Kraken upstream 566929d1: `ret` to a non-canonical address is provable. -/

open Kraken (Layout)

def retProg : Program := [.instr (.regular .W64 .W64 .ret)]
instance retLayout : Layout retProg := ⟨0x20, fun _ => 1, fun _ => Nat.one_pos⟩
def retExe : Executable :=
  { startAddr := 0x20, program := [{ directive := .instr (.regular .W64 .W64 .ret), size := 1 }] }
/-- The literal executable is exactly `retProg.toExecutable` under the layout above. -/
theorem retExe_eq : retProg.toExecutable = retExe := rfl

/-- The Kraken step of `ret`, unfolded (same proof shape as Kraken's own TacticsTests). -/
theorem ret_step_eq (s : MachineData) (post : MachineState → Prop) :
    step1 retExe ⟨s, 0x20⟩ post =
    letI := retExe.labels
    (s.load (s.regs.get64 .rsp) .W64 (fun ra s' =>
      .done ⟨{ s' with regs := s'.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, .ofBitVec ra⟩)).All post := by
  simp only [step1, Executable.step, retExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  rfl

/-- Generic: whatever 8 bytes sit at rsp become the new pc, no canonicity check on pc or rsp. -/
theorem ret_step (s : MachineData) (ra : BitVec 64)
    (h : Mem.loadInt s.dmem (s.regs.get64 .rsp) 8 = some ra.toInt) :
    step1 retExe ⟨s, 0x20⟩ (fun s' => s'.pc = .ofBitVec ra ∧
      s'.data.regs.get64 .rsp = s.regs.get64 .rsp + 8) := by
  rw [ret_step_eq]
  simp only [MachineData.load, Effects.All_require_read_access, h, Width.bytes]
  simp [Effects.All, Reg64s.get64, Reg64s.set64, Width.bits]

/-- Concrete state: rsp = 0x1000, the 8 stack bytes hold 0x0000_8000_0000_0000 (non-canonical:
bit 47 set, bits 63..48 clear). Every dmem key is canonical. -/
def sBad : MachineData :=
  { regs := { rsp := 0x1000 }, dmem := (0x0000800000000000 : UInt64).At (0x1000 : BitVec 64) }

theorem sBad_load : Mem.loadInt sBad.dmem (sBad.regs.get64 .rsp) 8 =
    some (0x0000800000000000 : BitVec 64).toInt := by
  simp only [sBad, Reg64s.get64, Mem.loadInt, Mem.loadBytes]
  simp (disch := decide) only [UInt64.At, Std.ExtHashMap.get?_eq_getElem?, get?_At, List.range_succ, List.range_zero]
  decide

/-- Kraken PROVES: after `ret`, pc = 0x0000_8000_0000_0000. x86 raises #GP instead. -/
theorem ret_to_noncanonical :
    step1 retExe ⟨sBad, 0x20⟩ (fun s' => s'.pc = 0x0000800000000000) := by
  rw [ret_step_eq]
  simp only [MachineData.load, Effects.All_require_read_access, sBad_load, Width.bytes]
  simp [Effects.All, Width.bits]

theorem ret_to_noncanonical_eventually :
    Eventually (step1 retExe) (fun s' => s'.pc = 0x0000800000000000) ⟨sBad, 0x20⟩ :=
  .step _ _ ret_to_noncanonical (fun _ h => .done _ h)

/-- Stack-pointer variant: rsp = 0x0000_7FFF_FFFF_FFF8 with a canonical return address (0x20)
there. Kraken's `ret` sets rsp = 0x0000_8000_0000_0000 (non-canonical); x86isa's add_to_sptr
model-errors (:NON-CANONICAL-STACK-ADDRESS). The same arithmetic is used by pop/push/call. -/
def sTopOfStack : MachineData :=
  { regs := { rsp := 0x00007FFFFFFFFFF8 }, dmem := (0x20 : UInt64).At (0x00007FFFFFFFFFF8 : BitVec 64) }

theorem sTopOfStack_load : Mem.loadInt sTopOfStack.dmem (sTopOfStack.regs.get64 .rsp) 8 =
    some (0x20 : BitVec 64).toInt := by
  simp only [sTopOfStack, Reg64s.get64, Mem.loadInt, Mem.loadBytes]
  simp (disch := decide) only [UInt64.At, Std.ExtHashMap.get?_eq_getElem?, get?_At,
    List.range_succ, List.range_zero]
  decide

theorem ret_rsp_noncanonical :
    step1 retExe ⟨sTopOfStack, 0x20⟩
      (fun s' => s'.pc = 0x20 ∧ s'.data.regs.get64 .rsp = 0x0000800000000000) := by
  rw [ret_step_eq]
  simp only [MachineData.load, Effects.All_require_read_access, sTopOfStack_load, Width.bytes]
  simp [Effects.All, Width.bits, Reg64s.get64, Reg64s.set64, sTopOfStack]

/-- Indirect `jmp *%rax` with rax = 0x0000_8000_0000_0000. x86isa: #GP (non-canonical RIP). -/
def jmpProg : Program := [.instr (.regular .W64 .W64 (.jmp (.reg .rax)))]
instance jmpLayout : Layout jmpProg := ⟨0x20, fun _ => 2, fun _ => Nat.two_pos⟩
def jmpExe : Executable :=
  { startAddr := 0x20,
    program := [{ directive := .instr (.regular .W64 .W64 (.jmp (.reg .rax))), size := 2 }] }
theorem jmpExe_eq : jmpProg.toExecutable = jmpExe := rfl

theorem jmp_to_noncanonical :
    step1 jmpExe ⟨{ regs := { rax := 0x0000800000000000 } }, 0x20⟩
      (fun s' => s'.pc = 0x0000800000000000) := by
  simp only [step1, Executable.step, jmpExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  rfl

/-- Stated literally over `p.toExecutable`, as the refinement theorem will consume it. -/
theorem ret_to_noncanonical_eventually' :
    Eventually (step1 retProg.toExecutable) (fun s' => s'.pc = 0x0000800000000000) ⟨sBad, 0x20⟩ :=
  retExe_eq ▸ ret_to_noncanonical_eventually

#print axioms ret_to_noncanonical_eventually'
#print axioms ret_rsp_noncanonical
#print axioms jmp_to_noncanonical
