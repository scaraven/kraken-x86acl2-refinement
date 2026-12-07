import KrakenRefinement.Sim.Lib.AluRR32

/-!
# Batch B1 (`AluReg`): the logic-op core

`instrSim_xorRR`, `instrSim_andRR`, `instrSim_orRR` and `instrSim_xorRR32` (Stage C1) repeat one
proof that differs only in the operator, the ALU number, the encoder opcode, the dispatch lemmas
and the spec run. All of these enter only through the model step reduced to its last two actions,

  `write_user_rflags u afMask; write_iptr pc'`  on  `σ` with the destination register written
  (or not, for `test`),

so `logic_core` takes that reduction (`hpre`) and the shape of the flags word `u` (`hu`, CF = OF
= 0, PF ZF SF from the result, AF undefined) as hypotheses, and gives the whole `InstrSimFor`
conclusion. It serves every logical operation (`and or xor test`) at every operand size: the
width enters only through `p z sg` (the PF/ZF/SF Booleans of the result) and the written value.
The AF bit drawn by the model's choice source is the one Kraken's demonic `undefined` is
instantiated with.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.AluReg

/-- The model register file after an optional GPR write (none for `test`). -/
def optSet (m : Std.ExtDHashMap Register RegisterType) :
    Option (Reg64 × BitVec 64) → Std.ExtDHashMap Register RegisterType
  | none => m
  | some (d, v) => gprSet m d v

/-- Kraken's register file after the same optional write. -/
def krOptSet (m : Reg64s) : Option (Reg64 × BitVec 64) → Reg64s
  | none => m
  | some (d, v) => m.set64 d v

theorem optSet_rflags (m : Std.ExtDHashMap Register RegisterType)
    (wr : Option (Reg64 × BitVec 64)) :
    (optSet m wr).get? .rflags = m.get? .rflags := by
  cases wr with
  | none => rfl
  | some p => exact rflags_gprSet m p.1 p.2

theorem optSet_log (m : Std.ExtDHashMap Register RegisterType) (wr : Option (Reg64 × BitVec 64)) :
    (optSet m wr).get? .log_register_writes = m.get? .log_register_writes := by
  cases wr with
  | none => rfl
  | some p => exact get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)

section Core
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- The shared tail of every logical operation on registers: from the model step reduced to
`write_user_rflags u afMask; write_iptr pc` on the (optionally) written register file, and
Kraken's successors (one per value of its demonic AF bit) that write the same register, set
CF = OF = 0 and PF ZF SF as `u` does, and move the pc to `pc`. -/
theorem logic_core (hR : R E hints s σ) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (wr : Option (Reg64 × BitVec 64)) (u : BitVec 32) (p z sg : Bool)
    (hu : ∀ c, rflagsMergeAF f u c =
      updFlags f 0#1 (bool_to_bits p) c (bool_to_bits z) (bool_to_bits sg) 0#1)
    {pc : BitVec 64} (hcpc : Canonical pc)
    (hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags u afMask; write_iptr .Mode_64bit (pc.setWidth 48)).run
        { σ with regs := optSet σ.regs wr })
    (s' : Bool → MachineState) (hstep : ∀ af, Q (s' af) ∧ CanonSucc (s' af))
    (hregs : ∀ af, (s' af).data.regs = krOptSet s.data.regs wr)
    (hz : ∀ af, (s' af).data.zmms = s.data.zmms)
    (hs : ∀ af, (s' af).data.status = ⟨false, p, af, z, sg, false⟩)
    (hdf : ∀ af, (s' af).data.df = s.data.df) (hdmem : ∀ af, (s' af).data.dmem = s.data.dmem)
    (hpc : ∀ af, pc = (s' af).pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hfl : (optSet σ.regs wr).get? .rflags = some f := by rw [optSet_rflags]; exact hf
  have hlog : (optSet σ.regs wr).get? .log_register_writes = some false := by
    rw [optSet_log]; exact hR.mode.log_register_writes
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((optSet σ.regs wr).insert .rflags
          (updFlags f 0#1 (bool_to_bits p) (undefBit σ) (bool_to_bits z) (bool_to_bits sg)
            0#1)).insert .rip pc
        choiceState := undefNext σ } := by
    rw [hpre, run_bind, write_user_rflags_af_run _ hfl, hu]
    exact write_iptr_run hcpc (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  generalize (undefBit σ).getLsbD 0 = c at hrun
  obtain ⟨hQ, hC⟩ := hstep c
  cases wr with
  | none =>
    exact sim_flags_rip hR hf false p c z sg false _ hrun hQ (hregs c) (hz c) (hs c) (hdf c)
      (hdmem c) (hpc c) hC.1
  | some dv =>
    exact sim_gpr_flags_rip hR dv.1 hf false p c z sg false _ hrun hQ (hregs c) (hz c) (hs c)
      (hdf c) (hdmem c) (hpc c) hC.1

end Core

end KrakenRefinement.Sim.AluReg
