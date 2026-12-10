import KrakenRefinement.Sim.Forms.AddrAny.BitCount
import KrakenRefinement.Sim.Forms.AluCarry.Status
import KrakenRefinement.Sim.Forms.AluImm.ShiftKraken
import KrakenRefinement.Model.Forms.Adx.Exec

/-!
# Stage P5 (round 4), Kraken side and values: `adcx` and `adox`

Kraken's `adcx dst, src` (`Semantics.lean`, `.adcx`) reads the source `a` (a register, or a
load at the operand's address) and the destination `b`, writes `v := a + b + cf` to the
destination register and the carry-out `v.unsigned != a.unsigned + b.unsigned + cf` to CF, and
keeps every other flag; `adox` does the same with OF. The effects at 64 and 32 bits, for a
register source (any address-size tag) and a memory source at address size 64 (any operand
`mA`, `krAddrAny`), and the value lemmas that turn the model's terms (`adcRes`, `adxIn`,
`adxFlags`, `Model/Forms/Adx/Exec.lean`) into Kraken's.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluCarry KrakenRefinement.Model.Adx
open KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.AluCarry KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Adx

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d r : Reg64) (mA : AddrExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem adcx64_instrEffect :
    (instrEffect k (.regular aw .W64 (.adcx (.low d .W64) (.reg (.low r .W64)))) dat).All P ↔
    P ⟨{ dat with
        regs := dat.regs.set64 d (dat.regs.get64 r + dat.regs.get64 d
          + BitVec.ofNat 64 dat.status.cf.toNat)
        status := { dat.status with cf := (dat.regs.get64 r + dat.regs.get64 d +
          BitVec.ofNat 64 dat.status.cf.toNat).unsigned !=
          (dat.regs.get64 r).unsigned + (dat.regs.get64 d).unsigned +
            (dat.status.cf.toNat : Int) } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem adcx32_instrEffect :
    (instrEffect k (.regular aw .W32 (.adcx (.low d .W32) (.reg (.low r .W32)))) dat).All P ↔
    P ⟨{ dat with
        regs := dat.regs.set64 d (((dat.regs.get64 r).setWidth 32 + (dat.regs.get64 d).setWidth 32
          + BitVec.ofNat 32 dat.status.cf.toNat).setWidth 64)
        status := { dat.status with cf := ((dat.regs.get64 r).setWidth 32 +
          (dat.regs.get64 d).setWidth 32 + BitVec.ofNat 32 dat.status.cf.toNat).unsigned !=
          ((dat.regs.get64 r).setWidth 32).unsigned + ((dat.regs.get64 d).setWidth 32).unsigned +
            (dat.status.cf.toNat : Int) } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low32, ← get_low32]
  exact Iff.rfl

theorem adcxM64_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.adcx (.low d .W64) (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set64 d (a + d'.regs.get64 d + BitVec.ofNat 64 d'.status.cf.toNat)
        status := { d'.status with cf := (a + d'.regs.get64 d +
          BitVec.ofNat 64 d'.status.cf.toNat).unsigned !=
          a.unsigned + (d'.regs.get64 d).unsigned + (d'.status.cf.toNat : Int) } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  simp only [← get_low64]
  exact Iff.rfl

theorem adcxM32_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.adcx (.low d .W32) (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set64 d ((a + (d'.regs.get64 d).setWidth 32 +
          BitVec.ofNat 32 d'.status.cf.toNat).setWidth 64)
        status := { d'.status with cf := (a + (d'.regs.get64 d).setWidth 32 +
          BitVec.ofNat 32 d'.status.cf.toNat).unsigned !=
          a.unsigned + ((d'.regs.get64 d).setWidth 32).unsigned + (d'.status.cf.toNat : Int) } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  simp only [← get_low32]
  exact Iff.rfl

theorem adox64_instrEffect :
    (instrEffect k (.regular aw .W64 (.adox (.low d .W64) (.reg (.low r .W64)))) dat).All P ↔
    P ⟨{ dat with
        regs := dat.regs.set64 d (dat.regs.get64 r + dat.regs.get64 d
          + BitVec.ofNat 64 dat.status.of.toNat)
        status := { dat.status with of := (dat.regs.get64 r + dat.regs.get64 d +
          BitVec.ofNat 64 dat.status.of.toNat).unsigned !=
          (dat.regs.get64 r).unsigned + (dat.regs.get64 d).unsigned +
            (dat.status.of.toNat : Int) } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem adox32_instrEffect :
    (instrEffect k (.regular aw .W32 (.adox (.low d .W32) (.reg (.low r .W32)))) dat).All P ↔
    P ⟨{ dat with
        regs := dat.regs.set64 d (((dat.regs.get64 r).setWidth 32 + (dat.regs.get64 d).setWidth 32
          + BitVec.ofNat 32 dat.status.of.toNat).setWidth 64)
        status := { dat.status with of := ((dat.regs.get64 r).setWidth 32 +
          (dat.regs.get64 d).setWidth 32 + BitVec.ofNat 32 dat.status.of.toNat).unsigned !=
          ((dat.regs.get64 r).setWidth 32).unsigned + ((dat.regs.get64 d).setWidth 32).unsigned +
            (dat.status.of.toNat : Int) } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low32, ← get_low32]
  exact Iff.rfl

theorem adoxM64_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.adox (.low d .W64) (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set64 d (a + d'.regs.get64 d + BitVec.ofNat 64 d'.status.of.toNat)
        status := { d'.status with of := (a + d'.regs.get64 d +
          BitVec.ofNat 64 d'.status.of.toNat).unsigned !=
          a.unsigned + (d'.regs.get64 d).unsigned + (d'.status.of.toNat : Int) } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  simp only [← get_low64]
  exact Iff.rfl

theorem adoxM32_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.adox (.low d .W32) (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set64 d ((a + (d'.regs.get64 d).setWidth 32 +
          BitVec.ofNat 32 d'.status.of.toNat).setWidth 64)
        status := { d'.status with of := (a + (d'.regs.get64 d).setWidth 32 +
          BitVec.ofNat 32 d'.status.of.toNat).unsigned !=
          a.unsigned + ((d'.regs.get64 d).setWidth 32).unsigned + (d'.status.of.toNat : Int) } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  simp only [← get_low32]
  exact Iff.rfl

end Kraken

/-! ## Values -/

theorem rflagsMerge_cf (f : BitVec 32) (c : BitVec 1) :
    rflagsMerge f (_update_rflagsbits_cf f c) =
      updFlags f c (bool_to_bits (f.getLsbD 2)) (bool_to_bits (f.getLsbD 4))
        (bool_to_bits (f.getLsbD 6)) (bool_to_bits (f.getLsbD 7)) (bool_to_bits (f.getLsbD 11)) := by
  simp only [rflagsMerge, updFlags, _get_rflagsbits_cf, _get_rflagsbits_pf, _get_rflagsbits_af,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, _update_rflagsbits_cf]
  simp (disch := decide) only [extract_update_ne, extract_update_same]
  simp only [extractLsb_bool, BitVec.setWidth_eq]

theorem rflagsMerge_of (f : BitVec 32) (o : BitVec 1) :
    rflagsMerge f (_update_rflagsbits_of f o) =
      updFlags f (bool_to_bits (f.getLsbD 0)) (bool_to_bits (f.getLsbD 2))
        (bool_to_bits (f.getLsbD 4)) (bool_to_bits (f.getLsbD 6)) (bool_to_bits (f.getLsbD 7)) o := by
  simp only [rflagsMerge, updFlags, _get_rflagsbits_cf, _get_rflagsbits_pf, _get_rflagsbits_af,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, _update_rflagsbits_of]
  simp (disch := decide) only [extract_update_ne, extract_update_same]
  simp only [extractLsb_bool, BitVec.setWidth_eq]

theorem adxIn_cf {f : BitVec 32} {c : Bool} (h : f.getLsbD 0 = c) : adxIn true f = c.toNat := by
  simp only [adxIn, ↓reduceIte, _get_rflagsbits_cf, extractLsb_bool, h]; cases c <;> rfl

theorem adxIn_of {f : BitVec 32} {o : Bool} (h : f.getLsbD 11 = o) : adxIn false f = o.toNat := by
  simp only [adxIn, Bool.false_eq_true, ↓reduceIte, _get_rflagsbits_of, extractLsb_bool, h]
  cases o <;> rfl

/-- Kraken's carry-out of `a + b + c` (source `a`, destination `b`) is the model's. -/
theorem adx_carry {w : Nat} (a b : BitVec w) (c : Bool) :
    ((a + b + BitVec.ofNat w c.toNat).unsigned != a.unsigned + b.unsigned + (c.toNat : Int)) =
      ((adcRes b a c.toNat).toNat != b.toNat + a.toNat + c.toNat) := by
  rw [adc_res_comm]
  simp only [BitVec.unsigned]
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega

end KrakenRefinement.Sim.Adx
