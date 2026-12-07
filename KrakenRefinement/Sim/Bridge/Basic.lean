import KrakenRefinement.Glue.Unfold
import KrakenRefinement.Encoder
import KrakenRefinement.Model

/-!
# Bridge library, part 1: fetching the instruction, one model step, assembling the conclusion

Layer (b) of DESIGN §6.3 relates one Kraken step to one model step. This file holds the pieces
every form uses:

* `fetch`: from `Encodable` and `R`, the encoder's bytes for directive `k` sit in model memory at
  `pc + j`, and `pc + j` is canonical for every `j ≤` the instruction length;
* `runN_one`: a successful `x86_fetch_decode_execute` run is `runN 1`;
* `R.of_regs`: `R` for a successor whose model memory and Kraken data memory are unchanged.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Sim

/-! ## `Int64` addresses as `BitVec 64` -/

theorem toBitVec_add_ofNat (a : Int64) (n : Nat) :
    (a + Int64.ofNat n).toBitVec = a.toBitVec + BitVec.ofNat 64 n := by
  rw [Int64.toBitVec_add, Int64.toBitVec_ofNat']

theorem add_ofNat_add_ofNat (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

section Fetch
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint}

/-- The bytes of the instruction at directive `k`, as `R` and `Encodable` give them to the model
step lemmas: present in model memory at `pc + j`, and `pc + j` canonical up to one past the end. -/
theorem fetch {k : Nat} {i : Instr} {s : MachineState} {σ : XState}
    (hk : Host.prog[k]? = some (.instr i : Directive)) (hpc : s.pc = Host.addrOf k)
    (he : Encodable E hints) (hR : R E hints s σ) :
    ∃ bs, E.encode inferInstance (ctxAt E hints k) i = some bs ∧
      bs.length = Host.layout.instrSize k ∧
      (∀ j (hj : j < bs.length),
        σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) ∧
      (∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j)) := by
  obtain ⟨bs, hbs, hlen⟩ := he.1 k i hk
  have hcb : codeBytes E hints k = bs := by simp [codeBytes, hk, hbs]
  refine ⟨bs, hbs, hlen, fun j hj => ?_, fun j hj => ?_⟩
  · have h := hR.code k j (by rw [hcb]; exact hj)
    simp only [byteAddr, toBitVec_add_ofNat, ← hpc] at h
    simpa [hcb] using h
  · have h := he.2 k i hk j (by omega)
    simpa only [byteAddr, toBitVec_add_ofNat, ← hpc] using h

end Fetch

/-! ## One model step -/

theorem runN_one [SailChoice] {σ σ' : XState}
    (h : (x86_fetch_decode_execute ()).run σ = .ok () σ') : runN 1 σ = some σ' := by
  simp [runN, xstep, h]

/-! ## Assembling `R` -/

section Assemble
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint}

/-- `R` for a successor whose register file changed but whose memories did not. -/
theorem R.of_regs {s s' : MachineState} {σ σ' : XState} (hR : R E hints s σ)
    (hregs : RegsAgree s'.data σ') (hflags : FlagsAgree s'.data σ') (hpc : PcAgree s' σ')
    (hdmem : s'.data.dmem = s.data.dmem) (hmem : σ'.mem = σ.mem) (hmode : UserMode64 σ') :
    R E hints s' σ' where
  regs := hregs
  flags := hflags
  pc := hpc
  dmem := hdmem ▸ hmem ▸ hR.dmem
  code := fun k j h => by rw [hmem]; exact hR.code k j h
  disj := hdmem ▸ hR.disj
  mode := hmode

omit [Host] in
/-- The `Frame` of a step that changes only registers among the tracked ones and the rflags status
bits. -/
theorem frame_of_regs {s : MachineState} {σ σ' : XState} (hmem : σ'.mem = σ.mem)
    (hr : ∀ r, ¬ Tracked r → σ'.regs.get? r = σ.regs.get? r) {f f' : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (hf' : σ'.regs.get? .rflags = some f')
    (hm : f &&& ~~~flagMask = f' &&& ~~~flagMask) : Frame s σ σ' :=
  ⟨fun k _ => by rw [hmem], hr, f, f', hf, hf', hm⟩

end Assemble

end KrakenRefinement.Sim
