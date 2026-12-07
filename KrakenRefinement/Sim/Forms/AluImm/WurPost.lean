import KrakenRefinement.Sim.Lib.Post
import KrakenRefinement.Model.Forms.AluImm.Rflags
import KrakenRefinement.Model.Forms.AluImm.Unary

/-!
# Stage C2 (B2 `AluImm`): the conclusion of `InstrSimFor` after `write_user_rflags out undef`

`sim_wur_gpr`: a model step that ends with `write_user_rflags out undef`, a 64-bit GPR write and
`write_iptr`. The flags the model stores are six bits, each `out`'s where `undef` is clear and a
draw from the choice source where it is set (`write_user_rflags_ex`); the caller shows that for
every such six Booleans Kraken has a successor with exactly that status (Kraken quantifies over
the values of its undefined flags).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- The six status bits `write_user_rflags out undef` may store, as Booleans. -/
def WurBits (out undef : BitVec 32) (c p a z sf o : Bool) : Prop :=
  (_get_rflagsbits_cf undef ≠ 1#1 → bool_to_bits c = _get_rflagsbits_cf out) ∧
  (_get_rflagsbits_pf undef ≠ 1#1 → bool_to_bits p = _get_rflagsbits_pf out) ∧
  (_get_rflagsbits_af undef ≠ 1#1 → bool_to_bits a = _get_rflagsbits_af out) ∧
  (_get_rflagsbits_zf undef ≠ 1#1 → bool_to_bits z = _get_rflagsbits_zf out) ∧
  (_get_rflagsbits_sf undef ≠ 1#1 → bool_to_bits sf = _get_rflagsbits_sf out) ∧
  (_get_rflagsbits_of undef ≠ 1#1 → bool_to_bits o = _get_rflagsbits_of out)

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s : MachineState}
  {σ : XState} {Q : MachineState → Prop}

theorem sim_wur_gpr (hR : R E hints s σ) (d : Reg64) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {out undef : BitVec 32} {res : BitVec 64} {rex : BitVec 8}
    {idx : BitVec 4} (hidx : regOfIdx idx = d) {pc : BitVec 64} (hpcc : Canonical pc)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx res rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ)
    (hK : ∀ c p a z sf o : Bool, WurBits out undef c p a z sf o →
      ∃ s', Q s' ∧ s'.data.regs = s.data.regs.set64 d res ∧ s'.data.zmms = s.data.zmms ∧
        s'.data.status = ⟨c, p, a, z, sf, o⟩ ∧ s'.data.df = s.data.df ∧
        s'.data.dmem = s.data.dmem ∧ pc = s'.pc.toBitVec ∧ Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨c, p, a, z, sf, o, cs, hc, hp, ha, hz, hs, ho, hw⟩ := write_user_rflags_ex out undef hf
  have hb : WurBits out undef (c.getLsbD 0) (p.getLsbD 0) (a.getLsbD 0) (z.getLsbD 0)
      (sf.getLsbD 0) (o.getLsbD 0) := by
    simp only [WurBits, bool_to_bits_getLsbD]
    exact ⟨hc, hp, ha, hz, hs, ho⟩
  obtain ⟨s', hQ, hregs, hzm, hst, hdf, hdm, hpc, hcan⟩ := hK _ _ _ _ _ _ hb
  have hlog := hR.mode.log_register_writes
  have hlog1 : (σ.regs.insert .rflags (updFlags f c p a z sf o)).get? .log_register_writes =
      some false := by rw [get?_insert_ne (by decide)]; exact hlog
  have hrun' : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d res).insert .rflags (updFlags f (bool_to_bits (c.getLsbD 0))
          (bool_to_bits (p.getLsbD 0)) (bool_to_bits (a.getLsbD 0)) (bool_to_bits (z.getLsbD 0))
          (bool_to_bits (sf.getLsbD 0)) (bool_to_bits (o.getLsbD 0)))).insert .rip pc
        choiceState := cs } := by
    rw [hrun, run_bind, hw]
    dsimp only
    rw [run_bind, write_rgfi_size8_run
      (σ := { σ with regs := σ.regs.insert .rflags (updFlags f c p a z sf o), choiceState := cs })
      _ _ _ hlog1]
    dsimp only
    rw [write_iptr_run hpcc
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog1)]
    simp only [bool_to_bits_getLsbD, hidx, gprSet_insert_rflags]
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun' hQ hregs hzm hst hdf hdm hpc hcan

end Post

end KrakenRefinement.Sim.AluImm
